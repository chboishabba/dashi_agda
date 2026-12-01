// Exact selective support: Paper9 SPF atlas + #1548 residual acquisition.
// Prior adaptive signed CRT consumer retained for matched comparison.
"use strict";
function C(n,k){if(k<0||k>n)return 0;let z=1;for(let j=1;j<=k;j++)z=z*(n-j+1)/j;return z;}
function count(r,m,a,b){return b<a?0:Math.max(0,Math.floor((b-r)/m)-Math.floor((a-1-r)/m));}
function deny(N,p){return N%p?[0,N%p]:[0];}
function stats(){return {visits:0,pruned:0,capacityChecks:0,crtTrials:0,axisTests:0,factorDivisions:0,supportHits:0,supportBuilds:0,wheelTests:0,selectionTests:0,splits:0};}
function add(a,b){for(const k of Object.keys(a))a[k]+=b[k];}
class Support {
 constructor(s,atlas){this.s=s;this.atlas=atlas;this.cache=new Map();this.axisSet=new Set(s.ps);}
 get(x,c){
  if(this.cache.has(x)){c.supportHits++;return this.cache.get(x);}
  c.supportBuilds++;const v=new Set();
  for(let n of [x,this.s.N-x])while(n>1){const p=this.atlas.spf[n];if(!p||n%p)throw Error("SPF");if(this.axisSet.has(p))v.add(p);n/=p;c.factorDivisions++;}
  const z=[...v].sort((a,b)=>a-b);this.cache.set(x,z);return z;
 }
}
// Product capacity is checked on the *original reflected endpoints*.
// Exact integer domain: N <= 100000, m before extension <= interval width
// except at a singleton, where CRT is not extended.
function moments(s,wheel,d,support,a=s.lo,b=s.hi,limit=1000000,useCapacity=true,wantGains=true,hooks=null){
 if(s.N>100000||d<1||d>5||d%2!==1||wheel.length>5)throw Error("domain");
 const N=s.N,rest=s.ps.filter(p=>!wheel.includes(p)),index=new Map(rest.map((p,i)=>[p,i])),mom=Array(d+1).fill(0),gains=new Map(rest.map(p=>[p,0])),c=stats(),cap=b>=a?b*(N-b):0;
 function charge(){if(c.visits>=limit)throw Error("budget");c.visits++;}
 function extend(r,m,z,p){if(hooks?.join)return hooks.join(r,m,z,p);for(let k=0;k<p;k++){c.crtTrials++;if((r+m*k)%p===z)return [r+m*k,m*p];}throw Error("CRT");}
 function singleton(x,start,k,chosen){
  const full=support.get(x,c),tail=[];if(hooks?.observe)hooks.observe(x,full);
  for(const p of full){const i=index.get(p);if(i!==undefined&&i>=start)tail.push(p);}
  for(let j=1;j<=d-k;j++)mom[k+j]+=C(tail.length,j);
  if(wantGains){const j=d+1-k;for(const p of chosen)gains.set(p,gains.get(p)+C(tail.length,j));for(const p of tail)gains.set(p,gains.get(p)+C(tail.length-1,j-1));}
 }
 function tree(r,m,start,k,chosen,P,Q,lo,hi){
  const n=count(r,m,lo,hi);if(!n)return;
  if(k<=d)mom[k]+=n;
  if(k===d+1){for(const p of chosen)gains.set(p,gains.get(p)+n);if(hooks?.observe)for(let x=r+m*Math.ceil((lo-r)/m);x<=hi;x+=m)hooks.observe(x,support.get(x,c));return;}
  if(k===d&&!wantGains)return;
  if(n===1){singleton(r+m*Math.ceil((lo-r)/m),start,k,chosen);return;}
  for(let i=start;i<rest.length;i++){
   const p=rest[i];if(useCapacity){c.capacityChecks++;if(P*Q*p>cap){c.pruned+=rest.length-i;break;}}
   for(const z of deny(N,p)){
    // When p divides N, the one collision residue is assigned to left.
    const left=z===0,pp=left?P*p:P,qq=left?Q:Q*p;
    const l=useCapacity?Math.max(lo,pp):lo,h=useCapacity?Math.min(hi,N-qq):hi;
    if(useCapacity){c.capacityChecks++;if(l>h){c.pruned++;continue;}}
    charge();const [rr,mm]=extend(r,m,z,p);tree(rr,mm,i+1,k+1,[...chosen,p],pp,qq,l,h);
   }
  }
 }
 function root(r,m,i){
  const n=count(r,m,a,b);if(!n)return;
  if(i===wheel.length){tree(r,m,0,0,[],1,1,a,b);return;}
  if(n===1){
   const x=r+m*Math.ceil((a-r)/m),v=support.get(x,c);
   for(let j=i;j<wheel.length;j++){c.wheelTests++;if(v.includes(wheel[j]))return;}
   mom[0]++;singleton(x,0,0,[]);return;
  }
  const p=wheel[i],bad=deny(N,p);
  for(let z=0;z<p;z++)if(!bad.includes(z)){charge();const [rr,mm]=extend(r,m,z,p);root(rr,mm,i+1);}
 }
 try{root(1,2,0);}catch(e){if(e.message==="budget")return {status:"unresolved",c};throw e;}
 return {status:"complete",L:mom.reduce((a,x,i)=>a+(i%2?-x:x),0),mom,gains:[...gains],c};
}
function exactCapacity(s,wheel,d){
 const ps=s.ps.filter(p=>!wheel.includes(p));if(ps.length<=d)return true;
 let product=1n;for(const p of ps.slice(0,d+1))product*=BigInt(p);
 return 4n*product>BigInt(s.N)**2n;
}
function solve(s,atlas,mode="cost",cap=1000000,useCapacity=true){
 const support=new Support(s,atlas),wheel=[],c=stats(),ledger=[];let prev=null,g=null;
 for(let step=0;step<=3;step++){
  const exact=exactCapacity(s,wheel,3);
  // No fourth-order acquisition needed when capacity proves debt zero.
  const x=moments(s,wheel,3,support,s.lo,s.hi,cap-c.visits,useCapacity,!exact);add(c,x.c);
  if(x.status!=="complete")return {status:"unresolved",c,ledger};
  if(prev!==null&&x.L!==prev+g)throw Error("gain parity");
  ledger.push({wheel:[...wheel],L:x.L,exact});
  if(x.L>0){
   let a=s.lo,b=s.hi,L=x.L;
   while(a<b){const m=Math.floor((a+b)/2),l=moments(s,wheel,3,support,a,m,cap-c.visits,useCapacity,false);add(c,l.c);if(l.status!=="complete")return {status:"unresolved",c,ledger};
    const r=L-l.L;c.splits++;if(l.L>=r){b=m;L=l.L;}else{a=m+1;L=r;}if(L<=0)throw Error("positive descent");
   }
   if(L!==1||!atlas.prime(a)||!atlas.prime(s.N-a))throw Error("witness");
   return {status:"witness",p:a,q:s.N-a,c,ledger};
  }
  if(exact||step===3)break;
  let best=null;for(const [p,gain] of x.gains){c.selectionTests++;if(!gain)continue;
   const cost=p-deny(s.N,p).length;
   if(!best||(mode==="ascending"?p<best.p:mode==="gain"?gain>best.gain||gain===best.gain&&p<best.p:gain*best.cost>best.gain*cost||gain*best.cost===best.gain*cost&&p<best.p))best={p,gain,cost};
  }
  if(!best)break;prev=x.L;g=best.gain;wheel.push(best.p);
 }
 return {status:"unresolved",c,ledger};
}
function verify(P,A){
 const atlas=new A.Atlas();atlas.extend(16384);
 let momentChecks=0,gainChecks=0,exactChecks=0,partitionChecks=0;
 for(let N=4;N<=2048;N+=2){
  const s=P.state(N),support=new Support(s,atlas);
  for(const w of [[],s.ps.slice(0,1),s.ps.slice(0,2)])for(const d of [1,3,5]){
   const r=moments(s,w,d,support),l=P.literal(s,w,d);
   if(r.status!=="complete"||r.L!==l.L||r.mom.some((x,i)=>x!==l.M[i])||JSON.stringify(r.gains)!==JSON.stringify(l.gains))throw Error("literal "+N);
   momentChecks++;gainChecks+=r.gains.length;
   if(exactCapacity(s,w,d)){if(l.debt!==0)throw Error("capacity");exactChecks++;}
   const mid=Math.floor((s.lo+s.hi)/2),t=moments(s,w,d,support,s.lo,mid,1000000,true,false),u=P.literal(s,w,d,mid+1,s.hi);
   if(t.L+u.L!==r.L)throw Error("partition");partitionChecks++;
  }
 }
 const names=["prior-ascending","prior-gain","support-ascending","support-gain","support-cost","capacity-cost"],modes=Object.fromEntries(names.map(n=>[n,{witness:0,unresolved:0,c:stats(),steps:0}]));
 let cohort=0;
 for(let N=128;N<=2048;N+=16){
  const s=P.state(N);cohort++;
  for(const n of names){
   const z=modes[n];let r;
   if(n.startsWith("prior")){r=P.adaptive(s,3,3,n.endsWith("gain")?"gain":"ascending",1000000,true);z.c.visits+=r.visits;z.c.axisTests+=r.axisTests;z.steps+=r.steps;}
   else{r=solve(s,atlas,n.split("-")[1],1000000,n.startsWith("capacity"));add(z.c,r.c);z.steps+=r.ledger.length-1;}
   z[r.status]++;if(r.status==="witness"&&(!atlas.prime(r.p)||!atlas.prime(r.q)||r.p+r.q!==N||r.p<s.lo))throw Error("original witness");
  }
 }
 // Reuse actual bounded residual consumer on larger sampled targets;
 // keep separate from matched prior cohort.
 const larger={witness:0,unresolved:0,c:stats()};
 for(let N=4096;N<=16384;N+=512){const s=P.state(N),r=solve(s,atlas,"cost",1000000,true);larger[r.status]++;add(larger.c,r.c);}
 const limited=solve(P.state(2048),atlas,"cost",0,true);
 if(limited.status!=="unresolved")throw Error("cap");
 return {momentChecks,gainChecks,exactChecks,partitionChecks,cohort,modes,larger,capControl:limited.status,atlasSlots:atlas.newSlots};
}
if(typeof module!=="undefined")module.exports={Support,moments,exactCapacity,solve,verify};
if(typeof require!=="undefined"&&require.main===module){const P=require("./check_goldbach_adaptive_signed_debt_20261202.js"),A=require("./check_hyperfabric_cryptids_batch_20261202.js");console.log(JSON.stringify(verify(P,A),null,2));}
