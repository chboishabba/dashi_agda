// Goldbach adaptive signed residual; classical Bonferroni, Pascal,
// CRT and PNP #1548 Sections 77/78/90 positive-prefix reopening donors.
// Exact integer arithmetic in bounded safe JS domain.
"use strict";
function prime(n){if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true;}
function C(v,k){if(k<0||k>v)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(v-i+1)/i;return a;}
function axes(N){const out=[];for(let p=3;p*p<=N-2;p+=2)if(prime(p))out.push(p);return out;}
function bad(N,p,x){return x%p===0||x%p===N%p;}
function deny(N,p){return N%p?[0,N%p]:[0];}
function count(r,m,a,b){return b<a?0:Math.max(0,Math.floor((b-r)/m)-Math.floor((a-1-r)/m));}
function extend(r,m,s,p){for(let k=0;k<p;k++)if((r+m*k)%p===s)return [r+m*k,m*p];throw Error("CRT");}
function state(N){
 const ps=axes(N),lo=Math.max(3,Math.floor(Math.sqrt(N-2))+1),hi=N/2,small=[];
 for(let p=2;p<lo&&p<=hi;p++)if(prime(p)&&prime(N-p))small.push(p);
 return {N,ps,lo,hi,small};
}
function moments(s,wheel,depth,a=s.lo,b=s.hi,limit=1000000){
 const {N,ps}=s,rest=ps.filter(p=>!wheel.includes(p)),mom=Array(depth+1).fill(0),gains=new Map(rest.map(p=>[p,0]));
 let visits=0,singletons=0,axisTests=0;
 const charge=()=>{if(++visits>limit)throw Error("budget");};
 function tree(r,m,start,d,chosen){
  const n=count(r,m,a,b);if(!n)return;
  if(d<=depth)mom[d]+=n;
  if(d===depth+1){for(const p of chosen)gains.set(p,gains.get(p)+n);return;}
  // Single source point: collapse all descendant subset occurrences,
  // preserving the contribution of each selected prime axis.
  if(n===1){
   singletons++;const x=r+m*Math.ceil((a-r)/m),tail=[];
   for(let i=start;i<rest.length;i++){axisTests++;if(bad(N,rest[i],x))tail.push(rest[i]);}
   for(let k=1;k<=depth-d;k++)mom[d+k]+=C(tail.length,k);
   const k=depth+1-d;
   for(const p of chosen)gains.set(p,gains.get(p)+C(tail.length,k));
   for(const p of tail)gains.set(p,gains.get(p)+C(tail.length-1,k-1));
   return;
  }
  for(let i=start;i<rest.length;i++)for(const z of deny(N,rest[i])){
   charge();const [rr,mm]=extend(r,m,z,rest[i]);tree(rr,mm,i+1,d+1,[...chosen,rest[i]]);
  }
 }
 function roots(r,m,i){
  if(!count(r,m,a,b))return;
  if(i===wheel.length){tree(r,m,0,0,[]);return;}
  const p=wheel[i],no=deny(N,p);
  for(let z=0;z<p;z++)if(!no.includes(z)){charge();const [rr,mm]=extend(r,m,z,p);roots(rr,mm,i+1);}
 }
 try{roots(1,2,0);}catch(e){if(e.message==="budget")return {status:"unresolved",visits};throw e;}
 let L=mom.reduce((a,v,k)=>a+(k%2?-v:v),0);
 return {status:"complete",mom,L,gains:[...gains],visits,singletons,axisTests};
}
function literal(s,wheel,d,a=s.lo,b=s.hi){
 let G=0,debt=0,L=0,M=Array(d+2).fill(0),gains=new Map(s.ps.filter(p=>!wheel.includes(p)).map(p=>[p,0]));
 for(let x=a+(a%2===0?1:0);x<=b;x+=2){
  if(wheel.some(p=>bad(s.N,p,x)))continue;
  const vs=s.ps.filter(p=>!wheel.includes(p)&&bad(s.N,p,x)),v=vs.length;
  if(!v)G++;else debt+=C(v-1,d);
  for(let j=0;j<M.length;j++)M[j]+=C(v,j);
  for(const p of vs)gains.set(p,gains.get(p)+C(v-1,d));
 }
 L=M.slice(0,d+1).reduce((a,v,j)=>a+(j%2?-v:v),0);
 if(L!==G-debt||[...gains.values()].reduce((a,b)=>a+b,0)!==(d+1)*M[d+1])throw Error("debt ledger");
 return {G,debt,L,M,gains:[...gains]};
}
function reopen(s,wheel,d,root,limit=1000000){
 if(root.L<=0)return {status:"unresolved",visits:0};
 let a=s.lo,b=s.hi,L=root.L,visits=0,splits=0;
 while(a<b){
  const m=Math.floor((a+b)/2),l=moments(s,wheel,d,a,m,limit-visits);visits+=l.visits;
  if(l.status!=="complete")return {status:"unresolved",visits};
  const r=L-l.L;splits++; // exact signed count partition, no second traversal
  if(l.L>=r){b=m;L=l.L;}else{a=m+1;L=r;}
  if(L<=0)throw Error("lost positive mass");
 }
 if(L!==1||!prime(a)||!prime(s.N-a))throw Error("reopen witness");
 return {status:"witness",p:a,q:s.N-a,visits,splits};
}
function adaptive(s,d=3,maxWheel=3,mode="gain",cap=1000000,ignoreSmall=false){
 if(s.small.length&&!ignoreSmall)return {status:"witness",p:s.small[0],q:s.N-s.small[0],visits:0,steps:0,axisTests:0,ledger:[]};
 const wheel=[],ledger=[];let visits=0,axisTests=0,prev=null,expected=null;
 for(let k=0;k<=maxWheel;k++){
  const x=moments(s,wheel,d,s.lo,s.hi,cap-visits);visits+=x.visits;
  if(x.status!=="complete")return {status:"unresolved",visits,steps:k,axisTests,ledger};
  axisTests+=x.axisTests;
  if(prev!==null&&x.L!==prev+expected)throw Error("gain identity");
  ledger.push({wheel:[...wheel],L:x.L,visits:x.visits});
  if(x.L>0){const r=reopen(s,wheel,d,x,cap-visits);return {...r,visits:visits+r.visits,steps:k,axisTests,ledger};}
  if(k===maxWheel||!x.gains.length)break;
  const candidates=x.gains.filter(([,g])=>g>0);if(!candidates.length)break;
  candidates.sort(mode==="gain"?(a,b)=>b[1]-a[1]||a[0]-b[0]:(a,b)=>a[0]-b[0]);
  const [p,g]=candidates[0];prev=x.L;expected=g;wheel.push(p);
 }
 return {status:"unresolved",visits,steps:wheel.length,axisTests,ledger};
}
function verify(){
 let identity=0,monotone=0,partition=0,marginal=0,point=0;
 for(let v=0;v<=64;v++)for(let d=1;d<=9;d+=2){
  let L=0;for(let k=0;k<=d;k++)L+=(k%2?-1:1)*C(v,k);
  if(L!==(v===0?1:-C(v-1,d))||v*C(v-1,d)!==(d+1)*C(v,d+1))throw Error("Pascal");
  point++;
 }
 let modes={gain:{witness:0,unresolved:0,visits:0,steps:0,axisTests:0},ascending:{witness:0,unresolved:0,visits:0,steps:0,axisTests:0}},samples=0,smallBypass=0;
 for(let N=4;N<=2048;N+=2){
  const s=state(N);if(s.small.length)smallBypass++;
  for(const d of [1,3,5]){
   const a=moments(s,[],d),b=literal(s,[],d);if(a.status!=="complete"||a.L!==b.L||a.mom.some((v,i)=>v!==b.M[i])||JSON.stringify(a.gains)!==JSON.stringify(b.gains))throw Error("CRT "+N);
   identity++;marginal+=a.gains.length;
   const mid=Math.floor((s.lo+s.hi)/2),l=literal(s,[],d,s.lo,mid),r=literal(s,[],d,mid+1,s.hi);if(l.L+r.L!==a.L)throw Error("partition");partition++;
   for(const [p,g] of a.gains){if(literal(s,[p],d).L!==a.L+g)throw Error("monotone");monotone++;}
  }
  // Force the real non-small fibre consumer even when small witness exists.
  if(N>=128&&N%16===0){
   samples++;
   for(const m of ["gain","ascending"]){const r=adaptive(s,3,3,m,1000000,true),z=modes[m];z[r.status]++;z.visits+=r.visits;z.steps+=r.steps;z.axisTests+=r.axisTests;if(r.status==="witness"&&(!prime(r.p)||!prime(r.q)||r.p+r.q!==N))throw Error("actual witness");}
  }
 }
 const limited=adaptive(state(2048),3,3,"gain",0,true);if(limited.status!=="unresolved")throw Error("cap");
 return {identity,monotone,partition,marginal,point,samples,smallBypass,modes,capControl:limited.status};
}
if(typeof module!=="undefined")module.exports={state,moments,literal,reopen,adaptive,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
