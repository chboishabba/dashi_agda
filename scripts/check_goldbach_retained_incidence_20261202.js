// Goldbach signed incidence reuse. Existing CRT traversal, Paper9 SPF,
// PNP signed coverage and prefix reopening; no universal positivity.
"use strict";
const mod=(x,p)=>((x%p)+p)%p;
function C(n,k){if(k<0||k>n)return 0;let a=1;for(let j=1;j<=k;j++)a=a*(n-j+1)/j;return a;}
function stats(){return {joins:0,euclid:0,inverseHits:0,observe:0,edges:0,incidences:0,updates:0,selection:0,visits:0,factorDivisions:0,supportBuilds:0,supportHits:0,capacityChecks:0,splits:0};}
function add(c,v){for(const k of ["visits","factorDivisions","supportBuilds","supportHits","capacityChecks"])c[k]+=v[k]||0;}
class Join {
 constructor(c){this.c=c;this.cache=new Map();}
 at(r,m,z,p){
  const c=this.c;c.joins++;const a=m%p,key=a+":"+p;let inv=this.cache.get(key);
  if(inv===undefined){let u=a,v=p,x=1,y=0;while(v){const q=Math.floor(u/v);[u,v]=[v,u-q*v];[x,y]=[y,x-q*y];c.euclid++;}
   if(u!==1)throw Error("noncoprime");inv=mod(x,p);this.cache.set(key,inv);
  }else c.inverseHits++;
  const k=mod((z-mod(r,p))*inv,p);return [r+m*k,m*p];
 }
}
class Debt {
 constructor(axes,d,c,cap){this.d=d;this.c=c;this.cap=cap;this.byPoint=new Map();this.byAxis=new Map(axes.map(p=>[p,[]]));this.gains=new Map(axes.map(p=>[p,0]));this.mass=0;}
 observe(x,ps){
  const c=this.c;if(++c.observe>this.cap)throw Error("budget");
  if(ps.length<=this.d||this.byPoint.has(x))return;
  const w=C(ps.length-1,this.d),e={x,ps,w,live:true};
  this.byPoint.set(x,e);this.mass+=w;c.edges++;
  for(const p of ps){this.byAxis.get(p).push(e);this.gains.set(p,this.gains.get(p)+w);c.incidences++;}
 }
 remove(p){const g=this.gains.get(p);let paid=0;
  for(const e of this.byAxis.get(p)){this.c.updates++;if(!e.live)continue;e.live=false;paid+=e.w;for(const q of e.ps){this.gains.set(q,this.gains.get(q)-e.w);this.c.updates++;}}
  if(paid!==g)throw Error("gain");this.mass-=paid;return paid;
 }
}
function solve(s,atlas,B,{cap=1000000,observeCap=1000000,mode="cost",audit=null}={}){
 const c=stats(),j=new Join(c),support=new B.Support(s,atlas),D=new Debt(s.ps,3,c,observeCap),wheel=[];
 const hooks={join:(...a)=>j.at(...a),observe:(x,ps)=>D.observe(x,ps)};
 const exact=B.exactCapacity(s,wheel,3);
 const root=B.moments(s,wheel,3,support,s.lo,s.hi,cap,true,!exact,exact?{join:hooks.join}:hooks);add(c,root.c);
 if(root.status!=="complete")return {status:"unresolved",c};
 if(!exact)for(const [p,g] of root.gains)if(D.gains.get(p)!==g)throw Error("incomplete debt support");
 let L=root.L;const ledger=[{wheel:[],L,debt:D.mass}];
 if(audit)audit(wheel,L,D);
 for(let step=0;L<=0&&step<3;step++){
  let best=null;for(const [p,g] of D.gains){c.selection++;if(!g)continue;const cost=p-(s.N%p?2:1);
   if(!best||(mode==="ascending"?p<best.p:mode==="gain"?g>best.g||g===best.g&&p<best.p:g*best.cost>best.g*cost||g*best.cost===best.g*cost&&p<best.p))best={p,g,cost};}
  if(!best)break;L+=D.remove(best.p);wheel.push(best.p);ledger.push({wheel:[...wheel],L,debt:D.mass});if(audit)audit(wheel,L,D);
 }
 if(L<=0)return {status:"unresolved",c,ledger};
 // Root lower mass updated without re-running any root CRT tree.
 let a=s.lo,b=s.hi;
 while(a<b){const m=Math.floor((a+b)/2),l=B.moments(s,wheel,3,support,a,m,cap-c.visits,true,false,{join:hooks.join});add(c,l.c);
  if(l.status!=="complete")return {status:"unresolved",c,ledger};
  const r=L-l.L;c.splits++;if(l.L>=r){b=m;L=l.L;}else{a=m+1;L=r;}if(L<=0)throw Error("prefix");
 }
 if(L!==1||!atlas.prime(a)||!atlas.prime(s.N-a))throw Error("witness");
 return {status:"witness",p:a,q:s.N-a,c,ledger};
}
function verify(P,A,B){
 const atlas=new A.Atlas();atlas.extend(16384);let joinChecks=0;
 const c=stats(),j=new Join(c);
 for(const p of [3,5,7,11,13,17,19,23,29,31])for(let m=2;m<=64;m++)if(m%p)for(let r=0;r<m;r+=Math.max(1,Math.floor(m/5)))for(let z=0;z<p;z++){
  const [x,n]=j.at(r,m,z,p);if(n!==m*p||x<0||x>=n||x%m!==r||x%p!==z)throw Error("inverse");joinChecks++;
 }
 let debtChecks=0,gainChecks=0,occurrenceChecks=0;
 function audit(s,w,L,D){
  const q=P.literal(s,w,3);if(q.L!==L||q.debt!==D.mass)throw Error("ledger");
  for(const [p,g] of q.gains){if(D.gains.get(p)!==g)throw Error("marginal");gainChecks++;}
  for(const e of D.byPoint.values()){const full=s.ps.filter(p=>e.x%p===0||(s.N-e.x)%p===0);
   if(JSON.stringify(full)!==JSON.stringify(e.ps)||e.live!==!w.some(p=>full.includes(p)))throw Error("occurrence");occurrenceChecks++;}
  debtChecks++;
 }
 const base={witness:0,unresolved:0,visits:0,crtTrials:0},next={witness:0,unresolved:0,c:stats(),steps:0},large={witness:0,unresolved:0,c:stats(),steps:0};
 function accum(z,r){z[r.status]++;for(const k of Object.keys(z.c))z.c[k]+=r.c[k];z.steps+=(r.ledger?.length||1)-1;}
 for(let N=128;N<=2048;N+=16){const s=P.state(N),b=B.solve(s,atlas,"cost",1000000,true),r=solve(s,atlas,B,{audit:(...args)=>audit(s,...args)});
  base[b.status]++;base.visits+=b.c.visits;base.crtTrials+=b.c.crtTrials;accum(next,r);
  if(r.status!==b.status||r.status==="witness"&&(r.p!==b.p||r.q!==b.q))throw Error("matched parity");
 }
 for(let N=4096;N<=16384;N+=512){const s=P.state(N),r=solve(s,atlas,B,{audit:(...args)=>audit(s,...args)});accum(large,r);}
 const cap=solve(P.state(2048),atlas,B,{cap:0}),obs=solve(P.state(2048),atlas,B,{observeCap:0});
 if(cap.status!=="unresolved"||obs.status!=="unresolved")throw Error("refusal");
 return {joinChecks,debtChecks,gainChecks,occurrenceChecks,base,next,large,capControl:cap.status,observeControl:obs.status};
}
if(typeof module!=="undefined")module.exports={Join,Debt,solve,verify};
if(typeof require!=="undefined"&&require.main===module){const P=require("./check_goldbach_adaptive_signed_debt_20261202.js"),A=require("./check_hyperfabric_cryptids_batch_20261202.js"),B=require("./check_goldbach_prime_support_capacity_20261202.js");console.log(JSON.stringify(verify(P,A,B),null,2));}
