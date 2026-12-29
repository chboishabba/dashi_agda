// Section107 shared paid OR frontier. Reuses actual producer APIs.
// UNKNOWN/NO_VERIFIED_EXIT never promoted to original UNSAT.
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i);
// Same named suffix coordinates only. Clause subsumption is a sufficient
// implication certificate, not an equivalence test or arbitrary SAT oracle.
function residual(F,pins,pay){
 let a=new Map(pins.map(l=>[Math.abs(l),l]));
 let out=[];pay(1+pins.length);
 for(let c of F){pay(1+c.length);if(c.some(l=>a.get(Math.abs(l))===l))continue;
  let d=[...new Set(c.filter(l=>!a.has(Math.abs(l))))];
  if(d.some(l=>d.includes(-l)))continue;
  out.push(d)}
 return out;
}
function weaker(A,B,pay){
 for(let a of A){let found=false;
  for(let b of B){pay(1+a.length+b.length+a.length*b.length);
   if(b.every(l=>a.includes(l))){found=true;break}}
  if(!found)return false}
 return true;
}
// Capped union bound over the actual residual, not model-count acquisition.
// Return null on an excessive bound. Never interpret refusal as UNSAT.
function sparseBound(R,free,limit,pay){
 ck(Number.isSafeInteger(free)&&free>=0&&Number.isSafeInteger(limit)&&limit>=0,"sparse cap");
 let k=0;
 for(const c of R){
  pay(1+c.length);let s=new Set(c);
  if([...s].some(l=>s.has(-l)))continue;
  let e=free-new Set([...s].map(Math.abs)).size;
  ck(e>=0,"residual scope");
  if(e>=53)return null;
  let v=2**e;if(v>limit-k)return null;k+=v;
 }
 if(free<53&&k>=2**free)return null;
 return k;
}
function kernel(M,Two,Gauge,Signed){
 function solve(n,F,cap,options={}){
  ck(Number.isSafeInteger(n)&&n>=1&&Number.isSafeInteger(cap)&&cap>=0&&F.every(c=>c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)),"source");
  let B=new M.Work(cap),front=[[]],active=null,stats={nodes:0,splits:0,empty:0,attempts:0,refusals:0,peak:1,exits:{},charges:{},dominanceDrops:0,dominanceProbes:0},width=1+n+F.reduce((s,c)=>s+1+c.length,0);
  function pay(k,v=1){B.pay(v);stats.charges[k]=(stats.charges[k]||0)+v}
  function meter(k,budget){
   let a=new M.Work(Math.min(B.left,budget));
   return {cap:a.cap,get left(){return a.left},pay(v=1){a.pay(v);pay(k,v)}}
  }
  const result=(status,extra={})=>{ck(Object.values(stats.charges).reduce((s,v)=>s+v,0)===cap-B.left,"ledger");return {status,work:cap-B.left,left:B.left,remaining:front.length,stats,...extra}};
  try{
   pay("source",width);
   while(front.length){
    pay("frontier",1);let pins=front.pop();active=pins;let G=[...F,...pins.map(l=>[l])],cost=width+2*pins.length;
    pay("source",cost);stats.nodes++;
    let assignment=new Map(pins.map(l=>[Math.abs(l),l>0]));
    let impossible=F.some(c=>c.every(l=>assignment.has(Math.abs(l))&&assignment.get(Math.abs(l))!==(l>0)));
    if(impossible){stats.empty++;active=null;continue}
    let guess=0n;for(let c of G)if(c.length===1&&c[0]>0)guess|=1n<<BigInt(c[0]-1);
    function verify(x){pay("verify",2*cost);return M.valid(G,x)&&M.valid(F,x)}
    if(verify(guess)){stats.exits.guess=(stats.exits.guess||0)+1;return result("WITNESS",{witness:String(guess)})}
    if(options.sparseLimit!==undefined&&options.sparseLimit>0){
     const free=seq(n).map(i=>i+1).filter(i=>!assignment.has(i));
     pay("sparse",1+n);
     const R=residual(F,pins,v=>pay("sparse",v));
     const k=sparseBound(R,free.length,options.sparseLimit,v=>pay("sparse",v));
     stats.sparseAttempts=(stats.sparseAttempts||0)+1;
     if(k!==null){
      let base=0n;for(const [j,b] of assignment)if(b)base|=1n<<BigInt(j-1);
      for(let t=0;t<=k;t++){
       pay("sparse",1+n);let x=base;
       for(let j=0;j<free.length;j++)if((BigInt(t)>>BigInt(j))&1n)x|=1n<<BigInt(free[j]-1);
       if(verify(x)){stats.exits.sparse=(stats.exits.sparse||0)+1;return result("WITNESS",{witness:String(x)})}
      }
      ck(false,"certified sparse bound failed");
     }
    }
    let quota=options.quota??Math.max(64,8*cost*cost);
    for(let [name,fn] of [
      ["gauge",a=>Gauge.solve(n,G,0,a)],
      ["component",a=>Two.solve(n,G,1,a,true,true)],
      ["signed",a=>Signed.portfolio(G,n,4,a,"gated",true)]
    ]){
     if(options.skip===true)break;
     if(B.left<=2*cost+2)break;
     let a=meter(name,Math.min(quota,B.left-2*cost-2)),z;stats.attempts++;
     try{z=fn(a)}catch(e){if(!(e instanceof M.Refusal))throw e;stats.refusals++;continue}
     if(z.status!=="WITNESS"){stats.refusals+=+(z.status==="UNKNOWN");continue}
     let x=BigInt(z.witness);ck(verify(x),"donor original witness");stats.exits[name]=(stats.exits[name]||0)+1;return result("WITNESS",{witness:String(x)})
    }
    if(pins.length===n){active=null;continue;}
    let j=seq(n).map(i=>i+1).find(i=>!assignment.has(i));
    pay("split",2+2*pins.length);
    let children=[[...pins,j],[...pins,-j]];
    if(options.dominance){
     // Transaction: on budget refusal keep the parent and all old
     // pending prefixes; commit the filtered frontier only after payment.
     let depth=pins.length+1,keep=front.filter(p=>p.length!==depth),
       pool=front.filter(p=>p.length===depth).concat(children),antichain=[];
     let meter=v=>pay("dominance",v);
     meter(1+front.length+pool.length);
     for(let p of pool){
      let R=residual(F,p,meter),dominated=false,remove=[];
      for(let i=0;i<antichain.length;i++){
       stats.dominanceProbes++;
       if(weaker(antichain[i].R,R,meter)){dominated=true;break}
       if(weaker(R,antichain[i].R,meter))remove.push(i)
      }
      if(dominated)continue;
      antichain=antichain.filter((_,i)=>!remove.includes(i));antichain.push({p,R})
     }
     stats.dominanceDrops+=pool.length-antichain.length;
     front=keep.concat(antichain.map(z=>z.p))
    }else front.push(...children);
    stats.splits++;active=null;stats.peak=Math.max(stats.peak,front.length);
   }
   return result("NO_VERIFIED_EXIT");
  }catch(e){if(!(e instanceof M.Refusal))throw e;if(active!==null)front.push(active);return result("UNKNOWN",{frontier:front})}
 }
 // Restart race: geometrically increasing caps, independently charge
 // each invocation. The bound is in successful tested cap, not the
 // smallest arbitrary cap or the internal work of a successful call.
 function race(n,F,cap,quota=4096){
  let spent=0,rounds=0,attempts=[];
  for(let limit=1;spent<cap;limit*=2){
   rounds++;
   for(let skip of [true,false]){
    let allocation=Math.min(limit,cap-spent);if(allocation<=0)break;
    let z=solve(n,F,allocation,{skip,quota});spent+=z.work;
    attempts.push({skip,limit:allocation,status:z.status,work:z.work});
    if(z.status==="WITNESS"){ck(M.valid(F,BigInt(z.witness)),"race witness");
     ck(spent<=4*limit,"doubling reservation bound");
     return {status:"WITNESS",witness:z.witness,work:spent,rounds,attempts}}
    if(skip&&z.status==="NO_VERIFIED_EXIT")return {status:"NO_VERIFIED_EXIT",work:spent,rounds,attempts};
   }
   if(limit>=cap)break;
  }
  return {status:"UNKNOWN",work:spent,rounds,attempts};
 }
 return {solve,race};
}
function campaign(K,M){
 let seed=107369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,inhabited=0,witnesses=0,noExit=0,zero=0,lowRefusal=0,logical=0,splitNodes=0,donorExits={},pureWork=0,hybridWork=0,raceWork=0,raceChecks=0,maxRaceRatio=0;
 for(let n=1;n<=6;n++)for(let t=0;t<30;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  let sat=seq(2**n).some(x=>M.valid(F,BigInt(x)));
  let z=K.solve(n,F,2000000,{quota:4096}),p=K.solve(n,F,2000000,{skip:true});
  ck((z.status==="WITNESS")===sat&&(p.status==="WITNESS")===sat&&z.status!=="UNKNOWN"&&p.status!=="UNKNOWN","complete finite cohort");
  if(sat){inhabited++;witnesses++;ck(M.valid(F,BigInt(z.witness))&&M.valid(F,BigInt(p.witness)),"independent truth")}else noExit++;
  let race=K.race(n,F,2000000);ck((race.status==="WITNESS")===sat&&race.status!=="UNKNOWN","race complete finite");if(sat)ck(M.valid(F,BigInt(race.witness)),"race original");raceWork+=race.work;raceChecks++;maxRaceRatio=Math.max(maxRaceRatio,race.work/Math.max(1,p.work));
  let q=K.solve(n,F,0);ck(q.status==="UNKNOWN","zero cap");zero++;
  let a=K.solve(n,F,8);ck(a.work<=8);if(a.status==="WITNESS")ck(M.valid(F,BigInt(a.witness)));else lowRefusal+=+(a.status==="UNKNOWN");
  for(let [k,v] of Object.entries(z.stats.exits))donorExits[k]=(donorExits[k]||0)+v;
  fixtures++;logical+=z.work;splitNodes+=z.stats.splits;pureWork+=p.work;hybridWork+=z.work;
 }
 return {fixtures,inhabited,witnesses,noExit,zero,lowRefusal,logical,splitNodes,donorExits,pureWork,hybridWork,raceWork,raceChecks,maxRaceRatio};
}
module.exports=kernel;module.exports.campaign=campaign;module.exports.residual=residual;module.exports.weaker=weaker;module.exports.sparseBound=sparseBound;
if(require.main===module){let M=require("./check_pnp_mixed_source_certificate_20261129.js"),Two=require("./check_pnp_section101_weak_backdoor_20261202.js")(M),G=require("./check_pnp_section103_gauge_autarky_20261202.js")(M,Two),S=require("./check_pnp_section94_weighted_sector_20261202.js");console.log(JSON.stringify(campaign(kernel(M,Two,G,S),M),null,2))}
