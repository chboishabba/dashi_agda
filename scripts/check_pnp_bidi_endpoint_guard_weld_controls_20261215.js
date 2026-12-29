"use strict";
function controls(F,E){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369553,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const T={sources:0,subsets:0,forwardComparisons:0,backwardComparisons:0,pinnedComparisons:0,meetCalls:0,meetNodes:0,meetRefusals:0,meetWitnesses:0,hitRowsSaved:0,meetHitRowsSaved:0,globalCuts:0,globalRefusals:0,importedProofs:0,tamperRejected:0,zeroCaps:0};
 const source=()=>{const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(11)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}return {n,C,X}};
 for(let t=0;t<450;t++){
  const {n,C,X}=source();if(t%3===0)C.push([n-3,n-2,n-1]);const W=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)W.push(a);}
  let inv=[];
  for(const opts of [{nodes:100000,meetEvery:1,meetMin:0,meetCap:12,meetTotal:100000},{nodes:100000,meetEvery:1,meetMin:1,meetCap:4,meetTotal:100000}]){
   const z=F.solve(C,n,X,[],opts);F.replay(C,n,X,z);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===!!W.length,"forward oracle");T.forwardComparisons++;
   for(const k of ["meetCalls","meetNodes","meetRefusals","meetWitnesses","hitRowsSaved","meetHitRowsSaved"])T[k]+=z.T[k];
   inv=z.proofs;
   if(!T.tamperRejected&&inv.some(p=>p.kind==="endpoint")){
    const bad=JSON.parse(JSON.stringify(z)),g=bad.proofs.find(p=>p.kind==="endpoint");g.endpoint.proofs[g.endpoint.result.id].steps=[];
    // If the pivot already had no original payers this mutation is a no-op.
    const original=z.proofs.find(p=>p.kind==="endpoint");if(original.endpoint.proofs[original.endpoint.result.id].steps.length){
     let rejected=false;try{F.replay(C,n,X,bad)}catch(e){rejected=true;}ck(rejected,"tamper");T.tamperRejected++;
    }
   }
  }
  // Feed a capped mixed proof inventory, even when its root is incomplete,
  // into the independent unrestricted backward endpoint.
  const f=F.solve(C,n,X,[],{depth:n/3,nodes:6,meetEvery:1,meetMin:1,meetCap:4,meetTotal:16});F.replay(C,n,X,f);
  inv=f.proofs;T.importedProofs+=inv.length;
  for(const [pins,inventory] of [[[],[]],[[],inv],[[rnd(C.length)],inv]]){
   const z=E.solve(C,n,X,inventory,F,{nodes:100000,pins});const v=E.replay(C,n,X,inventory,F,z);
   ck(z.status===(W.some(w=>pins.every(j=>w.includes(j)))?"WITNESS":"REFUSED"),"backward oracle");
   if(pins.length)T.pinnedComparisons++;else T.backwardComparisons++;T.globalCuts+=v.cuts;T.globalRefusals+=z.T.guardRefusals;
  }
  const z=F.solve(C,n,X,[],{nodes:0,meetEvery:1,meetCap:10,meetTotal:10});F.replay(C,n,X,z);ck(z.status==="UNKNOWN","zero cap");T.zeroCaps++;T.sources++;
 }
 return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_persistent_exchange_20261215.js"),require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"))));
