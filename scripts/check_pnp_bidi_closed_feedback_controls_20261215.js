"use strict";
function controls(F,E,strict,S){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let seed=369553,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const T={sources:0,comparisons:0,subsets:0,escapeDeleted:0,escapeRefusals:0,escapeSplits:0,escapeSplitBranches:0,feedbackSources:0,feedbackSubsets:0,feedbackComparisons:0,weldCalls:0,weldNodes:0,weldRefusals:0,weldWitnesses:0,weldCuts:0,feedbackGuards:0,feedbackCuts:0,tamperRejected:0,zeroCaps:0};
 function source(max){
  const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(max)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}return {n,C,X};
 }
 function witnesses(C,n,key){const W=[];for(let b=0;b<2**C.length;b++){T[key]++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)W.push(a);}return W;}
 const facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)};
 for(let t=0;t<500;t++){
  const {n,C,X}=source(12);if(t%3===0)C.push([n-3,n-2,n-1]);const W=witnesses(C,n,"subsets");
  const f=F.solve(C,n,X,[],{depth:n/3,nodes:8,meetEvery:1,meetMin:1,meetCap:6,meetTotal:24});F.replay(C,n,X,f,E);
  for(const opts of [{escape:true,escapeOnly:true,escapeSplit:true},{escape:true,escapeSplit:true},{escape:true,escapeOnly:true,escapeSplit:true,pins:[rnd(C.length)]}]){
   const z=E.solve(C,n,X,f.proofs,facade,{...opts,nodes:100000});E.replay(C,n,X,f.proofs,facade,z);ck(z.status===(W.some(w=>(opts.pins||[]).every(j=>w.includes(j)))?"WITNESS":"REFUSED"),"escape oracle");
   for(const k of ["escapeDeleted","escapeRefusals","escapeSplits","escapeSplitBranches"])T[k]+=z.T[k];T.comparisons++;
  }T.sources++;
 }
 seed=369876;
 for(let t=0;t<350;t++){
  const {n,C,X}=source(11);if(t%3===0)C.push([n-3,n-2,n-1]);const W=witnesses(C,n,"feedbackSubsets");
  const prior=F.solve(C,n,X,[],{nodes:3,meetEvery:1,meetCap:3,meetTotal:6});F.replay(C,n,X,prior,E);
  for(const opts of [{weldMin:0,weldCap:8},{weldMin:1,weldCap:4}]){
   const q=F.solve(C,n,X,[],{...opts,nodes:10000,inventory:prior.proofs,endpointWeld:E,weldEvery:1,weldTotal:10000,weldCalls:10000});F.replay(C,n,X,q,E);ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===!!W.length,"feedback oracle");
   for(const k of ["weldCalls","weldNodes","weldRefusals","weldWitnesses","weldCuts"])T[k]+=q.T[k];T.feedbackComparisons++;
   if(q.proofs.some(g=>g.kind==="welded")){
    const z=E.solve(C,n,X,q.proofs,facade,{nodes:10000,escape:true,escapeSplit:true,escapeOnly:true});const v=E.replay(C,n,X,q.proofs,facade,z);ck(z.status===(W.length?"WITNESS":"REFUSED"),"reverse feedback");T.feedbackComparisons++;T.feedbackGuards+=q.proofs.filter(g=>g.kind==="welded").length;T.feedbackCuts+=v.cuts;
    if(!T.tamperRejected){const bad=JSON.parse(JSON.stringify(q)),i=bad.proofs.findIndex(g=>g.kind==="welded");bad.proofs[i].baseCount=i+1;let rejected=false;try{F.replay(C,n,X,bad,E)}catch(x){rejected=true;}ck(rejected,"circular proof");T.tamperRejected++;}
   }
  }
  const q=F.solve(C,n,X,[],{nodes:0,inventory:prior.proofs,endpointWeld:E,weldEvery:1,weldTotal:10});F.replay(C,n,X,q,E);ck(q.status==="UNKNOWN","cap");T.zeroCaps++;T.feedbackSources++;
 }
 T.strict=strict(F,E);T.reduction=S.controls();return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_persistent_exchange_20261215.js"),require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),require("./check_pnp_bidi_escape_split_strict_20261215.js").strict,require("./check_pnp_bidi_one_deficit_switch_reduction_20261215.js"))));
