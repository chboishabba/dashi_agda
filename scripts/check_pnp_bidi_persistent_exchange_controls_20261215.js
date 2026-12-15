"use strict";
function controls(E){
 let seed=369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,subsets:0,comparisons:0,guards:0,edges:0,exactHits:0,guardHits:0,imports:0,eligibleImports:0,importHits:0,tamperRejected:0,backjumps:0,zeroCaps:0};
 for(let t=0;t<350;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(11)},()=>{const s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);
  const W=[];for(let b=0;b<2**C.length;b++){T.subsets++;let a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)W.push(a);}
  let inventory;
  for(const [depth,mode,imp,backjump] of [[1,"none",false,false],[1,"exact",false,true],[1,"guard",false,true],[n/3,"none",false,false],[n/3,"exact",false,true],[n/3,"guard",false,true],[n/3,"anchor",true,true],[1,"anchor",true,true]]){
   const out=E.solve(C,n,X,[],{depth,mode,nodes:100000,inventory:imp?inventory:undefined,backjump});const v=E.replay(C,n,X,out);
   if(out.status==="UNKNOWN"||(out.status==="WITNESS")!==W.some(w=>w.filter(j=>!X.includes(j)).length<=depth))throw Error("oracle");
   if(depth===1&&mode==="guard")inventory=out.proofs;
   if(depth===n/3&&mode==="anchor")inventory=out.proofs;
   T.comparisons++;T.guards+=v.guards;T.edges+=v.edges;for(const k of ["exactHits","guardHits","importHits","backjumps"])T[k]+=out.T[k];T.imports+=out.T.imported;T.eligibleImports+=out.T.eligibleImported;
   if(out.proofs.length&&T.tamperRejected===0){let bad=JSON.parse(JSON.stringify(out));bad.proofs[0].limit++;let rejected=false;try{E.replay(C,n,X,bad)}catch(e){rejected=true}if(!rejected)throw Error("tamper");T.tamperRejected++;}
  }
  const q=E.solve(C,n,X,[],{nodes:0});E.replay(C,n,X,q);if(q.status!=="UNKNOWN")throw Error("cap");T.zeroCaps++;T.sources++;
 }
 return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_persistent_exchange_20261215.js"))));
