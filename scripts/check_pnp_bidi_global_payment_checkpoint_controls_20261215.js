"use strict";
function controls(F,E){
 let seed=369723,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,comparisons:0,subsets:0,imports:0,guardImports:0,tamperRejected:0,aliases:0};
 for(let t=0;t<200;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(11)},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)Ws.push(a);}
  const f=F.solve(C,n,X,[],{nodes:8,meetEvery:1,meetMin:1,meetCap:6,meetTotal:24}),S=E.session(C,n,X,f.proofs,F);
  S.solve({nodes:3,cross:false});const cp=JSON.parse(JSON.stringify(S.checkpoint()));E.replay(C,n,X,f.proofs,F,cp);const Q=E.session(C,n,X,f.proofs,F,cp);T.imports+=cp.demand.learned.length;T.guardImports+=cp.demand.guards.length;
  for(let k=0;k<2;k++){const bank=C.map((_,j)=>j).filter(()=>rnd(4)!==0),pins=bank.length&&k?[bank[rnd(bank.length)]]:[],z=Q.solve({bank,pins,nodes:10000,work:1000000});E.replay(C,n,X,f.proofs,F,z);if(z.status!==(Ws.some(w=>w.every(j=>bank.includes(j))&&pins.every(j=>w.includes(j)))?"WITNESS":"REFUSED"))throw Error("checkpoint oracle");T.comparisons++;T.aliases+=z.T.learnedAliases;}
  if(!T.tamperRejected&&cp.demand.learned.length){cp.demand.learned[0].base="d:99999";let rejected=false;try{E.session(C,n,X,f.proofs,F,cp)}catch(e){rejected=true}if(!rejected)throw Error("checkpoint tamper");T.tamperRejected++;}
  T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module){const F=require("./check_pnp_bidi_persistent_exchange_20261215.js"),W=require("./check_pnp_bidi_watched_requirements_20261214.js"),O=require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),E=require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(W,O);console.log(JSON.stringify(controls(F,E)));}
