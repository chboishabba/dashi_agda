"use strict";
function controls(F,W,O,E){
 const ck=(x,m)=>{if(!x)throw Error(m)},rndFactory=seed=>n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const source=(rnd,t,max)=>{const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(max)},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);return {n,C,X}};
 const enumerate=(C,n,T)=>{const Ws=[],prefixes=[];for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1),p=new Set(a.flatMap(j=>C[j]));if(p.size===3*a.length){prefixes.push({a,p});if(p.size===n)Ws.push(a);}}return {Ws,prefixes}};
 let rnd=rndFactory(369719),T={sources:0,subsets:0,queries:0,crossings:0,crossHits:0,guardDemands:0,learned:0,learnedAliases:0,tamperRejected:0,allTilingChecks:0,zeroCaps:0};
 for(let t=0;t<300;t++){
  const {n,C,X}=source(rnd,t,12),{Ws,prefixes}=enumerate(C,n,T),f=F.solve(C,n,X,[],{nodes:8,meetEvery:1,meetMin:1,meetCap:6,meetTotal:24}),S=E.session(C,n,X,f.proofs,F);
  for(let k=0;k<4;k++){
   const bank=C.map((_,j)=>j).filter(()=>rnd(4)!==0),pins=bank.length&&k?[bank[rnd(bank.length)]]:[],z=S.solve({bank,pins,nodes:10000,work:1000000}),v=E.replay(C,n,X,f.proofs,F,z);
   ck(z.status===(Ws.some(w=>w.every(j=>bank.includes(j))&&pins.every(j=>w.includes(j)))?"WITNESS":"REFUSED"),"query oracle");
   T.queries++;T.guardDemands+=z.T.guardDemands;T.learned+=z.T.retainedAfter-z.T.retainedBefore;T.learnedAliases+=z.T.learnedAliases;T.crossHits+=z.T.crossHits;
   if(v.crossing){T.crossings++;const bits=h=>Array.from({length:n},(_,r)=>r).filter(r=>BigInt("0x"+h)&(1n<<BigInt(r))),pos=bits(v.crossing.pos),neg=bits(v.crossing.neg);
    for(const {a,p} of prefixes)if(pos.every(r=>p.has(r))&&neg.every(r=>!p.has(r))){T.allTilingChecks++;ck(!Ws.some(w=>a.every(j=>w.includes(j))),"cross oracle");}
    if(!T.tamperRejected&&z.crossing.pairs.length){const bad=JSON.parse(JSON.stringify(z));bad.crossing.pairs.pop();let rejected=false;try{E.replay(C,n,X,f.proofs,F,bad)}catch(e){rejected=true;}ck(rejected,"cross tamper");T.tamperRejected++;}
   }
  }
  const q=S.solve({nodes:0,work:0});E.replay(C,n,X,f.proofs,F,q);ck(q.status==="UNKNOWN","cap");T.zeroCaps++;T.sources++;
 }
 rnd=rndFactory(369735);let B={sources:0,subsets:0,comparisons:0,returnedComparisons:0,refusals:0,witnesses:0,crossings:0,tamper:0};
 for(let t=0;t<300;t++){
  const {n,C,X}=source(rnd,t,11),{Ws}=enumerate(C,n,B),prior=F.solve(C,n,X,[],{nodes:3,meetEvery:1,meetCap:3,meetTotal:6});
  for(const min of [0,1]){
   const q=F.solve(C,n,X,[],{nodes:10000,inventory:prior.proofs,endpointWeld:E,weldMin:min,weldEvery:1,weldTotal:10000,weldCap:1000,weldDemandWork:100000});F.replay(C,n,X,q,E);
   ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===!!Ws.length,"forward oracle");B.comparisons++;B.refusals+=q.T.weldRefusals;B.witnesses+=q.T.weldWitnesses;B.crossings+=q.T.weldDemandCrossings;
   if(q.proofs.some(g=>g.scope==="crossing")){
    const facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)},z=O.solve(C,n,X,q.proofs,facade,{nodes:10000,escape:true,escapeOnly:true});O.replay(C,n,X,q.proofs,facade,z);ck(z.status===(Ws.length?"WITNESS":"REFUSED"),"return oracle");B.returnedComparisons++;
    if(!B.tamper){const bad=JSON.parse(JSON.stringify(q)),g=bad.proofs.find(g=>g.scope==="crossing");g.pos=(BigInt("0x"+g.pos)^1n).toString(16);let rejected=false;try{F.replay(C,n,X,bad,E)}catch(e){rejected=true;}ck(rejected,"forward tamper");B.tamper++;}
   }
  }B.sources++;
 }
 return {query:T,feedback:B};
}
module.exports={controls};
if(require.main===module){const F=require("./check_pnp_bidi_persistent_exchange_20261215.js"),W=require("./check_pnp_bidi_watched_requirements_20261214.js"),O=require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),E=require("./check_pnp_bidi_global_payment_demands_20261215.js").engine(W,O);console.log(JSON.stringify(controls(F,W,O,E)));}
