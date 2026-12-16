"use strict";
function controls(P){
 let seed=369615,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,witness:0,refused:0,unknown:0,proofs:0,signedLeaves:0,globalChecks:0,tautologies:0};
 for(let t=0;t<240;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:6+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)Ws.push(W);}
  const D=[];
  for(let k=0;k<8;k++){const positive=C.map((_,j)=>j).filter(()=>rnd(5)===0),negative=C.map((_,j)=>j).filter(j=>!positive.includes(j)&&rnd(5)===0);if(Ws.every(w=>positive.some(j=>w.includes(j))||negative.some(j=>!w.includes(j))))D.push({ref:"s:"+k,positive,negative});}
  for(let k=0;k<3;k++){const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),yes=Ws.some(w=>w.every(j=>bank.includes(j))),z=P.acquire(C,n,[],bank,{exact:true,nodes:k===0?2:100000,work:1000000,demands:D,retainCubes:true,cubeExportWork:1000000});
   if(z.status==="WITNESS"){if(!yes)throw Error("witness");T.witness++;}else if(z.status==="REFUSED"){if(yes)throw Error("refusal");T.refused++;}else{if(k!==0)throw Error("unexpected cap");T.unknown++;}
   for(const cert of [z.cert,...(z.partial||[])].filter(Boolean)){const E=P.verify(C,n,cert,ref=>D.find(a=>a.ref===ref));T.proofs++;T.signedLeaves+=(cert.proof||[]).filter(a=>a.kind==="demand").length;for(const w of Ws){T.globalChecks++;if(!w.some(j=>E.includes(j)))throw Error("global signed return");}}
   T.queries++;T.tautologies+=z.T.externalTautologies||0;
  }T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_exact_phase_demand_20261215.js"))));
