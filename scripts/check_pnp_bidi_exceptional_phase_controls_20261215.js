"use strict";
function parameterControls(E){
 let seed=369535,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const T={queries:0,assignments:0,witness:0,refused:0,leaves:0,matchingRefusals:0,tamper:0,sourceQueries:0,sourceSubsets:0,globalChecks:0,returned:0,caps:0};
 const ck=(x,m)=>{if(!x)throw Error(m)};
 for(let t=0;t<500;t++){
  const k=1+rnd(10),F=Array.from({length:1+rnd(8)},()=>Array.from({length:k},(_,p)=>p).filter(()=>rnd(3)===0).map(p=>[p,rnd(2)]));
  let yes=false;for(let b=0;b<2**k;b++){T.assignments++;if(F.every(a=>a.filter(([p,v])=>(b>>p&1)===v).length===1))yes=true;}
  const z=E.parameter(k,F);E.replayParameter(k,F,z);ck(z.status===(yes?"WITNESS":"REFUSED"),"parameter oracle");T.queries++;T.witness+=yes;T.refused+=!yes;T.leaves+=z.T.leaves;T.matchingRefusals+=z.T.matchingRefusals;
  if(!T.tamper&&z.status==="REFUSED"&&z.proof.length>1){let bad={...z,proof:z.proof.slice(1)},ok=false;try{E.replayParameter(k,F,bad)}catch(e){ok=true;}ck(ok,"missing exceptional assignment");T.tamper++;}
 }
 for(let t=0;t<200;t++){
  const n=6+3*rnd(2),C=Array.from({length:4+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.sourceSubsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)Ws.push(W);}
  for(let q=0;q<3;q++){
   const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),pins=q&&bank.length?[bank[rnd(bank.length)]]:[],yes=Ws.some(w=>pins.every(j=>w.includes(j))&&w.every(j=>bank.includes(j))),z=E.acquire(C,n,bank,pins,{parameter:true,exceptionLimit:16,work:10000000,reopen:4});
   ck(z.status===(yes?"WITNESS":"REFUSED"),"source parameter oracle");T.sourceQueries++;
   if(z.status==="REFUSED"){const D=E.verifyReturn(C,n,z.cert);T.returned++;for(const W of Ws){ck(W.some(j=>D.includes(j)),"global return");T.globalChecks++;}}
   else E.replay(C,n,bank,pins,z);
  }
  ck(E.acquire(C,n,C.map((_,j)=>j),[],{parameter:true,work:0}).status==="UNKNOWN","cap");T.caps++;
 }return T;
}
module.exports={parameterControls};
if(require.main===module)console.log(JSON.stringify(parameterControls(require("./check_pnp_bidi_degree_two_phase_matching_20261215.js").engine())));
