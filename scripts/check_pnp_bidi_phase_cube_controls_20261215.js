"use strict";
function controls(Q){
 const ck=(x,m)=>{if(!x)throw Error(m)},rng=seed=>n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let rnd=rng(369701),T={sources:0,subsets:0,complete:0,capped:0,cubes:0,globalChecks:0,proofNodes:0,strict:0,tamper:0};
 for(let t=0;t<450;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:8+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)Ws.push(a);}
  const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),pins=[],ys=Ws.filter(w=>w.every(j=>bank.includes(j)));
  const z=Q.acquire(C,n,pins,bank,{exact:true,work:1000000,nodes:100000});ck(z.status===(ys.length?"WITNESS":"REFUSED"),"complete");
  if(z.status==="REFUSED")Q.verify(C,n,z.cert);T.complete++;
  for(const nodes of [2,4,8]){
   const q=Q.acquire(C,n,pins,bank,{exact:true,work:1000000,nodes,retainCubes:true,cubeLimit:16,cubeExportWork:1000000});
   if(q.status==="UNKNOWN"){T.capped++;for(const cert of q.partial||[]){
    const E=Q.verify(C,n,cert);T.cubes++;T.proofNodes+=cert.proof.length;
    for(const w of Ws){ck(w.some(j=>E.includes(j)),"global partial demand");T.globalChecks++;}
    if(Ws.length)T.strict++;
    if(!T.tamper){const bad=JSON.parse(JSON.stringify(cert));bad.lifts.pop();let rejected=false;try{Q.verify(C,n,bad)}catch(e){rejected=true;}ck(rejected,"partial tamper");T.tamper++;}
   }}else ck(q.status===z.status,"bounded exact");
  }T.sources++;
 }
 return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_exact_phase_demand_20261215.js"))));
