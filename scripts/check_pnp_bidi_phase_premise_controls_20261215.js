"use strict";
function controls(Q){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369802,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={sources:0,subsets:0,queries:0,external:0,units:0,conflicts:0,leafProofs:0,globalChecks:0,cubes:0,dependencyCertificates:0,tamper:0};
 for(let t=0;t<300;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:8+rnd(8)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)Ws.push(a);}
  // Known original necessary clauses, independently checked by the oracle;
  // include both row clauses and arbitrary stronger true clauses.
  const D=Array.from({length:n},(_,r)=>({ref:"row:"+r,columns:C.flatMap((c,j)=>c.includes(r)?[j]:[])}));
  for(let k=0;k<4;k++){const E=C.map((_,j)=>j).filter(()=>rnd(3)===0);if(Ws.every(w=>w.some(j=>E.includes(j))))D.push({ref:"oracle:"+k,columns:E});}
  const map=new Map(D.map(a=>[a.ref,a.columns])),get=ref=>map.get(ref);
  for(const nodes of [2,100000]){
   const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),ys=Ws.filter(w=>w.every(j=>bank.includes(j))),z=Q.acquire(C,n,[],bank,{exact:true,work:1000000,nodes,demands:D,retainCubes:true,cubeExportWork:1000000});
   if(nodes>2)ck(z.status===(ys.length?"WITNESS":"REFUSED"),"exact oracle");
   if(z.status==="WITNESS")ck(ys.some(w=>w.every(j=>z.W.includes(j))),"witness");
   if(z.status==="REFUSED")ck(!ys.length,"refusal");
   for(const cert of [z.cert,...(z.partial||[])].filter(Boolean)){
    const E=Q.verify(C,n,cert,get);for(const w of Ws){ck(w.some(j=>E.includes(j)),"global");T.globalChecks++;}
    if(cert.kind==="integral-cube")T.cubes++;
    if(cert.proof?.some(p=>p.kind==="demand")){
     T.dependencyCertificates++;
     if(!T.tamper){let rejected=false;try{Q.verify(C,n,cert,()=>undefined)}catch(e){rejected=true;}ck(rejected,"missing premise");T.tamper++;}
    }
   }
   T.queries++;T.external+=z.T.externalDemands||0;T.units+=z.T.externalUnits||0;T.conflicts+=z.T.externalConflicts||0;T.leafProofs+=z.T.externalProofs||0;
  }T.sources++;
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_exact_phase_demand_20261215.js"))));
