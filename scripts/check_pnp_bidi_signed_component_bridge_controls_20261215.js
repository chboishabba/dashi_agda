"use strict";
function controls(E){
 let seed=369875,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,guardQueries:0,bridgeQueries:0,dependencies:0,returned:0,globalChecks:0,returnQueries:0,returnDemandBranches:0,tamper:0,strictDependency:0};
 for(let t=0;t<240;t++){
  const n=[6,9,12][rnd(3)],C=Array.from({length:7+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
  const Y=C.map((_,j)=>j).filter(()=>rnd(3)===0).slice(0,n/3+1),Ws=[];for(let b=0;b<2**C.length;b++){T.subsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)Ws.push(W);}
  const q=E.solve(C,n,Y,{guarded:true,nodes:20,work:1000000});E.replay(C,n,Y,q);T.guardQueries++;if(!q.proof.length)continue;T.sources++;
  const D=E.admit(C,n,Y,q);for(const d of D)for(const w of Ws){T.globalChecks++;if(!d.positive.some(j=>w.includes(j))&&!d.negative.some(j=>!w.includes(j)))throw Error("signed guard");}
  for(let k=0;k<3;k++){
   const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),b=E.phaseBridge(C,n,Y,q,{bank,nodes:10000,work:1000000,limit:32});
   if(b.status!==(Ws.some(w=>w.every(j=>bank.includes(j)))?"WITNESS":"REFUSED"))throw Error("bridge oracle");
   T.bridgeQueries++;T.dependencies+=b.dependencies;T.returned+=b.payments.length;
   for(const p of b.payments)for(const w of Ws){T.globalChecks++;if(!w.some(j=>p.includes(j)))throw Error("global return");}
   if(b.external.certs.length){const Z=C.map((_,j)=>j).filter(()=>rnd(3)===0).slice(0,n/3+1),z=E.solve(C,n,Z,{guarded:k%2===0,nodes:10000,work:1000000,external:b.external});E.replay(C,n,Z,z);if(z.status!==(Ws.length?"WITNESS":"REFUSED"))throw Error("returned oracle");T.returnQueries++;T.returnDemandBranches+=z.T.demandBranches;
    if(b.dependencies){T.strictDependency++;if(!T.tamper){const bad=JSON.parse(JSON.stringify(z));bad.external.chosen=[];let rejected=false;try{E.replay(C,n,Z,bad)}catch(e){rejected=true;}if(!rejected)throw Error("missing signed premise");T.tamper++;}}
   }
  }
 }return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_signed_component_exchange_20261215.js").engine(require("./check_pnp_bidi_exact_phase_demand_20261215.js")))));
