"use strict";
function controls(E,H){
 const ck=(a,m)=>{if(!a)throw Error(m)};
 let seed=3691548,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const T={systems:0,assignments:0,fixedPoints:0,projectedHits:0,oneHotChecks:0,coupledComparisons:0,coupledSubsets:0,coupledRemoved:0,coupledRefusals:0,rootComparisons:0,rootSubsets:0,tamperRejected:0};
 const source=(n,m)=>Array.from({length:m},()=>{const s=new Set();while(s.size<3)s.add(rnd(n));return [...s]});
 for(let i=0;i<400;i++){
   const n=[3,6,9][rnd(3)],m=1+rnd(8),C=source(n,m),s=E.prepare(C,n,[]),z=E.state(s,[]);
   for(const p of [2,3]){
     const counts={affineWordOps:0,affinePivots:0,affineRowChecks:0,projectedPivots:0};
     const a=E.affine(s,z,p,counts,true),old=E.affine(s,z,p,counts,false);T.systems++;
     if(a?.kind==="projected-contract"){ck(!old,"strict projection");T.projectedHits++;}
     const W=[];for(let t=0;t<p**m;t++){let q=t,v=[];for(let j=0;j<m;j++){v.push(q%p);q=Math.floor(q/p);}T.assignments++;if(z.U.every(r=>z.post[r].reduce((x,j)=>x+v[j],0)%p===1))W.push(v);}
     if(a?.kind==="affine-refusal")ck(!W.length,"affine refusal");
     else if(!a){T.fixedPoints++;for(const r of z.U)for(const j of z.post[r]){T.oneHotChecks++;ck(W.some(v=>z.post[r].every(k=>v[k]===Number(k===j))),"incomplete local annihilator");}}
     else for(const q of a.checks||[a])for(const j of q.removed)ck(!W.some(v=>z.post[q.row].every(k=>v[k]===Number(k===j))),"invalid exclusion");
   }
 }
 seed=369923;
 for(let t=0;t<700;t++){
   const n=[6,9,12][rnd(3)],m=4+rnd(10),C=source(n,m);
   if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
   const cuts=Array.from({length:1+rnd(4)},()=>({bank:C.map((_,j)=>j).filter(()=>rnd(2)),min:rnd(n/3+1)}));
   let yes=false;for(let b=0;b<2**C.length;b++){T.coupledSubsets++;let J=C.map((_,j)=>j).filter(j=>b>>j&1);if(J.length!==n/3)continue;if(new Set(J.flatMap(j=>C[j])).size===n&&cuts.every(c=>J.filter(j=>!c.bank.includes(j)).length>=c.min))yes=true;}
   for(const coupled of [true,false]){
     const o=E.solve(C,n,cuts,{nodes:100000,coupled});E.replay(C,n,cuts,{},o);ck(o.status===(yes?"WITNESS":"REFUSED_GIVEN_CUTS"),"coupled oracle");
     T.coupledComparisons++;T.coupledRemoved+=o.T.coupledRemoved;T.coupledRefusals+=o.T.coupledRefusals;
   }
 }
 const C=[[0,3,2],[5,3,0],[4,5,3],[4,0,5],[4,3,2],[0,1,2],[3,4,5]],cuts=[{bank:[0,5,6],min:0},{bank:[2,4],min:1},{bank:[0,2,4,6],min:1},{bank:[5],min:1}];
 const o=E.solve(C,6,cuts,{nodes:100});ck(o.proof.kind==="coupled-contract","strict coupled");E.replay(C,6,cuts,{},o);
 const bad=JSON.parse(JSON.stringify(o));bad.proof.removed.push(5);let rejected=false;try{E.replay(C,6,cuts,{},bad);}catch(e){rejected=true;}ck(rejected,"tampered charge");T.tamperRejected++;
 for(let t=0;t<240;t++){
   const n=[6,9,12][rnd(3)],C=source(n,1+rnd(9)),X=[];
   for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}
   if(t%2===0)C.push([n-3,n-2,n-1]);
   let yes=false;for(let b=0;b<2**C.length;b++){T.rootSubsets++;const J=C.map((_,j)=>j).filter(j=>b>>j&1);if(J.length===n/3&&new Set(J.flatMap(j=>C[j])).size===n)yes=true;}
   const z=H.rooted(C,n,X,[],{nodes:100000,depth:n/3,seed:t});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"rooted oracle");T.rootComparisons++;
 }
 return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_joint_row_price_20261215.js"),require("./check_pnp_bidi_hole_rooted_exchange_20261215.js"))));
