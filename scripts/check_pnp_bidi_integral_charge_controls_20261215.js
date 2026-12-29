"use strict";
function controls(E){
 const ck=(v,m)=>{if(!v)throw Error(m)},T={sources:0,subsets:0,oracleComparisons:0,priceRemoved:0,affineRemoved:0,affineRefusals:0,zeroCaps:0,tampered:0,identityChecks:0,strictChain:0,fracControl:0};
 let seed=3691548,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const check=(C,n,cuts,opts,expected)=>{
   const o=E.solve(C,n,cuts,opts);E.replay(C,n,cuts,opts,o);ck(o.status===expected,"oracle status");
   T.oracleComparisons++;for(const k of ["priceRemoved","affineRemoved","affineRefusals"])T[k]+=o.T[k];return o;
 };
 const C=[[6,2,0],[2,3,7],[3,8,1],[2,3,8],[6,1,5],[0,1,6],[7,2,3],[3,4,1]],cuts=[{bank:[0,3],min:3}];
 const strict=check(C,9,cuts,{nodes:2,trials:24},"REFUSED_GIVEN_CUTS");
 ck(strict.proof.kind==="price-contract"&&strict.proof.child.kind==="affine-refusal","strict chain");
 ck(E.solve(C,9,cuts,{nodes:1,trials:24}).status==="UNKNOWN","capped chain");T.strictChain++;
 for(const f of [q=>q.proof.removed.pop(),q=>q.proof.child.lambda.fill(0),q=>q.proof.u.fill(0)]){
   const bad=JSON.parse(JSON.stringify(strict));f(bad);let refused=false;try{E.replay(C,9,cuts,{},bad)}catch(e){refused=true}ck(refused,"tamper");T.tampered++;
 }
 const tetra=[];for(let a=0;a<12;a+=4)for(let j=0;j<4;j++)tetra.push([0,1,2,3].filter(k=>k!==j).map(k=>a+k));
 const t=check(tetra,12,[],{nodes:2},"REFUSED_GIVEN_CUTS");
 ck(t.T.affineRefusals===1&&t.T.contractions===1,"fractional defect");T.fracControl++;
 for(let trial=0;trial<450;trial++){
   const n=[3,6,9,12][rnd(4)],m=1+rnd(13),C=[];
   for(let j=0;j<m;j++){const a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a]);}
   // Add a known cover in some tests to force non-vacuous soundness checks.
   if(trial%3===0)for(let j=0;j<n;j+=3)C.push([j,j+1,j+2]);
   const W=[];for(let b=0;b<2**C.length;b++){
     const J=C.map((_,j)=>j).filter(j=>b>>j&1);T.subsets++;
     if(J.length!==n/3)continue;const R=J.flatMap(j=>C[j]);if(new Set(R).size===n)W.push(J);
   }
   const cuts=Array.from({length:4},()=>{const bank=C.map((_,j)=>j).filter(()=>rnd(2));return {bank,min:W.length&&trial%2===0?Math.min(...W.map(w=>w.filter(j=>!bank.includes(j)).length)):rnd(n/3+1)};});
   const bank=C.map((_,j)=>j).filter(()=>rnd(5)>0),pool=W.filter(w=>w.every(j=>bank.includes(j))),pins=pool.length?pool[0].filter(()=>rnd(3)===0):[];
   const expected=opts=>W.some(w=>(!opts.bank||w.every(j=>opts.bank.includes(j)))&&(!opts.pins||opts.pins.every(j=>w.includes(j)))&&cuts.every(c=>w.filter(j=>!c.bank.includes(j)).length>=c.min))?"WITNESS":"REFUSED_GIVEN_CUTS";
   for(const opts of [{nodes:100000,trials:32},{nodes:100000,trials:0},{nodes:100000,trials:32,integral:false},{nodes:100000,trials:32,bank,pins}]){
     check(C,n,cuts,opts,expected(opts));
   }
   const cap=E.solve(C,n,cuts,{nodes:0});E.replay(C,n,cuts,{nodes:0},cap);ck(cap.status==="UNKNOWN","cap");T.zeroCaps++;
   const s=E.prepare(C,n,cuts,bank),z=E.state(s,pins),a=cuts.map(()=>rnd(4)),counts={priceTerms:0,rowScans:0},q=E.prices(s,z,a,counts);
   const B=q.lhs-q.rhs;for(const w of pool.filter(w=>pins.every(j=>w.includes(j)))){
     const K=w.filter(j=>!pins.includes(j)),gain=K.reduce((v,j)=>v+q.p[j],0),gaps=K.reduce((v,j)=>v+C[j].reduce((v,r)=>v+q.u[r],0)-3*q.p[j],0);
     ck(B===gaps+3*gain-q.rhs,"integer conservation");T.identityChecks++;
     if(cuts.every(c=>w.filter(j=>!c.bank.includes(j)).length>=c.min))ck(B>=gaps&&E.charge(s,z,q).removed.every(j=>!K.includes(j)),"affordable cover");
   }
   T.sources++;
 }
 return T;
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_joint_row_price_20261215.js"))));
