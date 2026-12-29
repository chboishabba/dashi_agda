"use strict";
function controls(E,F,strict,S){
 const ck=(v,m)=>{if(!v)throw Error(m)},facade={replay:(c,n,x,o)=>F.replay(c,n,x,o,E)};
 function random(seed,count,withSeam){
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const T={sources:0,subsets:0,comparisons:0,quotientHits:0,quotientDominance:0,componentSplits:0,componentResidueRefusals:0,componentMemoHits:0,componentNodes:0,separatorCuts:0,separatorProfiles:0,separatorWitnesses:0,separatorRefusals:0,separatorAcquired:0,separatorDeferred:0,separatorUnsupported:0};
  for(let t=0;t<count;t++){
   const n=[6,9,12][rnd(3)],C=Array.from({length:1+rnd(12)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),X=[];for(let r=0;r<n-3;r+=3){X.push(C.length);C.push([r,r+1,r+2]);}if(t%3===0)C.push([n-3,n-2,n-1]);
   const W=[];for(let b=0;b<2**C.length;b++){T.subsets++;const a=C.map((_,j)=>j).filter(j=>b>>j&1);if(a.length===n/3&&new Set(a.flatMap(j=>C[j])).size===n)W.push(a);}
   const f=F.solve(C,n,X,[],{depth:n/3,nodes:8,meetEvery:1,meetMin:1,meetCap:6,meetTotal:24});F.replay(C,n,X,f,E);
   for(const opts of [{quotient:true,factor:true,separator:withSeam,separatorWidth:2},{quotient:true,factor:true,separator:withSeam,escape:true,escapeOnly:true,escapeSplit:true},{quotient:true,factor:true,separator:withSeam,escape:true,escapeOnly:true,escapeSplit:true,pins:[rnd(C.length)]}]){
    const z=E.solve(C,n,X,f.proofs,facade,{...opts,nodes:100000});E.replay(C,n,X,f.proofs,facade,z);ck(z.status===(W.some(w=>(opts.pins||[]).every(j=>w.includes(j)))?"WITNESS":"REFUSED"),"oracle");
    for(const k of Object.keys(T))if(k in z.T)T[k]+=z.T[k];T.comparisons++;
   }T.sources++;
  }return T;
 }
 const quotient=random(369691,550,false),seam=random(369991,400,true),strictSeams=strict(E,F);
 const C=[[0,1,2],[0,1,2],[0,3,4],[0,3,4],[0,4,5],[0,4,5],[0,2,5],[0,2,5]],X=[0],z=E.solve(C,6,X,[],F,{nodes:1000,quotient:true});
 const qr=E.replay(C,6,X,[],F,z);ck(z.status==="REFUSED"&&z.T.quotientHits>0,"strict quotient");
 const bad=JSON.parse(JSON.stringify(z));function corrupt(p){if(p.kind==="quotient"){p.ref=99999;return true;}return (p.children||[]).some(b=>corrupt(b.proof));}
 ck(corrupt(bad.proof),"reference");let rejected=false;try{E.replay(C,6,X,[],F,bad)}catch(e){rejected=true;}ck(rejected,"future reference");
 const q={status:z.status,T:z.T,replay:qr,tamperRejected:rejected};
 function clique(a){const c=[];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)c.push([a[i],a[j],a[k]]);return c;}
 const strictComponents=[];
 for(const [n,c,x,want] of [[9,clique([0,1,2,3]).concat(clique([4,5,6,7,8])),[[0,1,2],[4,5,6]],"REFUSED"],[12,clique([0,1,2,3,4,5]).concat(clique([6,7,8,9,10,11])),[[0,1,2],[3,4,5],[6,7,8]],"WITNESS"]]){
  const xids=x.map(a=>c.findIndex(b=>b.join()===a.join())),z=E.solve(c,n,xids,[],F,{nodes:1000,quotient:true,factor:true}),v=E.replay(c,n,xids,[],F,z);ck(z.status===want&&z.proof.kind==="component","strict component");
  const bad=JSON.parse(JSON.stringify(z));if(want==="REFUSED")bad.proof.proof.rows.pop();else bad.proof.proof.children.pop();let rejected=false;try{E.replay(c,n,xids,[],F,bad)}catch(e){rejected=true;}ck(rejected,"component tamper");
  strictComponents.push({n,status:z.status,T:z.T,replay:v,tamperRejected:rejected});
 }
 const Q=[];for(const o of [0,5]){Q.push([o,o+1,o+2]);for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)Q.push([o+i,o+j,10]);Q.push([o,o+1,11],[o,o+2,11]);}
 const qX=[[0,1,2],[3,4,10],[5,6,7]].map(a=>Q.findIndex(c=>c.join()===a.join()));
 const f=F.solve(Q,12,qX,[],{nodes:1000,endpointWeld:E,weldMin:0,weldEvery:1,weldTotal:1000,weldCap:1000,weldQuotient:true,weldFactor:true,weldSeparator:true,weldSeparatorWidth:2,weldSeparatorCandidates:12,weldSeparatorTries:100});
 const fv=F.replay(Q,12,qX,f,E);ck(f.status==="REFUSED_AT_DEPTH"&&f.T.weldSeparatorCuts===1,"seam feedback");
 const e=E.solve(Q,12,qX,f.proofs,facade,{nodes:1000,escape:true,escapeOnly:true}),ev=E.replay(Q,12,qX,f.proofs,facade,e);ck(e.status==="REFUSED","returned seam guard");
 const exponential=[];
 for(const k of [1,2,4,8,12,32,64]){
  const n=6*k,c=[];for(let i=0;i<k;i++){const o=6*i;c.push([o,o+1,o+2],[o+3,o+4,o+5],[o,o+1,o+3],[o+2,o+4,o+5]);}
  const s=S.build(c,n);S.audit(c,n,s);
  const paid=new Set(),unpaid=new Set(s.holes),owner=Array(s.n).fill(-1),released=new Set(),todo=new Set(s.B);
  for(const j of s.X)for(const r of s.C[j])owner[r]=j;
  while(todo.size){const j=[...todo].find(j=>s.C[j].some(r=>unpaid.has(r)));ck(j!==undefined,"hole-rooted switch");todo.delete(j);for(const r of s.C[j]){ck(!paid.has(r),"switch overlap");paid.add(r);if(owner[r]>=0&&!released.has(owner[r])){released.add(owner[r]);for(const a of s.C[owner[r]])if(!paid.has(a))unpaid.add(a);}unpaid.delete(r);}}
  ck(released.size===n&&unpaid.size===n&&[...unpaid].every(r=>r<n),"original residual");
  let enumerated=null;
  if(k<=12){const seen=new Set();for(let m=0;m<2**k;m++){
   const selected=[],rest=[];for(let i=0;i<k;i++){const j=4*i+((m>>i&1)?2:0);selected.push(j);rest.push(j+1);}
   const covered=new Set(selected.flatMap(j=>c[j]));ck(covered.size===3*k,"prefix");const U=Array.from({length:n},(_,r)=>r).filter(r=>!covered.has(r));seen.add(U.join(","));ck(S.cover(s.C,s.n,s.B.concat(selected,rest)),"endpoint lift");
  }ck(seen.size===2**k,"distinct quotient carriers");enumerated=seen.size;}
  exponential.push({k,sourceRows:n,augmentedRows:s.n,augmentedColumns:s.C.length,distinctReachableCarrierLowerBound:(1n<<BigInt(k)).toString(),enumerated});
 }
 return {quotient,seam,strictSeams,strictQuotient:q,strictComponents,feedback:{status:f.status,T:f.T,replay:fv,returnedStatus:e.status,returnedT:e.T,returnedReplay:ev},exponential};
}
module.exports={controls};
if(require.main===module)console.log(JSON.stringify(controls(require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),require("./check_pnp_bidi_persistent_exchange_20261215.js"),require("./check_pnp_bidi_separator_strict_20261215.js").strict,require("./check_pnp_bidi_one_deficit_switch_reduction_20261215.js"))));
