'use strict';
// Original phase port + existing section 132 exact bucket engine.
function campaign(S,E,L){
 const ck=(v,m)=>{if(!v)throw Error(m)},mk=rows=>{let ids=[...new Set(rows.flat())].sort((a,b)=>a-b);return {status:"ADMITTED",rows,ids,cols:ids.map(v=>rows.reduce((m,r,i)=>r.includes(v)?m|1n<<BigInt(i):m,0n))}};
 const valid=(P,x)=>{let m=0n;for(let i=0;i<P.cols.length;i++)if(x>>BigInt(i)&1n){if(m&P.cols[i])return false;m|=P.cols[i]}return m===(1n<<BigInt(P.rows.length))-1n};
 const project=P=>{let ix=new Map(P.ids.map((v,i)=>[v,i])),post=P.rows.map(r=>r.map(v=>ix.get(v))),sup=P.ids.map((_,i)=>post.flatMap((r,j)=>r.includes(i)?[j]:[]));return S.phaseQuotient(P,P.ids.map(()=>1),P.rows.map(()=>1),post.map(r=>r.length),post,sup,()=>{})};
 let seed=369177;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let small={cases:0,positive:0,negative:0,assignments:0,comparisons:0,portCases:0,portWitness:0,portEmpty:0,refusals:0,caps:0};
 for(let t=0;t<500;t++){let R=1+rnd(9),V=1+rnd(10),T=Array.from({length:V},()=>1+rnd((1<<R)-1)),P=mk(Array.from({length:R},(_,r)=>T.flatMap((m,i)=>m>>r&1?[i+1]:[])));let want=false;
  for(let x=0n;x<1n<<BigInt(P.ids.length);x++){if(valid(P,x))want=true;small.assignments++}
  const raw=S.separatorPort(P,10000000,10,E.separatorFabric);ck(raw.status===(want?"WITNESS":"EMPTY"),"raw truth");if(want)ck(valid(P,BigInt(raw.witness)),"raw lift");
  let Q=project(P);if(!Q.dead&&!Q.skip){small.portCases++;let q=S.separatorPort(Q.P,10000000,10,E.separatorFabric);ck(q.status===raw.status,"project truth");if(q.status==="WITNESS"){let x=0n;for(let i=0;i<Q.lift.length;i++)if(BigInt(q.witness)>>BigInt(i)&1n)for(let v of Q.lift[i])x|=1n<<BigInt(v);ck(valid(P,x),"project lift");small.portWitness++}else small.portEmpty++}
  for(let cap of [1000000,1]){const o={port:{maxRows:1000,period:1,cap,separatorWidth:10}},z=S.sparseReopen(P,10000000,1590369,true,10,24,null,o);ck((z.status==="WITNESS")===want&&z.portSearchMax<=cap,"integration truth/cap");small.comparisons++;small.refusals+=z.portSepRefused;if(want){ck(valid(P,BigInt(z.witness)),"integration replay");let b=S.sparseReopen(P,z.work-1,1590369,true,10,24,null,o),c=S.sparseReopen(P,z.work,1590369,true,10,24,null,o);ck(b.status==="UNKNOWN"&&c.witness===z.witness,"global cap");small.caps++}}
  small.cases++;small[want?"positive":"negative"]++;
 }
 let family=[];
 for(let g of [2,4,6,8,10,12,16,24,48,96])for(let positive of [false,true]){
  // 4-row 3-uniform core impossible (4 not divisible by 3).
  // In inhabited control add one private singleton per core row.
  let rows=Array.from({length:4},(_,r)=>Array.from({length:4},(_,i)=>i+1).filter(v=>v!==r+1)),next=5;
  if(positive)for(let r of rows)r.push(next++);
  const z=next++,zb=next++;rows.push([z,zb]);rows.push([z,1,next++]);
  for(let i=0;i<g;i++){const x=next++,y=next++,a=next++,b=next++;
   rows.push([x,y],[x,a],[y,b],[x,z,next++]);
  }
  let P=mk(rows),Q=project(P);ck(!Q.dead&&!Q.skip,"family compile");
  const raw=S.separatorPort(P,8000000,6,E.separatorFabric),projected=S.separatorPort(Q.P,8000000,6,E.separatorFabric),factors=S.splitPort(Q.P,()=>{});
  ck(factors.length===1,"family remains coupled");ck(projected.status===(positive?"WITNESS":"EMPTY"),"family projection");ck(raw.status===projected.status,"raw");
  let opt={port:{maxRows:10000,period:100000000,cap:8000000,separatorWidth:6}},q=S.sparseReopen(P,80000000,1590369,false,10,24,null,opt);
  ck((q.status==="WITNESS")===positive,"family receiver");if(positive)ck(valid(P,BigInt(q.witness)),"family witness");
  let b=g<=12?S.sparseReopen(P,80000000,1590369,false,10):null;
  family.push({g,positive,rows:rows.length,cols:P.ids.length,projectedRows:Q.P.rows.length,projectedCols:Q.P.ids.length,factors:factors.length,common:Q.commonRows,raw:raw.work,rawWidth:raw.stats.separatorWidth,rawFree:raw.q,portWidth:projected.stats.separatorWidth,portFree:projected.q,port:q.work,base:b?.work,baseNodes:b?.nodes,baseReason:b?.reason,rowsEval:q.portSepRows,pivots:q.portSepPivots,status:q.status});
 }
 let dense=[];
 for(let a of S.fixtureSources()){
  let {H,fixed}=S.normalize(a.n,a.F),P=L.pullExactOne(a.n,H,1e7),base=S.sparseReopen(P,8e7,1590369,false,10);
  let results=[];for(let port of [{maxRows:1000,period:100000000,cap:1000000,separatorWidth:6},{maxRows:90,period:64,cap:100000,separatorWidth:6}]){
   let z=S.sparseReopen(P,8e7,1590369,false,10,24,null,{port});ck(z.status==="WITNESS"&&valid(P,BigInt(z.witness))&&z.portSearchMax<=port.cap,"dense");let bits=0n;for(const [v,b] of fixed)if(b)bits|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n)bits|=1n<<BigInt(P.ids[i]-1);ck(a.F.every(c=>c.some(l=>!!(bits>>BigInt(Math.abs(l)-1)&1n)===(l>0))),"CNF replay");results.push({port,work:z.work,nodes:z.nodes,calls:z.portSepCalls,refused:z.portSepRefused,dead:z.portDead,witness:z.portWitness,width:z.portSepWidth,free:z.portSepFree,evals:z.portSepRows})
  }dense.push({k:a.k,t:a.t,base:base.work,results})
 }
 return {small,family,dense}
}
function normalizedCampaign(S,E,L){
 const ck=(v,m)=>{if(!v)throw Error(m)},mk=rows=>{let ids=[...new Set(rows.flat())].sort((a,b)=>a-b);return {status:"ADMITTED",rows,ids,cols:ids.map(v=>rows.reduce((m,r,i)=>r.includes(v)?m|1n<<BigInt(i):m,0n))}};
 const valid=(P,x)=>{let m=0n;for(let i=0;i<P.cols.length;i++)if(x>>BigInt(i)&1n){if(m&P.cols[i])return false;m|=P.cols[i]}return m===(1n<<BigInt(P.rows.length))-1n};
 const project=P=>{let ix=new Map(P.ids.map((v,i)=>[v,i])),post=P.rows.map(r=>r.map(v=>ix.get(v))),sup=P.ids.map((_,i)=>post.flatMap((r,j)=>r.includes(i)?[j]:[]));return S.phaseQuotient(P,P.ids.map(()=>1),P.rows.map(()=>1),post.map(r=>r.length),post,sup,()=>{})};
 let seed=369178;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let small={cases:0,assignments:0,positive:0,negative:0,comparisons:0,pins:0,lifts:0,projected:0,refusals:0,capPairs:0,carryChecks:0};
 for(let n=2;n<=8;n++)for(let x=0;x<2**n;x++){let ways=0;for(let y=0;y<2**(n-1);y++){let b=0,ok=true;for(let j=0;j<n;j++){let c=j===n-1?1:y>>j&1;if(b+(x>>j&1)!==c)ok=false;b=c}if(ok)ways++;small.carryChecks++}ck(ways===Number(x!==0&&!(x&(x-1))),"unique carry")}
 for(let t=0;t<600;t++){let R=1+rnd(10),V=1+rnd(11),T=Array.from({length:V},()=>1+rnd((1<<R)-1)),P=mk(Array.from({length:R},(_,r)=>T.flatMap((m,i)=>m>>r&1?[i+1]:[])));let want=false;
  for(let x=0n;x<1n<<BigInt(P.ids.length);x++){if(valid(P,x))want=true;small.assignments++}
  for(let lift of [false,true]){let q=S.separatorPort(P,1e7,10,E.separatorFabric,true,lift);ck(q.status===(want?"WITNESS":"EMPTY"),"normalized truth "+JSON.stringify({R,V,T,q}));if(want)ck(valid(P,BigInt(q.witness)),"raw normalized");small.comparisons++;small.pins+=q.stats.normalizedPins;small.lifts+=q.stats.liftedRows;
   let Q=project(P);if(!Q.dead&&!Q.skip){let z=S.separatorPort(Q.P,1e7,10,E.separatorFabric,true,lift);ck(z.status===q.status,"normalized project");if(want){let x=0n;for(let i=0;i<Q.lift.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n)for(let v of Q.lift[i])x|=1n<<BigInt(v);ck(valid(P,x),"project reopen")}small.projected++}
   for(let cap of [1,1000000]){let o={port:{maxRows:1000,period:1,cap,separatorWidth:10,normalize:true,liftRows:lift}},z=S.sparseReopen(P,1e7,1590369,true,10,24,null,o);ck((z.status==="WITNESS")===want&&z.portSearchMax<=cap,"integrated normalized");if(want){ck(valid(P,BigInt(z.witness)),"witness");let a=S.sparseReopen(P,z.work-1,1590369,true,10,24,null,o),b=S.sparseReopen(P,z.work,1590369,true,10,24,null,o);ck(a.status==="UNKNOWN"&&b.witness===z.witness,"cap");small.capPairs++}small.comparisons++;small.refusals+=z.portSepRefused}
  }small.cases++;small[want?"positive":"negative"]++;
 }
 const wide=[];
 for(let n of [8,16,32,64,128,256])for(let positive of [true,false]){
  let rows=[],xs=[],ys=[],v=1;for(let i=0;i<n;i++){let x=v++,y=v++,a=v++,b=v++;rows.push([x,y],[x,a],[y,b]);xs.push(x);ys.push(y)}rows.push(xs);if(!positive)rows.push(ys);
  let P=mk(rows),Q=project(P);ck(!Q.dead&&!Q.skip&&S.splitPort(Q.P,()=>{}).length===1,"wide genuine seam");
  const raw=S.separatorPort(Q.P,1e7,6,E.separatorFabric,true,false),lift=S.separatorPort(Q.P,1e7,6,E.separatorFabric,true,true);
  ck(raw.status==="UNKNOWN"&&lift.status===(positive?"WITNESS":"EMPTY"),"wide lift "+JSON.stringify({n,positive,raw,lift}));
  let z=S.sparseReopen(P,8e7,1590369,false,10,24,null,{port:{maxRows:10000,period:100000000,cap:1e7,separatorWidth:6,normalize:true,liftRows:true}});ck((z.status==="WITNESS")===positive,"wide receiver");if(positive)ck(valid(P,BigInt(z.witness)),"wide original");
  wide.push({n,positive,rows:P.rows.length,columns:P.ids.length,projectedRows:Q.P.rows.length,raw:raw.status,rawWork:raw.work,rawWidth:raw.stats.preflightWidth,width:lift.stats.separatorWidth,aux:lift.stats.liftedAux,work:z.work,rowsEval:z.portSepRows,pivots:z.portSepPivots})
 }
 const dense=[];
 for(const a of S.fixtureSources()){let {H,fixed}=S.normalize(a.n,a.F),P=L.pullExactOne(a.n,H,1e7);
  for(let g=0;g<3;g++){let Q=P;if(g){let perm=P.rows.map((_,i)=>i);for(let i=perm.length-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}let rows=perm.map(i=>P.rows[i]);Q={...P,rows,cols:P.ids.map(v=>rows.reduce((m,r,i)=>r.includes(v)?m|1n<<BigInt(i):m,0n))}}
   let base=S.sparseReopen(Q,8e7,1590369,false,10),arms=[];for(let port of [{maxRows:90,period:64,cap:100000,separatorWidth:6,normalize:true},{maxRows:1000,period:100000000,cap:1000000,separatorWidth:6,normalize:true,liftRows:true}]){
    let z=S.sparseReopen(Q,8e7,1590369,false,10,24,null,{port});ck(z.status==="WITNESS"&&valid(P,BigInt(z.witness))&&z.portSearchMax<=port.cap,"dense truth");
    let bits=0n;for(const [v,b] of fixed)if(b)bits|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(z.witness)>>BigInt(i)&1n)bits|=1n<<BigInt(P.ids[i]-1);ck(a.F.every(c=>c.some(l=>!!(bits>>BigInt(Math.abs(l)-1)&1n)===(l>0))),"dense CNF");
    arms.push({work:z.work,nodes:z.nodes,dead:z.portDead,witness:z.portWitness,refused:z.portSepRefused,pins:z.portSepPins,preflight:z.portSepPreflight,aux:z.portSepLiftedAux,evals:z.portSepRows})
   }dense.push({k:a.k,t:a.t,g,base:base.work,arms})
  }
 }
 return {small,wide,dense}
}
if(require.main===module){const S=require('./check_pnp_owner_partition_repair_20261210.js'),E=require('./check_pnp_rooted_hypergraph_trade_20261208.js'),L=require('./check_pnp_ndim_boundary_fabric_20261210.js');console.log(JSON.stringify({...campaign(S,E,L),normalized:normalizedCampaign(S,E,L)},null,2))}
module.exports={campaign,normalizedCampaign};
