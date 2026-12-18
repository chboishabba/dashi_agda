// Section88 independent source enumeration, actual tape replay and
// graph-native reuse. No native kernels or arbitrary source coverage claim.
function campaign(K,G,W,tape){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},B=(cap=50000000)=>new K.Work(cap),seq=K.seq;
 let seed=88369,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const parity=x=>{let z=0;while(x){x&=x-1n;z^=1}return z},choose=(n,d)=>{let z=1n;for(let j=0;j<d;j++)z=z*BigInt(n-j)/BigInt(j+1);return z};
 let flatCases=0,flatPoints=0,flatMoments=0,cnfCases=0,cnfPoints=0,cnfDecided=0,cnfWitnesses=0,comparisons=0,tapeCases=0,tapeInputs=0,folds=0,replays=0,trimmed=0,merged=0,wireChecks=0,verifiedGraphs=0,verifiedEdges=0,tamper=0,reopenedSteps=0;
 for(let i=0;i<160;i++){
  let n=rand(8),m=rand(12),d=Math.min(m,5),F=seq(m).map(()=>seq(rand(4)).map(()=>[BigInt(rand(1<<n)),rand(2)])),P=seq(rand(3)).map(()=>[BigInt(rand(1<<n)),rand(2)]),I=seq(n);
  for(let k=n-1;k>0;k--){let j=rand(k+1);[I[k],I[j]]=[I[j],I[k]]}
  let z=G.normalMoments(F,P,I,d,B()),M=seq(d+1).map(()=>0n),count=0n;
  for(let x=0;x<1<<n;x++){flatPoints++;let a=BigInt(x);if(!P.every(([u,b])=>parity(u&a)===b))continue;
   let c=F.filter(R=>R.every(([u,b])=>parity(u&a)===b)).length;if(!c)count++;for(let j=0;j<=d;j++)M[j]+=choose(c,j)}
  ck(z.zeroCount===count&&z.moments.every((v,j)=>v===M[j]),"flat moments");
  let a=K.indexedMoments(F,P,n,d,B());ck(a.moments.every((v,j)=>v===M[j]),"indexed reference");
  flatCases++;flatMoments+=d+1;
  if(z.graph){ck(G.verifyNormal(F,P,I,z,d,B()),'source graph verifier');verifiedGraphs++;verifiedEdges+=z.edges;let edge=z.graph.nodes.flatMap(q=>q.edges).find(e=>e.to!==null);if(edge&&tamper<20){edge.shift++;ck(!G.verifyNormal(F,P,I,z,d,B()),'tampered shift');edge.shift--;tamper++}}
  if(z.graph)for(let q of z.graph.nodes){let bytes=Uint8Array.from(q.key.match(/../g).map(x=>parseInt(x,16)));ck(Array.from(W.pack(W.unpack(bytes))).join()===Array.from(bytes).join(),"wire key");wireChecks++}
 }
 for(let i=0;i<120;i++){
  let n=1+rand(7),m=rand(14),F=seq(m).map(()=>seq(rand(4)).map(()=> (1+rand(n))*(rand(2)?1:-1))),truth=seq(1<<n).filter(x=>K.valid(F,BigInt(x)));
  cnfPoints+=1<<n;cnfCases++;let q=K.enclosureSolve(n,F,10000000,2,"frontier",true),w=K.enclosureSolve(n,F,10000000,2,"frontier");
  if(q.countBounds){ck(q.countBounds[0]===String(truth.length)&&q.countBounds[1]===String(truth.length),"original count");cnfDecided++}
  if(w.status==="WITNESS"){ck(truth.includes(Number(w.witness)));cnfWitnesses++}
  ck(w.status!=="WITNESS"||truth.length>0);
  let c=K.residualChart(n,F,10000000);ck(["CHART","EMPTY_AFFINE","EMPTY_FLAT","UNKNOWN"].includes(c.status));comparisons++;
 }
 let chain=[],dense=[];
 for(let n of [16,32,64,128,256]){
  // Connected non-affine original chain. No hidden assignment or oracle.
  let F=seq(n-2).map(i=>[i+1,-i-2,i+3]);
  let q=K.enclosureSolve(n,F,30000000,2,"frontier",true),w=K.enclosureSolve(n,F,30000000,2,"frontier");
  ck(q.countBounds&&q.countBounds[0]===q.countBounds[1]&&w.status==="WITNESS"&&K.valid(F,BigInt(w.witness)));
  // independent last-two-bit automaton for original source count
  let a=[1n,1n,1n,1n];for(let i=2;i<n;i++){let b=[0n,0n,0n,0n];for(let j=0;j<4;j++)for(let x=0;x<2;x++)if((j>>1)||!(j&1)||x)b[2*(j&1)+x]+=a[j];a=b}
  ck(BigInt(q.countBounds[0])===a.reduce((a,b)=>a+b,0n),"chain independent");
  let old=K.enclosureSolve(n,F,30000000,2,"dual-indexed",true);
  chain.push({n,clauses:F.length,count:q.countBounds[0],work:q.work,witnessWork:w.work,nodes:q.stats.frontierGraphs.reduce((a,b)=>a+b.foldUpdates,0),keyBytes:q.stats.frontierGraphs.reduce((a,b)=>a+b.storedKeyBytes,0),oldStatus:old.status,oldWork:old.work,oldBounds:old.countBounds??null})
 }
 for(let n of [12,20,32,48,72,96]){
  let F=seq(Math.round(4.26*n)).map(()=>{let I=[];while(I.length<3){let j=1+rand(n);if(!I.includes(j))I.push(j)}return I.map(i=>rand(2)?i:-i)});
  let q=K.enclosureSolve(n,F,2000000,2,"frontier",true);
  dense.push({n,status:q.status,work:q.work,bounds:q.countBounds??null});
 }
 const table=(q,read,step)=>seq(q).map(i=>({read:read(i),rows:seq(3).map(v=>seq(3).map(x=>step(i,v,x)))}));
 function independent(G0,marks){
  let {N,r,anchor,allowed,T,table:Q}=G0,totals={reject:seq(r+1).map(()=>[0n,0n]),accept:seq(r+1).map(()=>[0n,0n]),live:seq(r+1).map(()=>[0n,0n])},M=G.machine(Q);
  for(let i=0;i<1<<N;i++){let bits=seq(N).map(j=>i>>j&1),cost=0,sign=0,ok=true;for(let j=0;j<N;j++)if(bits[j]!==anchor[j]){if(!allowed[j])ok=false;cost++;sign^=marks[j]}
   if(!ok||cost>r)continue;let z=tape.run(M,j=>bits[j],N,T),q=z.rows.at(-1)[3],name=q===-2?"reject":q===-1?"accept":"live";totals[name][cost][sign]++;tapeInputs++
  }return totals
 }
 const eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v);
 for(let i=0;i<120;i++){
  let N=1+rand(7),T=rand(2*N+5),r=rand(N+1),q=1+rand(5),Q=table(q,()=>!!rand(2),()=>[rand(q+2)-2,rand(3),rand(3)-1]),anchor=seq(N).map(()=>rand(2)),allowed=seq(N).map(()=>rand(2)),M=G.tapeGraph(Q,N,T,anchor,allowed,r,B());
  ck(M.status==="EXACT");tapeCases++;trimmed+=M.stats.dropped;merged+=M.stats.merges;
  for(let k=0;k<3;k++){let marks=allowed.map(a=>a*rand(2)),z=G.tapeFold(M,marks,B());ck(eq(z.totals,independent(M,marks)),"signed tape counts");folds++;
   if(z.candidate){let p=z.candidate.patch,u=tape.run(G.machine(Q),j=>anchor[j]^Number((p>>BigInt(j))&1n),N,T);ck(u.rows.at(-1)[3]===-2);let R=G.reopenTape(M,p,B());ck(R.terminal===-2&&R.steps===u.rows.length-1);reopenedSteps+=R.steps;replays++}
  }
  if(i<30){let U=G.tapeGraph(Q,N,T,anchor,allowed,r,B(),false),marks=allowed.slice();ck(eq(G.tapeFold(U,marks,B()).totals,G.tapeFold(M,marks,B()).totals),"safe horizon cone");}
 }
 // Long scan with bounded state, all inputs or radius-one sector. Actual
 // terminal parity has many input histories but only two live control states.
 let scan=table(2,()=>true,(q,v,x)=>x===2?[q?-2:-1,2,0]:[q^x,2,1]),large=[];
 for(let N of [64,256,1024]){
  let anchor=seq(N).map(()=>0),allowed=seq(N).map(()=>1),meter=B(100000000),M=G.tapeGraph(scan,N,N+1,anchor,allowed,1,meter),build=meter.cap-meter.left;ck(M.status==="EXACT");
  let z=G.tapeFold(M,allowed,meter),u=G.tapeFold(M,seq(N).map(()=>0),meter);
  ck(z.totals.reject[1][1]===BigInt(N)&&z.totals.accept[0][0]===1n&&u.totals.reject[1][0]===BigInt(N)&&z.candidate.cost===1);
  let p=z.candidate.patch,v=tape.run(G.machine(scan),j=>Number(p>>BigInt(j)&1n),N,N+1);ck(v.rows.at(-1)[3]===-2);let R=G.reopenTape(M,p,B());ck(R.terminal===-2&&R.steps===v.rows.length-1);reopenedSteps+=R.steps;
  large.push({N,states:M.stats.nodes,edges:M.stats.edges,merges:M.stats.merges,storedKeyBytes:M.stats.storedKeyBytes,build,foldWork:meter.cap-meter.left-build,patch:z.candidate.cost,paths:String(BigInt(N)+1n),steps:v.rows.length-1})
 }
 // No terminal BDD: store first half, read second in reverse comparison.
 // Radius-one sector has exact rejecting count N, original memory retained.
 let reverse=[];
 for(let N of [8,16,32,64]){
  let half=N/2,Q=table(N,()=>true,(q,v,x)=>q<half?[q+1,x,q===half-1?0:1]:x!==v?[-2,v,0]:[q===N-1?-1:q+1,v,-1]);
  let a=seq(N).map(()=>0),A=seq(N).map(()=>1),meter=B(100000000),M=G.tapeGraph(Q,N,N,a,A,1,meter),build=meter.cap-meter.left;ck(M.status==="EXACT");
  let z=G.tapeFold(M,A,meter);ck(z.totals.reject[1][1]===BigInt(N)&&z.totals.accept[0][0]===1n&&z.candidate.cost===1);
  let v=tape.run(G.machine(Q),j=>Number(z.candidate.patch>>BigInt(j)&1n),N,N);ck(v.rows.at(-1)[3]===-2);let R=G.reopenTape(M,z.candidate.patch,B());ck(R.terminal===-2&&R.steps===v.rows.length-1);reopenedSteps+=R.steps;
  reverse.push({N,nodes:M.stats.nodes,peak:M.stats.peak,merges:M.stats.merges,dropped:M.stats.dropped,bytes:M.stats.storedKeyBytes,build,foldWork:meter.cap-meter.left-build,patch:z.candidate.cost})
 }
 let clique=[],full=[];
 for(let n of [8,12,16,20,24]){
  let F=[];for(let i=1;i<=n;i++)for(let j=i+1;j<=n;j++)for(let k=j+1;k<=n;k++)F.push([i,j,k]);
  let q=K.enclosureSolve(n,F,30000000,1,"frontier",true);
  if(q.status!=="UNKNOWN")ck(q.countBounds[0]===String(1+n+n*(n-1)/2)&&q.countBounds[0]===q.countBounds[1]);
  clique.push({n,clauses:F.length,treewidth:n-1,status:q.status,work:q.work,bounds:q.countBounds??null,nodes:q.stats.frontierGraphs?.[0]?.foldUpdates??null,keyBytes:q.stats.frontierGraphs?.[0]?.storedKeyBytes??null});
 }
 for(let N of [16,32,64]){
  let meter=B(100000000),a=seq(N).map(()=>0),A=seq(N).map(()=>1),M=G.tapeGraph(scan,N,N+1,a,A,N,meter);ck(M.status==="EXACT");let build=meter.cap-meter.left,z=G.tapeFold(M,A,meter);
  let total=0n,rej=0n,sgn=0n;
  for(let j=0;j<=N;j++){let c=choose(N,j),D=j%2?z.totals.reject:z.totals.accept;ck(D[j][j%2]===c&&D[j][1-j%2]===0n);total+=c;rej+=z.totals.reject[j][1];sgn+=z.totals.reject[j][0]-z.totals.reject[j][1]}
  ck(total===1n<<BigInt(N)&&rej===1n<<BigInt(N-1)&&sgn===-rej);
  full.push({N,nodes:M.stats.nodes,edges:M.stats.edges,merges:M.stats.merges,paths:String(total),reject:String(rej),signedMarginal:String(sgn),keyBytes:M.stats.storedKeyBytes,build,foldWork:meter.cap-meter.left-build})
 }
 let refusal=G.tapeGraph(scan,8,9,seq(8).map(()=>0),seq(8).map(()=>1),1,B(40));ck(refusal.status==="UNKNOWN");
 return {status:"PASS",flatCases,flatPoints,flatMoments,wireChecks,verifiedGraphs,verifiedEdges,tamper,reopenedSteps,cnfCases,cnfPoints,cnfDecided,cnfWitnesses,comparisons,chain,dense,tapeCases,tapeInputs,folds,replays,trimmed,merged,large,reverse,clique,full,refusal:{status:refusal.status,nodes:refusal.stats.nodes}};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module){let K=require("./check_pnp_mixed_source_certificate_20261129.js"),W=require("./modular_hyperfabric_wire.js");console.log(JSON.stringify(campaign(K,require("./check_pnp_section88_graph_consumers_20261201.js")(W,K.Work,K.Refusal),W,require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true)),null,2))}}
