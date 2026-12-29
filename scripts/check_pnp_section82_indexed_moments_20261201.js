// Section82 exact indexed intersection and spectral moment comparisons.
function campaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=K.seq;
 let seed=82369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const parity=x=>{let z=0;while(x){x&=x-1n;z^=1}return z},holds=(G,x)=>G.every(([a,b])=>parity(a&x)===b);
 const eq=(a,b)=>a.map(String).join()===b.map(String).join();
 let checks=0,points=0,pathChecks=0,zeroModes=0,merges=0,peak=0;
 for(let t=0;t<200;t++){
  const d=1+rand(6),m=1+rand(12),deg=1+rand(6),F=seq(m).map(()=>seq(1+rand(3)).map(()=>[BigInt(rand(1<<d)),rand(2)])),P=seq(rand(3)).map(()=>[BigInt(rand(1<<d)),rand(2)]);
  let C=Array(deg+1).fill(0n),W=C.slice();
  for(let x=0;x<1<<d;x++){points++;if(!holds(P,BigInt(x)))continue;
   let c=F.filter(G=>holds(G,BigInt(x))).length,b=1n;for(let j=0;j<=deg;j++){C[j]+=b;W[j]+=BigInt(c)**BigInt(j);b=b*BigInt(c-j)/BigInt(j+1)}}
  let A=K.indexedMoments(F,P,d,deg,new K.Work(10000000),true),S=K.spectralMoments(F,P,d,deg,new K.Work(10000000));
  ck(eq(C,A.moments)&&eq(W,S.moments),"moment parity");checks+=2*(deg+1);merges+=A.merges;peak=Math.max(peak,A.peak,S.peak);
  // Independently follow all original subset paths, including contradictions.
  let count=Array(deg+1).fill(0n),zero=count.slice(),mass=count.slice();
  for(let mask=0;mask<1<<m;mask++){
   let j=0,id=A.trace.root;for(let i=0;i<m;i++){let inc=mask>>i&1;j+=inc;if(j>deg)break;
    let es=A.trace.layers[i].edges.filter(e=>e.from===id&&e.include===inc);ck(es.length===1,"unique edge");id=es[0].to}
   if(j>deg)continue;count[j]++;if(id==="EMPTY")zero[j]++;pathChecks++;
   let actual=0;for(let x=0;x<1<<d;x++)if(holds(P,BigInt(x))&&F.every((G,i)=>!(mask>>i&1)||holds(G,BigInt(x))))actual++;
   ck((actual===0)===(id==="EMPTY"),"zero provenance");mass[j]+=BigInt(actual)
  }
  ck(eq(count,A.paths)&&eq(zero,A.zero)&&eq(mass,C),"trace aggregate");
  zeroModes+=S.ledger.reduce((a,z)=>a+z.cancelled,0);
 }
 let repeated=[];
 for(let m of [16,128,1024,8192]){
  const F=seq(m).map(i=>[[1n,i%2]]),B=new K.Work(100000000);
  let A=K.indexedMoments(F,[],1,9,B),v=1n;
  for(let j=0;j<=9;j++){ck(A.moments[j]===2n*v);v=v*BigInt(m/2-j)/BigInt(j+1)}
  repeated.push({m,peak:A.peak,edges:A.edges,merges:A.merges,work:B.cap-B.left,zero9:String(A.zero[9])})
 }
 const F=[[1,-3,4],[1,-3,-5],[1,3,-4],[-1,-3,4],[-2,4,5],[-1,3,-4],[2,3,-4],[-2,-3,5],[1,2,-5],[1,4,5],[1,-2,-5],[1,4,-5],[2,-3,-4],[2,4,-5],[-1,3,-5],[-2,3,-4]];
 const modes=['raw','indexed','spectral','indexed-trace','spectral-trace'].map(mode=>{let q=K.enclosureSolve(5,F,20000000,2,mode);ck(q.status==='WITNESS'&&K.valid(F,BigInt(q.witness)));if(mode==='indexed-trace')ck(q.stats.momentQueries.every(z=>z.trace&&z.trace.layers.length===z.sourceIds.length),'explicit indexed edges');if(mode==='spectral-trace')ck(q.stats.momentQueries.every(z=>z.spectral.every(l=>l.coefficients)),'explicit spectral layers');if(mode!=='raw')ck(q.stats.momentQueries.every(z=>z.sourceIds.length===16),'original source IDs');return {mode,work:q.work,root:q.stats.rootBounds,queries:q.stats.momentQueries.length,trace:q.stats.momentQueries.map(({trace,spectral,...r})=>({...r,layerCount:trace?.layers.length??spectral?.length??0}))}});
 ck(modes.every(q=>JSON.stringify(q.root)===JSON.stringify(modes[0].root)),"same enclosure");
 return {status:"PASS",checks,points,pathChecks,zeroModes,merges,peak,repeated,modes};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));}
