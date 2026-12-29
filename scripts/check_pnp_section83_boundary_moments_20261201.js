// Section83 intrinsic normal boundary moment weld, independent direct enumeration.
function campaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=K.seq,eq=(a,b)=>a.map(String).join()===b.map(String).join();
 let seed=83369,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const parity=x=>{let z=0;while(x){x&=x-1n;z^=1}return z},holds=(G,x)=>G.every(([a,b])=>parity(a&x)===b);
 let points=0,checks=0,nonzero=0,empty=0;
 for(let i=0;i<240;i++){
  let d=1+rand(7),m=2+rand(10),cut=1+rand(m-1),deg=rand(7),F=seq(m).map(()=>seq(rand(4)).map(()=>[BigInt(rand(1<<d)),rand(2)])),P=seq(rand(3)).map(()=>[BigInt(rand(1<<d)),rand(2)]);
  let M=Array(deg+1).fill(0n);for(let x=0;x<1<<d;x++){points++;if(!holds(P,BigInt(x)))continue;let c=F.filter(G=>holds(G,BigInt(x))).length,v=1n;for(let j=0;j<=deg;j++){M[j]+=v;v=v*BigInt(c-j)/BigInt(j+1)}}
  let z=K.boundaryMoments(F.slice(0,cut),F.slice(cut),P,d,deg,new K.Work(30000000)),r=K.indexedMoments(F,P,d,deg,new K.Work(30000000));
  ck(eq(z.moments,M)&&eq(r.moments,M),"boundary/direct");checks+=2*(deg+1);nonzero+=Number(z.boundary.length>0);empty+=Number(!!z.emptyPins);
 }
 // Dense original coordinate supports with only a one-dimensional intrinsic
 // overlap. Invertible cumulative XOR frame v_i=(1<<(i+1))-1.
 let cases=[];
 for(let w of [2,4,6,8]){
  const d=2*w+1,v=i=>(1n<<BigInt(i+1))-1n;
  const make=I=>I.flatMap(i=>[[[v(0),0],[v(i),0]],[[v(0),1],[v(i),1]]]);
  let L=make(seq(w).map(i=>i+1)),R=make(seq(w).map(i=>i+w+1)),B=new K.Work(40000000);
  let Z=K.boundaryMoments(L,R,[],d,9,B);
  ck(Z.boundary.length===1&&Z.rows.length===2&&Z.lift==="1","intrinsic boundary");
  // Each private coordinate contributes a Bernoulli(1/2) event on either hub value.
  let p=1n;for(let j=0;j<=9;j++){ck(Z.moments[j]===p*(1n<<BigInt(d-j<0?0:d-j))||j>2*w&&Z.moments[j]===0n,"analytic factorial moment");p=p*BigInt(2*w-j)/BigInt(j+1)}
  cases.push({d,m:L.length+R.length,width:Z.boundary.length,work:B.cap-B.left,peak:Z.peak,edges:Z.edges,zeroEdges:Z.zeroEdges,rows:Z.rows});
 }
 const F=[[1,-3,4],[1,-3,-5],[1,3,-4],[-1,-3,4],[-2,4,5],[-1,3,-4],[2,3,-4],[-2,-3,5],[1,2,-5],[1,4,5],[1,-2,-5],[1,4,-5],[2,-3,-4],[2,4,-5],[-1,3,-5],[-2,3,-4]];
 let q=K.enclosureSolve(5,F,40000000,2,"boundary"),r=K.enclosureSolve(5,F,40000000,2,"raw");
 ck(q.status==="WITNESS"&&K.valid(F,BigInt(q.witness))&&JSON.stringify(q.stats.rootBounds)===JSON.stringify(r.stats.rootBounds),"same enclosure");
 let refused=false;try{K.boundaryMoments([[[1n,0]]],[[[1n,1]]],[],1,2,new K.Work(10000),0)}catch(e){refused=e instanceof K.Refusal}ck(refused,"boundary cap");
 return {status:"PASS",points,checks,nonzero,empty,cases,enclosure:{work:q.work,raw:r.work,root:q.stats.rootBounds,queries:q.stats.momentQueries.length}};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));}
