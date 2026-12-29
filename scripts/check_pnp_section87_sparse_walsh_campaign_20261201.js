function campaign(K,G,tape,S){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},B=()=>new K.Work(50000000);
 let seed=873696,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const parity=x=>{let z=0;while(x){x&=x-1n;z^=1}return z},val=(M,x)=>[...M].reduce((a,[k,[p,n]])=>a+(parity(k&x)?n-p:p-n),0n);
 let random=0,checks=0,zeros=0,large=[],actual=[],tight=0;
 for(let j=0;j<300;j++){
  let n=1+rand(12),M=new Map();for(let i=0;i<1+rand(30);i++){let k=BigInt(rand(1<<n)),a=M.get(k)??[0n,0n];a[rand(2)]+=BigInt(rand(5));M.set(k,a)}
  M.set(1n<<BigInt(n-1),[3n,3n]);let anchor=BigInt(rand(1<<n)),Z={power:0,map:M},r=S.hit(Z,n,anchor,B()),s=[...M].filter(([k,[p,n]])=>p!==n).length;
  if(!s){ck(r.status==="ZERO");zeros++}else{ck(r.status==="WITNESS"&&val(M,r.word)===r.value&&r.value!==0n&&r.patch.length<=Math.floor(Math.log2(s)));checks++}
  random++;
 }
 // Product of d (1-chi_i) has exactly 2^d modes and no nonzero point
 // nearer than d to zero: sharp control.
 for(let d=1;d<=10;d++){
  let M=new Map(K.seq(1<<d).map(i=>[BigInt(i),parity(BigInt(i))?[0n,1n]:[1n,0n]])),r=S.hit({power:d,map:M},d,0n,B());
  ck(r.status==="WITNESS"&&r.patch.length===d&&r.word===(1n<<BigInt(d))-1n);tight++;
 }
 // Actual source machines: write all input, then revisit tape and compute
 // parity. Head and terminal phase fixed, signed Fourier support exactly2.
 function machine(offset){
  return {read:q=>(q>>1)===1,step(q,v,x){let p=q>>1,b=q&1;if(p===0)return [2+b,2,1];if(p===1)return x===2?[4+b,2,-1]:[2+b,x,1];if(v===2)return [(b^offset)?-2:-1,2,0];return [4+(b^v),v,-1]}}
 }
 for(let N of [4,8,16,32])for(let o of [0,1]){
  let M=machine(o),T=2*N+4,Z=G.observe(M,N,T,50000000);ck(Z.complete,"actual guard complete");
  let meter=B(),F=S.spectrum(Z.arena,Z.reject,N,meter);ck(F.status==="EXACT","spectrum "+N+" "+o);ck(F.trace.some(e=>e.zero>0),"local zero receipt");
  let support=[...F.map].filter(([k,[p,n]])=>p!==n).length;ck(support===2,"parity spectrum");
  if(N<=8)for(let i=0;i<1<<N;i++){let v=val(F.map,BigInt(i));ck(v===(BigInt(G.evaluate(Z.arena,Z.reject,j=>i>>j&1))<<BigInt(F.power)));checks++}
  for(let name of ["zero","one","alternating","opposite"]){
   let C=G.compile(N,name,[]),a=0n;for(let i=0;i<N;i++)if(C.anchor(i))a|=1n<<BigInt(i);
   let r=S.hit(F,N,a,meter);ck(r.status==="WITNESS"&&r.patch.length<=1);let W=G.compile(N,name,r.patch),p=G.replay(M,tape,Z,W.bit);ck(p.terminal===-2&&p.steps===2*N+3);
   actual.push({N,o,anchor:name,patch:r.patch.length,gates:W.gates.length,steps:p.steps,observerWork:Z.work,spectralWork:meter.cap-meter.left,support,retained:F.map.size,zero:F.zero})
  }
 }
 // Large original masks: 16 parity frequencies in a 4096-input chart,
 // not a claim that an arbitrary machine has this sparse spectrum.
 for(let n of [128,1024,4096]){
  let basis=K.seq(4).map(j=>{let v=0n;for(let i=j;i<n;i+=4)v|=1n<<BigInt(i);return v});
  let M=new Map(K.seq(16).map(i=>[basis.reduce((a,v,j)=>i>>j&1?a^v:a,0n),parity(BigInt(i))?[0n,1n]:[1n,0n]]));
  let Z={power:4,map:M},r=S.hit(Z,n,0n,B());ck(r.status==="WITNESS"&&r.patch.length===4&&val(M,r.word)===16n);
  let W=G.compile(n,"zero",r.patch);for(let i=0;i<n;i++)ck(W.bit(i)===Number(r.word>>BigInt(i)&1n));
  large.push({n,support:r.support,patch:r.patch.length,gates:W.gates.length,projectionSteps:r.trace.length})
 }
 ck(S.hit({power:0,map:new Map([[0n,[1n,0n]]])},1,0n,new K.Work(0)).status==="UNKNOWN");
 // Test truncated local spectral propagation on exact original Boolean
 // consumer DAGs. Actual tape replay for the parity refusals/hits.
 let approximate=[],approxChecks=0,approxHits=0,approxRefusals=0,approxActual=[];
 for(let j=0;j<160;j++){
  let n=1+rand(7),arena=[null,null];function build(i){if(i===n)return rand(2);let a=build(i+1),b=build(i+1);if(a===b)return a;arena.push([i,a,b]);return arena.length-1}
  let root=build(0),limit=1+rand(10),F=S.spectrum(arena,root,n,B(),limit);
  ck(F.status==="EXACT"||F.status==="APPROXIMATE");
  for(let x=0;x<1<<n;x++){let v=val(F.map,BigInt(x))-(BigInt(G.evaluate(arena,root,i=>x>>i&1))<<BigInt(F.power));ck((v<0n?-v:v)<=F.errorNum,"actual error");approxChecks++}
  let r=S.hit(F,n,BigInt(rand(1<<n)),B());
  if(r.status==="WITNESS"){ck(G.evaluate(arena,root,i=>Number(r.word>>BigInt(i)&1n))===1);approxHits++}else if(r.status==="UNKNOWN")approxRefusals++;
  if(F.status==="APPROXIMATE"&&r.status==="WITNESS"&&approximate.length<5)approximate.push({n,limit,power:F.power,error:String(F.errorNum),value:String(r.value),patch:r.patch.length});
 }
 // Actual machine: parity with one retained mode has exact half-scale
 // error; equality is not sufficient. Two retained modes give a hit.
 for(let N of [8,16,32]){
  let M=machine(0),Z=G.observe(M,N,2*N+4,50000000),F=S.spectrum(Z.arena,Z.reject,N,B(),1),r=S.hit(F,N,0n,B());
  ck(F.status==="APPROXIMATE"&&r.status==="UNKNOWN","strict margin");
  let H=S.spectrum(Z.arena,Z.reject,N,B(),2),u=S.hit(H,N,0n,B()),W=G.compile(N,"zero",u.patch);
  ck(u.status==="WITNESS"&&G.replay(M,tape,Z,W.bit).terminal===-2);
  approxActual.push({N,oneMode:r.status,oneError:String(F.errorNum),oneValue:String(r.value),twoMode:u.status});
 }
 return {status:"PASS",random,checks,zeros,tight,large,actual,approxChecks,approxHits,approxRefusals,approximate,approxActual};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module){let K=require("./check_pnp_mixed_source_certificate_20261129.js");console.log(JSON.stringify(campaign(K,require("./check_pnp_guarded_history_consumer_20261201.js")(),require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_section87_sparse_walsh_hit_20261201.js")(K.Work,K.Refusal)),null,2))}}
