// Section101: backward consumer demand joined to affine trace fibre.
function campaign(K,tape,rect){
 const ck=(x,m)=>{if(!x)throw Error(m||"live affine")},seq=n=>Array.from({length:n},(_,i)=>i),par=x=>{let a=0;while(x){x&=x-1n;a^=1}return a};let rows=[],certs=0,completions=0,random=0,seed=101371,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 function test(N,T,M,q,name,anchors){let maxRank=0,maxLive=0,maxPins=0,maxPatch=0,deadWrites=0,nn=0;
  for(let x of anchors){let r=tape.run(M,i=>Number(x>>BigInt(i)&1n),N,T);if(r.rows.at(-1)[3]!==-2)continue;let a=K.produce(tape,M,q,N,T,x,50000000),b=K.produce(tape,M,q,N,T,x,50000000,true),c=rect.produce(tape,M,q,N,T,x);
   ck(a.status==="WITNESS"&&b.status==="WITNESS"&&K.verify(M,q,N,T,b,50000000));certs++;nn++;maxRank=Math.max(maxRank,a.rank);maxLive=Math.max(maxLive,b.rank);maxPins=Math.max(maxPins,c.pins);maxPatch=Math.max(maxPatch,b.patch);deadWrites=Math.max(deadWrites,b.deadWrites);
   ck(tape.run(M,i=>Number(BigInt(b.word)>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2);
   if(N<=8){let count=0;for(let y=0;y<2**N;y++)if(b.equations.every(e=>!par(BigInt(e)&((BigInt(y)<<1n)|1n)))){let s=tape.run(M,i=>y>>i&1,N,T);ck(s.rows.at(-1)[3]===-2&&JSON.stringify(s.rows.map(r=>[r[1],r[2]]))===JSON.stringify(b.trajectory));count++;completions++}ck(count===2**(N-b.rank))}
   if(name==="live parity with nonlinear dead writes"){ck(b.rank===1&&c.pins===N&&a.rank>=N/2,"combined advantage "+JSON.stringify({N,a:a.rank,b:b.rank,c:c.pins}));}
  }if(name!=="random")rows.push({N,name,rejects:nn,forwardRank:maxRank,liveRank:maxLive,rectanglePins:maxPins,patch:maxPatch,deadWrites})
 }
 for(let N of [4,8,16,32,64,128]){let M={read:()=>true,step(s,v,x){let p=s&1;if(x===2)return [p?-2:-1,v,0];if(s<2)return [2+(p^x),x,0];return [p^x,Number(v===1&&x===1),1]}};
  test(N,N+1,M,4,"live parity with nonlinear dead writes",N<=8?seq(2**N).map(BigInt):[1n,(1n<<BigInt(N))-2n])}
 for(let N of [2,3,4])for(let i=0;i<30;i++){let q=3,T=N+4,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test(N,T,{read:s=>R[s],step:(s,v,x)=>A[s][v][x]},q,"random",seq(2**N).map(BigInt));random++}
 return {rows,certs,completions,random}
}
module.exports=campaign;
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_section101_affine_fibre_20261202.js')(M.Work,M.Refusal),require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_section100_terminal_rectangles_20261202.js')),null,2))}
