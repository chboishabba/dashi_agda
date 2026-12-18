// Section102: exact Hamming-ball quotient of nonlinear trajectory indicator.
function campaign(K,tape,Mix){
 const ck=(x,m)=>{if(!x)throw Error(m||"ball")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=102370,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},tests=0,points=0,empty=0,hit=0,omitted=0,controls=[];
 for(let N of [2,3,4,5,6])for(let i=0;i<15;i++){
  let q=3,T=N+4,R=seq(q).map(()=>!!rnd(2)),S=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1]))),M={read:s=>R[s],step:(s,v,x)=>S[s][v][x]};
  let traces=new Map();for(let x=0;x<2**N;x++){let r=tape.run(M,i=>x>>i&1,N,T);if(r.rows.at(-1)[3]===-2){let p=r.rows.map(z=>[z[1],z[2]]);traces.set(JSON.stringify(p),p)}}
  for(let [key,p] of traces)for(let d=0;d<=Math.min(N,3);d++)for(let b of [0,2**N-1,rnd(2**N)]){let z=K.compile(M,q,N,T,p,d,new Mix.Work(20000000),true,String(b));ck(z.status!=="UNKNOWN",z.reason);tests++;omitted+=z.omitted;let P=z.polynomial.map(BigInt),any=false;
    for(let y=0;y<2**N;y++)if(K.wt(BigInt(y))<=d){let x=y^b,r=tape.run(M,i=>x>>i&1,N,T),v=Number(r.rows.at(-1)[3]===-2&&JSON.stringify(r.rows.map(z=>[z[1],z[2]]))===key);ck(K.val(P,BigInt(y))===v,"ball exact");any||=!!v;points++}
    ck(any===(z.status==="WITNESS"));if(any){hit++;ck(K.verify(M,q,N,T,z,d,20000000));ck(K.wt(BigInt(z.word)^BigInt(b))===z.patch&&z.patch<=d)}else empty++;
  }
 }
 // High degree live computation followed by an exact cancellation:
 // compute AND of all input bits in control, then reject unconditionally.
 // Fixed trajectory, all input values permitted, so the ball hit is zero.
 for(let N of [8,32,128]){let M={read:()=>true,step(s,v,x){if(x===2)return [-2,2,0];return [s===0?1+x:1+((s-1)&x),2,0]}},T=N+1,x=(1n<<BigInt(N))-1n,a=K.produce(tape,M,3,N,T,x,2,20000000,true),b=K.produce(tape,M,3,N,T,x,2,20000000,true,"0");
  ck(a.status==="UNKNOWN"&&a.reason==="degree");ck(b.status==="WITNESS"&&b.word==="0"&&b.omitted>0&&K.verify(M,3,N,T,b,2,20000000));controls.push({N,old:a.status,reason:a.reason,new:b.status,patch:b.patch,omitted:b.omitted,work:b.work})
 }
 return {tests,points,empty,hit,omitted,controls}
}
module.exports=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_section102_trace_anf_20261202.js')(M),require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),M),null,2))}
