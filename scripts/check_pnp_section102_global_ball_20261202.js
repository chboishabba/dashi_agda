// Section102: all-schedule original-clock sparse rejection, no supplied trajectory.
function campaign(K,tape){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"all schedule")};let seed=102372,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},tables=0,checks=0,points=0,hits=0,empty=0,timeouts=0,early=0,rows=[];
 for(let N of [2,3,4,5,6])for(let i=0;i<24;i++){
  let q=4,T=N+5,R=seq(q).map(()=>!!rnd(2)),S=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1]))),M={read:s=>R[s],step:(s,v,x)=>S[s][v][x]};tables++;
  for(let d=0;d<=Math.min(3,N);d++)for(let b of [0,2**N-1,rnd(2**N)]){let z=K.global(M,q,N,T,d,b,30000000);ck(z.status!=="UNKNOWN",z.reason);checks++;let P=z.polynomial.map(BigInt),min=Infinity;
   for(let y=0;y<2**N;y++)if(K.wt(BigInt(y))<=d){let r=tape.run(M,y^b,N,T),last=r.rows.at(-1),v=Number(last[3]===-2);ck(K.val(P,BigInt(y))===v,"global");if(v)min=Math.min(min,K.wt(BigInt(y)));if(last[3]>=0)timeouts++;if(last[0]<T&&last[3]<0)early++;points++}
   if(min<Infinity){ck(z.status==="WITNESS"&&z.patch===min);ck(tape.run(M,i=>Number(BigInt(z.word)>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2);hits++}else{ck(z.status==="NO_BALL_REJECT");empty++}
  }
  ck(K.global(M,q,N,T,2,0,0).status==="UNKNOWN")
 }
 for(let N of [8,16,32,64,128]){const M={read:()=>true,step(s,v,x){let p=s&1;if(x===2)return [p?-2:-1,2,0];if(s<2)return [2+2*x+p,2,x];return [p^((s>>1)-1)*x,2,-x]}};
  let z=K.global(M,6,N,N+1,2,0,200000000);
  if(z.status==="WITNESS"){ck(z.patch===2&&z.polynomial.length===N/2,"quadratic");ck(tape.run(M,i=>Number(BigInt(z.word)>>BigInt(i)&1n),N,N+1).rows.at(-1)[3]===-2)}
  else ck(z.status==="UNKNOWN"&&z.reason==="cap",JSON.stringify(z));rows.push({N,status:z.status,reason:z.reason,patch:z.patch??null,terms:z.polynomial?.length??null,frontier:z.frontier,peak:z.peak,work:z.work})}
 ck(rows[0].status==="WITNESS"&&rows[1].status==="WITNESS","small quadratic");
 return {tables,checks,points,hits,empty,timeouts,early,rows}
}
module.exports=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_section102_trace_anf_20261202.js')(M),require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true)),null,2))}
