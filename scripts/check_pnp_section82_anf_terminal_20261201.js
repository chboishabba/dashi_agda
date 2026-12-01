// Section82 ANF observer and original clocked path replay.
function campaign(tape,observe){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 function machine(d,offset,mix=false){
  return {read:q=>(q>>1)===1,step(q,v,x){
   const p=q>>1,b=q&1;
   if(p===0)return [2+b,2,1];
   if(p===1)return x===2?[4+b,2,-1]:[2+b,x,1];
   if(v===2)return [(b^offset)?-2:-1,2,0];
   if(p===2)return [6+v,v,-1];
   if(p<d+2)return [2*(p+1)+(b&v),v,-1];
   return [2*p+(mix?b^v:b),v,-1];
  }};
 }
 const evalP=(P,x)=>P.reduce((b,m)=>b^Number((BigInt(m)&x)===BigInt(m)),0);
 const weight=x=>{let z=0;while(x){x&=x-1n;z++}return z};
 let pointChecks=0,reopens=0,addressChecks=0,traceChecks=0,rows=[];
 for(const N of [4,8,16,64,256,1024,4096])for(const d of [2,3])for(const offset of [0,1]){
  const M=machine(d,offset),T=2*N+4,z=observe(M,N,T,3,10000000);
  ck(z.status==="EXACT"&&z.peak===N&&z.steps===2*N+3,"observer");
  const P=z.reject.map(BigInt);ck(P.length===1+offset,"terminal polynomial");
  if(N<=8)for(let x=0;x<1<<N;x++){let r=tape.run(M,i=>x>>i&1,N,T);ck((r.rows.at(-1)[3]===-2)===!!evalP(P,BigInt(x)));pointChecks++}
  let x=P.reduce((a,b)=>weight(a)<=weight(b)?a:b);ck(evalP(P,x)===1&&weight(x)<=d,"minimal monomial");
  const n=Math.log2(N),I=[];for(let i=0;i<N;i++)if(x>>BigInt(i)&1n)I.push(i);
  const G=[],emit=(op,a,b)=>{G.push([op,a,b]);return n+G.length-1},inv=new Map();
  const neg=i=>{if(!inv.has(i))inv.set(i,emit("not",i,i));return inv.get(i)};
  let terms=I.map(i=>Array.from({length:n},(_,j)=>i>>j&1?j:neg(j)).reduce((a,b)=>emit("and",a,b)));
  const out=terms.length?terms.reduce((a,b)=>emit("or",a,b)):-1;
  function bitAt(i){const V=Array.from({length:n},(_,j)=>i>>j&1);for(let [op,a,b] of G)V.push(op==="not"?1-V[a]:op==="and"?V[a]&V[b]:V[a]|V[b]);return out<0?0:V[out]}
  for(let i=0;i<N;i++){ck(bitAt(i)===Number(x>>BigInt(i)&1n));addressChecks++}
  let r=tape.run(M,bitAt,N,T);ck(r.rows.at(-1)[3]===-2&&r.rows.at(-1)[0]===z.steps);
  let mem=new Map();
  for(const e of z.trace){
   let [t,h,p,q]=r.rows[e.time], [t1,h1,p1,q1]=r.rows[e.time+1];
   ck(t===e.time&&h===e.head&&p===e.position&&q===2*e.phase+evalP(e.control,x));
   ck((e.cell===null?2:evalP(e.cell,x))===(mem.get(h)??2),"cell");
   let a=e.write===null?2:evalP(e.write,x);
   let direct=M.step(q,mem.get(h)??2,M.read(q)?p<N?bitAt(p):2:2);
   ck(a===direct[1]&&h1===e.nextHead&&p1===e.nextPosition&&q1===(e.nextPhase<0?(evalP(e.nextControl,x)?-2:-1):2*e.nextPhase+evalP(e.nextControl,x)),"edge replay");
   mem.set(h,a);traceChecks++;
  }
  reopens++;rows.push({N,d,offset,work:z.work,steps:z.steps,peak:z.peak,weight:weight(x),gates:G.length,trace:z.trace.length,cancel:z.cancel});
 }
 let refusal=observe(machine(4,0),8,20,3,100000);
 ck(refusal.status==="UNKNOWN"&&refusal.reason==="degree"&&refusal.trace.at(-1).residual.length>0,"degree residual");
 ck(observe(machine(2,0),8,20,3,0).reason==="cap");
 const Z={read:()=>false,step:(q,v,x)=>(q>>1)===0?[2,0,0]:[-1,0,0]};
 let zero=observe(Z,4,4,3,1000);ck(zero.status==="EXACT"&&zero.reject.length===0&&zero.trace[0].write.length===0&&zero.trace[0].cell===null,"zero blank");
 // Read one bit and write it; next phase XORs that cell with same data bit.
 const C={read:q=>(q>>1)===0,step:(q,v,x)=>(q>>1)===0?[2+x,x,0]:[((q&1)^v)?-2:-1,v,0]};
 let cancel=observe(C,4,4,3,1000);ck(cancel.status==="EXACT"&&cancel.reject.length===0&&cancel.cancel>0,"actual cancellation");
 return {status:"PASS",pointChecks,reopens,addressChecks,traceChecks,rows,degreeRefusal:refusal.trace.at(-1),zeroTrace:zero.trace,cancellationTrace:cancel.trace};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_section81_affine_terminal_20261201.js").observeANF),null,2));}
