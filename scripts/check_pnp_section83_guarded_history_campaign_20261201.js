// Section83 guarded path and signed anchored witness campaign.
function campaign(K,tape,anf){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 // first target bit 0 (or 1); other bits 1. Branch head movement by
 // actual input, write full tape, reconverge, revisit in reverse.
 function machine(first,variable=false,complement=false){
  return {read:q=>[1,2].includes(q>>1),step(q,v,x){
   let p=q>>1,b=q&1;const s=(p,b)=>2*p+b;
   if(p===0)return [s(1,b),2,1];
   if(p===1||p===2){
    if(x===2)return [s(6,b),2,-1];
    let bad=b|Number(x!==(p===1?first:1));
    if(variable&&x===0)return [s(2,bad),x,1];
    return [s(x===0?3:4,bad),x,x===0?1:-1];
   }
   if(p===3||p===4)return [s(5,b),v,p===3?-1:1];
   if(p===5)return [s(2,b),v,1];
   return v===2?[(b^Number(complement))?-1:-2,2,0]:[s(6,b),v,-1];
  }}
 }
 let points=0,paths=0,addresses=0,reopens=0,rows=[],anchorChecks=0;
 for(let N of [2,4,8,16,32,64,128])for(let first of [0,1])for(let variable of N<=16?[false,true]:[false]){
  let M=machine(first,variable),T=4*N+3,Z=K.observe(M,N,T,60000000);ck(Z.status==="EXACT"&&Z.complete,"complete "+N+" "+first+" "+variable+" "+Z.reason);
  if(N<=8)for(let x=0;x<1<<N;x++){
   let f=i=>x>>i&1,r=K.replay(M,tape,Z,f),expected=x===(first?(1<<N)-1:(1<<N)-2);
   ck((r.terminal===-2)===expected&&K.evaluate(Z.arena,Z.reject,f)===+expected);points++;paths+=r.checked;
  }
  let choices=[];
  for(let name of ["zero","one","alternating","opposite"]){
   let A=K.compile(N,name,[]),P=K.repair(Z.arena,Z.reject,N,A.anchor);
   ck(P.status==="WITNESS");let expected=0;for(let i=0;i<N;i++)expected+=Number(A.anchor(i)!==(i===0?first:1));ck(P.cost===expected,"minimum repair");anchorChecks++;
   let C=K.compile(N,name,P.patch);choices.push({name,cost:P.cost,gates:C.gates.length,patch:P.patch});
  }
  let best=choices.reduce((a,b)=>a.gates<=b.gates?a:b),C=K.compile(N,best.name,best.patch);
  for(let i=0;i<N;i++){ck(C.bit(i)===(i===0?first:1),"address");addresses++}
  let r=K.replay(M,tape,Z,C.bit);ck(r.terminal===-2&&r.checked===r.steps&&r.steps<=T);paths+=r.checked;reopens++;
  rows.push({N,first,variable,T,steps:r.steps,work:Z.work,nodes:Z.arena.length,peak:Z.peak,merges:Z.merges,zeroEdges:Z.zeroEdges,choices,best});
 }
 let U=K.observe(machine(0),8,1,1000000);ck(U.status==="UNRESOLVED"&&U.reject===0&&!U.complete,"finite absence not exclusion");
 let V=K.observe(machine(0),8,35,0);ck(V.status==="UNRESOLVED"&&V.time===0&&!V.complete,"cap");
 let M={read:()=>false,step:()=>[-1,2,0]},Z=K.observe(M,8,1);ck(Z.complete&&Z.reject===0&&Z.accept===1&&K.repair(Z.arena,Z.reject,8,()=>0).status==="EMPTY","actual exclusion");
 // Dense rejecting family: complement the terminal consumer, do not
 // geometrically negate the proof or the source path.
 let dense=[],challenge=[];
 for(let N of [8,16,32,64]){
  let M=machine(0,false,true),T=4*N+3,Z=K.observe(M,N,T,60000000);
  ck(Z.complete&&K.readout(Z)===1,"dense");
  let P=K.repair(Z.arena,Z.reject,N,()=>0),C=K.compile(N,"zero",P.patch),r=K.replay(M,tape,Z,C.bit);
  ck(P.cost===0&&r.terminal===-2&&C.gates.length===0);
  dense.push({N,rejectionCount:String((1n<<BigInt(N))-1n),gates:C.gates.length,steps:r.steps,work:Z.work});
 }
 for(let N of [8,16,32]){
  let T=4*N+3,M=machine(0,true),z=K.reopen(M,N,T,anf,60000000);
  ck(z.prior.status==="UNKNOWN"&&z.verdict===1&&z.current.complete&&z.work<=60000000,"challenge repair");
  challenge.push({N,prior:z.prior.reason,priorTime:z.prior.trace.length,current:z.current.status,work:z.work,verdict:z.verdict});
 }
 // Independent random source machines, including partial horizons, input
 // markers, early terminals and revisited tape. Check every concrete input.
 let seed=830369,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let randomPoints=0,randomEdges=0,randomRepairs=0,partial=0;
 for(let j=0;j<100;j++){
  let Q=2+rand(4),read=Array.from({length:Q},()=>!!rand(2)),R=Array.from({length:Q},()=>Array.from({length:3},()=>Array.from({length:3},()=>[rand(Q+2)-2,rand(3),rand(3)-1])));
  let M={read:q=>read[q],step:(q,v,x)=>R[q][v][x]},N=4,T=4+rand(13),Z=K.observe(M,N,T,20000000),reject=[];
  ck(Z.time<=T&&Z.reason!=="work");
  for(let x=0;x<1<<N;x++){
   let f=i=>x>>i&1,r=K.replay(M,tape,Z,f),live=Z.live.filter(z=>K.evaluate(Z.arena,z.guard,f)).length;
   ck(live===Number(r.terminal>=0)&&K.evaluate(Z.arena,Z.reject,f)===Number(r.terminal===-2)&&K.evaluate(Z.arena,Z.accept,f)===Number(r.terminal===-1),"random partition");
   if(r.terminal===-2)reject.push(x);
   randomPoints++;randomEdges+=r.checked;
  }
  ck(K.readout(Z)===(reject.length?1:Z.complete?-1:0));
  partial+=Number(!Z.complete);
  for(let name of ["zero","one","alternating","opposite"]){
   let A=K.compile(N,name,[]),P=K.repair(Z.arena,Z.reject,N,A.anchor);
   let expected=Math.min(...reject.map(x=>Array.from({length:N},(_,i)=>Number((x>>i&1)!==A.anchor(i))).reduce((a,b)=>a+b,0)));
   ck(expected===Infinity?P.status==="EMPTY":P.status==="WITNESS"&&P.cost===expected,"optimal repair");
   if(P.status==="WITNESS"){let C=K.compile(N,name,P.patch);ck(K.replay(M,tape,Z,C.bit).terminal===-2);randomRepairs++}
  }
 }
 ck(K.readout(U)===0&&K.readout(V)===0&&K.readout(Z)===-1);
 return {status:"PASS",points,paths,addresses,reopens,anchorChecks,rows,dense,challenge,randomPoints,randomEdges,randomRepairs,partial};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_guarded_history_consumer_20261201.js")(),require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_section81_affine_terminal_20261201.js").observeANF),null,2));}
