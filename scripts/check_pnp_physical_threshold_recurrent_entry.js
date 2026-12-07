'use strict';
function campaign(G,V,J,Arc,Index,R){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const a=G.gateProgram(J.assembler,false,false,true),A=V.compiler(a.program,a.regs,a.io);
 const rows=[];
 for(let b of [1,2,101])for(let n of [1,2,4]){
  const s=b===1?2**n:b===2?2**Math.floor(n/2):1;
  const L=R.local(A,A.frame([]).slice(0,-2),A.tags,{b}),M=Arc.compile(L,{symbolic:true});
  const z=R.run(M,Array.from({length:2**n},(_,i)=>i&1),Index,10000000,null,({q})=>q[0]==="sub"&&q[1]==="chain/"+A.entry);
  const frame=A.frame(G.gateInput(n,s,0n,0,{gates:[],out:0}));
  const enc=s=>s==="_"?"_":"D:"+s;
  const actual=frame.map((_,i)=>z.uncell(z.T.get(z.h+i))[2]);
  ck(JSON.parse(z.q)[1]==="chain/"+A.entry&&JSON.stringify(actual)===JSON.stringify(frame.map(enc)),"original positive gate frame "+JSON.stringify({b,n,actual,frame}));
  const want=["W/H",...Array(n).fill("W/0"),"W/e",...Array(s).fill("W/S"),"W/e","W/old","W/c:o","W/c:e","W/end"].map(enc);
  ck(JSON.stringify(want)===JSON.stringify(want.map((_,i)=>z.uncell(z.T.get(1+i))[2])),"persistent frame");
  rows.push({b,n,s,clock:z.t,extent:z.extent,head:z.h,frameLength:frame.length});
 }
 return {rows,checks:rows.length};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_interval_tape.js"),require("./check_pnp_physical_archive_recurrent_bridge.js"))));
