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

function pairedEmission(G,V,J,Arc,Index,R){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const a=G.gateProgram(J.assembler,false,false,true),A=V.compiler(a.program,a.regs,a.io),F={...A,delta:(q,s)=>A.rules.get(q+"|"+s)};
 const rows=[];
 for(let [n,b,s] of [[1,101,1],[2,101,1]]){
  const L=R.local(F,A.frame([]).slice(0,-2),A.tags,{b}),M=Arc.compile(L,{symbolic:true});
  let finish=null;
  const z=R.run(M,Array.from({length:2**n},(_,i)=>i&1),Index,250000000,null,({q,h,t,T,uncell})=>{
   if(q[0]!=="sub"||!q[1].startsWith("chain/"))return false;
   const symbol=uncell(T.get(h))[2],raw=symbol==="_"?"_":symbol.slice(2);
   if(F.delta(q[1].slice(6),raw)?.[0]!=="DONE")return false;
   let out=[],inside=false;
   for(let i=h;i<h+100000;i++){
    let a=uncell(T.get(i))[2];if(a==="D:O"){inside=true;continue}if(a==="D:Z")break;if(inside)out.push(a.slice(2))
   }
   finish={t,out};return true;
  });
  ck(finish,"paired gate emission stopped before commit "+JSON.stringify({n,t:z.t,q:z.q}));
  const ref=V.execute(A,G.gateInput(n,s,0n,0,{gates:[],out:0}),250000000);
  ck(ref.q==="DONE"&&JSON.stringify(finish.out)===JSON.stringify(ref.out),"exact original paired output "+JSON.stringify({n,actual:finish.out.length,want:ref.out.length}));
  rows.push({n,b,s,clock:z.t,extent:z.extent,outputSymbols:finish.out.length,localClock:ref.steps});
 }
 return {checks:rows.length,rows};
}

module.exports={campaign,pairedEmission};
if(require.main===module)console.log(JSON.stringify((process.argv[2]==="--emit"?pairedEmission:campaign)(require("./check_pnp_physical_gate_cnf.js"),require("./check_pnp_physical_selector_decode.js"),require("./check_pnp_physical_tableau_join.js"),require("./check_pnp_terminal_archive_compiler.js"),require("./check_pnp_physical_interval_tape.js"),require("./check_pnp_physical_archive_recurrent_bridge.js"))));
