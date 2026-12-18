// Heterogeneous finite product transport; source-independent value oracle.
const {lower}=require("./lower_kept_cfg"),W=require("./wide_scalar_chart"),C=require("./cfg_wire"),{link}=require("./link_kept_calls");
const need=(b,m)=>{if(!b)throw Error(m)};
const table="t0 Uint(U8)\nt1 Int(I16)\nt2 Bool\nt3 Tuple(List { start: 0, len: 3 })\nt4 Tuple(List { start: 3, len: 2 })\nl0 PTy(0)\nl1 PTy(1)\nl2 PTy(2)\nl3 PTy(3)\nl4 PTy(0)\n";
const callee={rung:"hf-u8",itemKey:"1",name:"pack",table,body:`local _0: t4 return
local _1: t3 arg 0
local _2: t0 arg 1
bb0:
  _1.0:t0 = copy _2
  _0 = tuple t4(copy _1, copy _2)
  return
`};
const root={rung:"hf-u8",itemKey:"2",name:"root",table,body:`local _0: t4 return
local _1: t0 arg 0
local _2: t1 arg 1
local _3: t2 arg 2
local _4: t0 arg 3
local _5: t3 temp e0 value
bb0:
  _5 = tuple t3(copy _1, copy _2, copy _3)
  call fn k1<0,0>(copy _5, copy _4) -> _0 then bb7 unwind continue
bb7:
  return
`};
function check(){
 const g=link([root,callee],"2",{wide:true});let linked=0,projection=0,refusals=0;
 for(const a of [0n,255n])for(const b of [-32768n,-1n,32767n])for(const f of [0n,1n])for(const v of [0n,42n,255n]){
  const s=C.evaluate(g,W.inputs(g,[a,b,f,v]),10000),out=W.decode(s.registers,g.wordLayout[0]);
  need(s.status==="halted"&&out[0][0]===v&&out[0][1]===b&&out[0][2]===f&&out[1]===v&&s.memory.every(x=>x===0),"product ABI");
  need(W.decode(s.registers,g.wordLayout[1])===a,"caller preserved");linked++;
 }
 const body="local _0: t1 return\nlocal _1: t3 arg 0\nbb0:\n  _0 = copy _1.1:t1\n  return\n",h=lower(body,table,{wide:true});
 for(const b of [-32768n,-1n,0n,32767n]){const s=C.evaluate(h,W.inputs(h,[[42n,b,1n]]),1000);need(s.status==="halted"&&W.decode(s.registers,h.wordLayout[0])===b,"product projection");projection++}
 const reject=f=>{let bad=false;try{f()}catch(e){bad=true}need(bad,"expected refusal");refusals++};
 reject(()=>lower(body.replace(".1:t1",".1:t0"),table,{wide:true}));
 reject(()=>lower(body.replace("copy _1.1:t1","move _1.1:t1"),table,{wide:true}));
 reject(()=>link([root,{...callee,table:table.replace("Int(I16)","Uint(U16)")}],"2",{wide:true}));
 reject(()=>lower(root.body.replace("copy _2, copy _3","copy _3, copy _2"),table,{wide:true,linked:true}));
 reject(()=>lower(body,table.replace("l0 PTy(0)","l0 PTy(3)"),{wide:true}));
 return {linked,projection,refusals,rows:g.rows.length,registers:g.registers};
}
module.exports={check};if(require.main===module)console.log(JSON.stringify(check()));
