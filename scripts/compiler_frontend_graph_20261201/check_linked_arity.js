// Finite u8 scalar ABI; synthetic readouts, not actual Blaze acceptance.
const {link}=require("./link_kept_calls"),C=require("./cfg_wire");
function fixtures(){
 const t="t0 Uint(U8)\n",decl=n=>"local _0: t0 return\n"+Array.from({length:n},(_,i)=>"local _"+(i+1)+": t0 arg "+i+"\n").join("");
 const rec=(key,body)=>({itemKey:key,rung:"hf-u8",name:"fixture::"+key,body,table:t});
 const leaf=rec("a",decl(2)+"bb0:\n  switch copy _1 [0 -> bb1] else bb2\nbb1:\n  _0 = copy _2\n  return\nbb2:\n  _0 = copy _1\n  return\n");
 const root=rec("b",decl(3)+"local _4: t0 temp e0 value\nbb0:\n  call fn ka<0,0>(copy _2, copy _3) -> _4 then bb1 unwind continue\nbb1:\n  call fn ka<0,0>(copy _1, move _4) -> _0 then bb2 unwind continue\nbb2:\n  return\n");
 const z=rec("c",decl(0)+"const c0 = scalar 0x2a: t0\nbb0:\n  _0 = const c0\n  return\n");
 const zroot=rec("d",decl(1)+"local _2: t0 temp e0 value\nbb0:\n  call fn kc<0,0>() -> _2 then bb1 unwind continue\nbb1:\n  call fn ka<0,0>(copy _1, copy _2) -> _0 then bb2 unwind continue\nbb2:\n  return\n");
 const recursive=rec("e",decl(2)+"local _3: t0 temp e0 value\nconst c0 = scalar 0xff: t0\nbb0:\n  switch copy _1 [0 -> bb2] else bb1\nbb1:\n  _3 = add(copy _1, const c0)\n  call fn ke<0,0>(copy _3, copy _2) -> _0 then bb3 unwind continue\nbb2:\n  _0 = copy _2\n  return\nbb3:\n  return\n");
 return {leaf,root,z,zroot,recursive,multi:link([root,leaf],"b"),zero:link([zroot,z,leaf],"d"),recur:link([recursive],"e")};
}
function check(){
 const need=(b,m)=>{if(!b)throw Error(m)},f=fixtures();let multi=0,zero=0,recur=0,refused=0;
 for(let a=0;a<256;a++)for(const b of [0,1,127,255])for(const c of [0,42,255]){
  const s=C.evaluate(f.multi,[a,b,c],1000);need(s.status==="halted"&&s.registers[0]===(a||b||c)&&s.memory.every(x=>x===0)&&s.stack.length===0,"ordered args");multi++;
 }
 for(let a=0;a<256;a++){const s=C.evaluate(f.zero,[a],1000);need(s.status==="halted"&&s.registers[0]===(a||42)&&s.memory.every(x=>x===0),"zero argument");zero++}
 for(let a=0;a<256;a++)for(const b of [0,42,255]){
  const s=C.evaluate(f.recur,[a,b],10000);need(s.status==="halted"&&s.registers[0]===b&&s.wraps.length===a&&s.memory.every(x=>x===0)&&!s.stack.length,"recursive args");recur++;
 }
 // At each original body entry or source body boundary the reserved
 // mailbox is clear. Only explicit ABI store/call/load/clear spans may
 // expose intermediate mailbox values in the exact lowered trace.
 for(const [g,args] of [[f.multi,[0,7,42]],[f.zero,[0]],[f.recur,[8,42]]]){
  const entries=new Set(g.functions.map(x=>x.entry+1+2*Math.max(0,x.args-1)));
  const end=C.evaluate(g,args,10000);
  for(let i=0;i<end.source_steps;i++){const s=C.evaluate(g,args,i);if(entries.has(s.pc))need(s.memory.every(v=>v===0),"entry mailbox residue")}
 }
 const reject=fn=>{let ok=false;try{fn()}catch(_){ok=true}need(ok,"expected refusal");refused++};
 reject(()=>link([{...f.root,body:f.root.body.replace("copy _2, copy _3","copy _2")},f.leaf],"b"));
 reject(()=>link([{...f.root,body:f.root.body.replace("copy _2, copy _3","copy _2, copy _3, copy _1")},f.leaf],"b"));
 reject(()=>link([{...f.zroot,body:f.zroot.body.replace("kc<0,0>()","kc<0,0>(copy _1)")},f.z,f.leaf],"d"));
 reject(()=>link([{...f.root,body:f.root.body.replace("copy _2, copy _3","move _2, copy _2")},f.leaf],"b"));
 return {multi,zero,recur,refused,scope:"synthetic finite-u8 ABI source referee"};
}
module.exports={fixtures,check};
if(require.main===module)console.log(JSON.stringify(check()));
