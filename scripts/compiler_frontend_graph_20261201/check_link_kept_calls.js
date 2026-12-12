// Independent synthetic readout controls. Not an actual Blaze capture.
const {link}=require("./link_kept_calls"),C=require("./cfg_wire");
function fixtures(){
 const table="t0 Uint(U8)\n";
 const decl="local _0: t0 return\nlocal _1: t0 arg 0\n";
 const record=(itemKey,body)=>({itemKey,rung:"hf-u8",name:"fixture::"+itemKey,body,table});
 const leaf=record("a",decl+"bb0:\n  _0 = copy _1\n  return\n");
 const mid=record("b",decl+"bb0:\n  call fn ka<0,0>(copy _1) -> _0 then bb1 unwind continue\nbb1:\n  return\n");
 const root=record("c",decl+"local _2: t0 temp e0 value\nbb0:\n  call fn ka<0,0>(copy _1) -> _2 then bb1 unwind continue\nbb1:\n  call fn kb<0,0>(move _2) -> _0 then bb2 unwind continue\nbb2:\n  return\n");
 const g=link([root,leaf,mid],"c");
 const rec=record("d",decl+"local _2: t0 temp e0 value\nconst c0 = scalar 0xff: t0\nbb0:\n  switch copy _1 [0 -> bb2] else bb1\nbb1:\n  _2 = add(copy _1, const c0)\n  call fn kd<0,0>(copy _2) -> _0 then bb3 unwind continue\nbb2:\n  _0 = copy _1\n  return\nbb3:\n  return\n");
 const h=link([rec],"d");
 return {leaf,mid,root,rec,g,h};
}
function check(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const {leaf,mid,root,rec,g,h}=fixtures();
 need(g.functions.length===3&&g.rows.filter(r=>r.op==="call").length===4,"link");
 let nested=0,recursive=0,refused=0;
 for(let x=0;x<256;x++){
  const y=C.evaluate(g,[x],1000);need(y.status==="halted"&&y.registers[0]===x&&y.stack.length===0,"nested");nested++;
 }
 for(let x=0;x<256;x++){
  const y=C.evaluate(h,[x],5000);need(y.status==="halted"&&y.registers[0]===0&&y.stack.length===0&&y.wraps.length===x,"recursive");recursive++;
 }
 const prefix=C.evaluate(h,[64],40);need(prefix.status==="live_prefix"&&prefix.stack.length>1,"live recursive prefix");
 function reject(f){try{f()}catch(_){refused++;return}throw Error("expected refusal")}
 reject(()=>link([root,leaf],"c"));
 reject(()=>link([root,leaf,mid,{...leaf}],"c"));
 reject(()=>link([root,leaf,mid],"e"));
 reject(()=>link([{...mid,body:mid.body.replace("<0,0>","<0,1>")},leaf],"b"));
 reject(()=>link([{...mid,body:mid.body.replace("fn ka<0,0>","value copy _1")},leaf],"b"));
 reject(()=>link([{...leaf,body:leaf.body.replace("_0 = copy _1","dead _1\n  _0 = copy _1")}],"a"));
 reject(()=>link([{...leaf,body:leaf.body.replace("_0 = copy _1","_0 = copy _0")}],"a"));
 reject(()=>link([{...rec,body:rec.body.replace("= add(","= checked add(")}],"d"));
 reject(()=>link([{...leaf,table:"t0 Uint(U16)\n"}],"a"));
 return {nested,recursive,refused,functions:g.functions.length,callSites:g.rows.filter(r=>r.op==="call").length,recursivePrefixFrames:prefix.stack.length,scope:"synthetic printed body fixtures, exact existing JS lowering and source referee, not actual Blaze or native acceptance"};
}
module.exports={check,fixtures};
if(require.main===module)console.log(JSON.stringify(check()));
