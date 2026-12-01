// Synthetic current printed-body regressions. Actual Blaze capture is a
// separate acceptance gate. No kernel/extraction or native C++ claim here.
const assert=require("node:assert/strict"),C=require("./cfg_wire"),L=require("./lower_kept_cfg");
const table="t0 Uint(U8)\n";
const body=`local _0: t0 return
local _1: t0 arg 0
local _2: t0 arg 1
const c0 = scalar 0xff: t0
bb0:
  switch copy _1 [0 -> bb2] else bb1
bb1:
  _2 = add(copy _2, copy _1) @1..3
  _1 = add(copy _1, const c0)
  goto bb0
bb2:
  _0 = copy _2
  return
`;
const g=L.lower(body,table);
let checks=0,refused=0;
for(let i=0;i<256;i++)for(const j of [0,1,127,255]){
 const x=C.evaluate(g,[i,j],2000);
 assert.equal(x.status,"halted");assert.equal(x.registers[0],(j+i*(i+1)/2)%256);checks++;
}
for(const bad of [
 body.replace("_0 = copy _2","_0 = copy _0"),
 body.replace("copy _1, const c0","move _1, copy _1"),
 body.replace("0 -> bb2","1 -> bb2"),body.replace("goto bb0","goto bb9"),
 body.replace("add(copy _2","checked add(copy _2"),body.replace("bb2:","bb2 cleanup:"),
 body.replace("return\n","dead _0\n  return\n")
]){assert.throws(()=>L.lower(bad,table));refused++}
module.exports={g,body,table};
if(require.main===module)console.log(JSON.stringify({checks,refused,synthetic_body_only:true}));
