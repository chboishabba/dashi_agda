// Retained real Blaze body (master 22c85c2b02, blaze-memory-array-direct-20261206-r16/records/0001/).
// Original upstream Blaze text; DASHI adapter regression, not a new capture.
const assert=require("node:assert/strict"),L=require("./lower_kept_cfg"),A=require("./lower_kept_guarded_array"),C=require("./cfg_wire"),W=require("./wide_scalar_chart");
const actualBody="types t2 l0\ntylists t0 t1\nty t2 = tuple <0,2>\nlocal _0: t0 return mut\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t1 temp e2 value mut\nlocal _4: t2 temp e5 value mut\nlocal _5: t2 temp e9 value mut\nbb0:\n  live _3 @40..45\n  _3 = gt(copy _1, copy _2) @40..45\n  switch copy _3 [0 -> bb2] else bb1 @37..70\nbb1:\n  dead _3 @37..70\n  _4 = checked sub(copy _1, copy _2) @48..53\n  assert copy _4.1:t1 == false, overflow_sub(copy _1, copy _2) then bb4 unwind continue @48..53\nbb4:\n  _0 = copy _4.0:t0 @48..53\n  goto bb3 @37..70\nbb2:\n  dead _3 @37..70\n  _5 = checked sub(copy _2, copy _1) @63..68\n  assert copy _5.1:t1 == false, overflow_sub(copy _2, copy _1) then bb5 unwind continue @63..68\nbb5:\n  _0 = copy _5.0:t0 @63..68\n  goto bb3 @37..70\nbb3:\n  return @31..72\n";
const actualTypes="t0 Int(I32)\nt1 Bool\n";
const actual=L.lower(actualBody,actualTypes,{wide:true});
let comparisons=0,actualChecks=0,copies=0,refusals=0;
for(const a of [-2147483648n,-1n,0n,1n,2147483647n])for(const b of [-2147483648n,-1n,0n,1n,2147483647n]){
 const v=C.evaluate(actual,W.inputs(actual,[a,b]),10000),want=a>b?a-b:b-a;
 assert.equal(v.status,want>2147483647n?"trapped":"halted");
 if(want>2147483647n)assert.equal(v.fault,8);else assert.equal(W.decode(v.registers,actual.wordLayout[0]),want);
 actualChecks++;
}
assert(actual.origins.some(x=>x.startsWith("blaze:bb4:")));
for(const [type,values] of [["Int(I8)",[-128n,-1n,0n,1n,127n]],["Uint(U8)",[0n,1n,127n,128n,255n]],["Int(I32)",[-2147483648n,-1n,0n,1n,2147483647n]],["Uint(U128)",[0n,1n,1n<<127n,(1n<<128n)-1n]]]){
 for(const op of ["eq","ne","lt","le","gt","ge"]){
  const table="t0 "+type+"\nt1 Bool\n",body="local _0: t1 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nbb0:\n  _0 = "+op+"(copy _1, copy _2)\n  goto bb17\nbb17:\n  return\n";
  const g=L.lower(body,table,{wide:true});
  for(const a of values)for(const b of values){
   const expected={eq:a===b,ne:a!==b,lt:a<b,le:a<=b,gt:a>b,ge:a>=b}[op];
   const v=C.evaluate(g,W.inputs(g,[a,b]),10000);assert.equal(v.status,"halted");assert.equal(W.decode(v.registers,g.wordLayout[0]),BigInt(expected));assert.deepEqual(v.wraps,[]);comparisons++;
  }
 }
}
const table="t0 Uint(U8)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 2 }\nt3 Array(PTy(0), PTy(2))\nt4 Bool\n";
const body=`local _0: t0 return
local _1: t0 arg 0
local _2: t0 arg 1
local _3: t3 binding pat0 mut
local _4: t3 binding pat1 mut
local _5: t1 temp e0 value
local _6: t1 temp e1 value
local _7: t4 temp e2 value
const c0 = scalar 0x0: t0
const c1 = scalar 0x2: t1
bb0:
  _3 = repeat(const c0, c1)
  _4 = repeat(const c0, c1)
  _5 = cast int_to_int(copy _1) as t1
  _6 = len _3
  _7 = lt(copy _5, copy _6)
  assert move _7 == true, bounds(copy _6, copy _5) then bb9 unwind continue
bb17:
  _4[_5] = copy _3[_5]
  _4[_5] = copy _4[_5]
  _0 = copy _4[_5]
  return
bb9:
  _3[_5] = copy _2
  _6 = len _4
  _7 = lt(copy _5, copy _6)
  assert move _7 == true, bounds(copy _6, copy _5) then bb17 unwind continue
`;
const g=A.lower(body,table);assert(g.origins.some(x=>x.startsWith("blaze:bb17:")));
for(let i=0;i<256;i++)for(const v of [0,1,255]){
 const x=C.evaluate(g,[i,v],1000);assert.equal(x.status,i<2?"halted":"trapped");
 if(i<2){assert.equal(x.registers[0],v);const expected=[0,0,0,0];expected[i]=v;expected[2+i]=v;assert.deepEqual(x.memory,expected)}
 else{assert.equal(x.fault,3);assert.deepEqual(x.memory,[0,0,0,0])}
 copies++;
}
for(const bad of [body.replace("then bb17","then bb99"),body.replace("bb17:","bb9:"),body.replace("bb0:","bb1:"),body.replace("_6 = len _4","_6 = len _3")]){
 assert.throws(()=>A.lower(bad,table));refusals++;
}
for(const bad of [actualBody.replace("else bb1","else bb99"),actualBody.replace("bb4:","bb1:"),actualBody.replace("bb0:","bb99:")]){
 assert.throws(()=>L.lower(bad,actualTypes,{wide:true}));refusals++;
}
console.log(JSON.stringify({comparisons,actualChecks,copies,refusals,retainedMasterBody:"22c85c2b02/records/0001",nativeExecution:false}));
