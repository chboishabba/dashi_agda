// Retained actual Blaze master records plus independent source-level oracles.
const {lower}=require("./lower_kept_cfg"),W=require("./wide_scalar_chart"),C=require("./cfg_wire"),{link}=require("./link_kept_calls"),{fixture}=require("./check_wide_scalar_chart");
const need=(b,m)=>{if(!b)throw Error(m)};
function check(selected=[]){
 let mul=0,traps=0,loop=0,divergent=0,calls=0,refusals=0,unitCalls=0;
 for(const width of [8,16,32,64,128])for(const signed of [false,true])for(const checked of [false,true]){
  const {g}=fixture(width,signed,"mul",checked),cast=x=>signed?BigInt.asIntN(width,x):BigInt.asUintN(width,x);
  const min=signed?-(1n<<BigInt(width-1)):0n,max=signed?(1n<<BigInt(width-1))-1n:(1n<<BigInt(width))-1n;
  for(const a of [0n,1n,3n,min,max,-1n].map(cast))for(const b of [0n,1n,2n,min,max,-1n].map(cast)){
   const x=C.evaluate(g,W.inputs(g,[a,b]),2000000),v=a*b,fail=checked&&(v<min||v>max);
   need(x.status===(fail?"trapped":"halted"),"multiply status");if(fail){need(x.fault===8&&W.decode(x.registers,g.wordLayout[0])===0n,"multiply fault");traps++}else need(W.decode(x.registers,g.wordLayout[0])===cast(v),"multiply value");
   need(W.decode(x.registers,g.wordLayout[1])===a&&W.decode(x.registers,g.wordLayout[2])===b&&x.wraps.length===0,"multiply input/effect preservation");mul++;
  }
 }
 const retained=[{"id":"0002","body":"types t4 l0\ntylists t0 t1\nty t4 = tuple <0,2>\nlocal _0: t0 return mut\nlocal _1: t0 arg 0\nlocal _2: t0 binding pat1 mut\nlocal _3: t0 binding pat2 mut\nlocal _4: t2 temp e18 value mut\nlocal _5: t2 temp e17 value mut\nlocal _6: t1 temp e4 value mut\nlocal _7: t2 temp e7 value mut\nlocal _8: t4 temp e7 value mut\nlocal _9: t2 temp e12 value mut\nlocal _10: t0 temp e11 value mut\nlocal _11: t4 temp e11 value mut\nlocal _12: t3 temp e15 value mut\nlocal _13: t2 temp e14 value mut\nlocal _14: t3 temp e14 value mut\nconst c0 = scalar 0x0: t0\nconst c1 = scalar 0x1: t0\nbb0:\n  live _2 @60..69\n  _2 = const c0 @72..73\n  live _3 @83..88\n  _3 = const c1 @91..92\n  live _4 @98..157\n  goto bb1 @98..157\nbb1:\n  live _5 @98..157\n  live _6 @104..110\n  _6 = le(copy _3, copy _1) @104..110\n  switch copy _6 [0 -> bb4] else bb3 @98..157\nbb3:\n  dead _6 @98..157\n  live _7 @121..131\n  _8 = checked add(copy _2, copy _3) @121..131\n  assert copy _8.1:t1 == false, overflow_add(copy _2, copy _3) then bb6 unwind continue @121..131\nbb6:\n  _2 = copy _8.0:t0 @121..131\n  _7 = tuple t2() @121..131\n  dead _7 @121..131\n  live _9 @141..150\n  live _10 @145..150\n  _11 = checked add(copy _3, const c1) @145..150\n  assert copy _11.1:t1 == false, overflow_add(copy _3, const c1) then bb7 unwind continue @145..150\nbb7:\n  _10 = copy _11.0:t0 @145..150\n  _3 = copy _10 @141..150\n  _9 = tuple t2() @141..150\n  dead _10 @141..150\n  dead _9 @141..150\n  _5 = tuple t2() @111..157\n  goto bb5 @98..157\nbb4:\n  dead _6 @98..157\n  live _13 @98..157\n  _4 = tuple t2() @98..157\n  dead _13 @98..157\n  dead _6 @98..157\n  dead _5 @98..157\n  goto bb2 @98..157\nbb8:\n  dead _13 @98..157\n  goto bb5 @98..157\nbb5:\n  dead _5 @98..157\n  goto bb1 @98..157\nbb2:\n  dead _4 @98..157\n  _0 = copy _2 @162..167\n  dead _3 @50..169\n  dead _2 @50..169\n  return @50..169\n","table":"t0 Int(I32)\nt1 Bool\nt2 Tuple(List { start: 0, len: 0 })\nt3 Never\n"},{"id":"0003","body":"local _0: t1 return mut\nlocal _1: t1 temp e2 value mut\nlocal _2: t1 temp e1 value mut\nlocal _3: t0 temp e0 value mut\nbb0:\n  goto bb1 @76..83\nbb1:\n  live _3 @81..83\n  _3 = tuple t0() @81..83\n  dead _3 @76..83\n  goto bb1 @76..83\nbb2:\n  return @70..85\n","table":"t0 Tuple(List { start: 0, len: 0 })\nt1 Never\n"},{"id":"0004","body":"local _0: t1 return mut\nlocal _1: t1 temp e2 value mut\nlocal _2: t1 temp e1 value mut\nlocal _3: t0 temp e0 value mut\nbb0:\n  goto bb1 @78..85\nbb1:\n  live _3 @83..85\n  _3 = tuple t0() @83..85\n  dead _3 @78..85\n  goto bb1 @78..85\nbb2:\n  return @72..87\n","table":"t0 Tuple(List { start: 0, len: 0 })\nt1 Never\n"}];
 for(const x of retained){
  const g=lower(x.body,x.table,{wide:true});
  if(x.id==="0002"){for(const n of [-1n,0n,1n,2n,10n,30n]){const v=C.evaluate(g,W.inputs(g,[n]),200000);need(v.status==="halted"&&W.decode(v.registers,g.wordLayout[0])===(n<=0n?0n:n*(n+1n)/2n),"actual retained loop");loop++}}
  else{const v=C.evaluate(g,[],200);need(v.status==="live_prefix","Never prefix");divergent++}
 }
 const table="t0 Uint(U16)\nt1 Bool\nt2 Tuple(List { start: 0, len: 0 })\n";
 const rec={rung:"hf-u8",itemKey:"1",name:"count",table,body:`local _0: t0 return
local _1: t0 arg 0
local _2: t0 temp e0 value
local _3: t0 temp e1 value
const c0 = scalar 0x1: t0
bb0:
  switch copy _1 [0 -> bb2] else bb1
bb1:
  _2 = sub(copy _1, const c0)
  call fn k1<0,0>(copy _2) -> _3 then bb3 unwind continue
bb3:
  _0 = add(copy _3, const c0)
  return
bb2:
  _0 = copy _1
  return
`};
 const root={rung:"hf-u8",itemKey:"2",name:"root",table,body:`local _0: t0 return
local _1: t0 arg 0
local _2: t0 arg 1
local _3: t0 temp e0 value
local _4: t0 temp e1 value
bb0:
  call fn k1<0,0>(copy _1) -> _3 then bb1 unwind continue
bb1:
  call fn k1<0,0>(copy _2) -> _4 then bb2 unwind continue
bb2:
  _0 = add(copy _3, copy _4)
  return
`};
 const g=link([rec,root],"2",{wide:true});
 need(g.sourceIntervals.every(x=>x.start<x.end&&x.end<=g.rows.length&&g.origins[x.start].startsWith("item:")),"relocated source interval");
 selected.push({name:"wide-recursion",g,input:[1n,0n],budget:10000});
 selected.push({name:"multiply",g:fixture(8,false,"mul",false).g,input:[3n,4n],budget:10000});
 selected.push({name:"multiply-overflow",g:fixture(8,false,"mul",true).g,input:[128n,2n],budget:10000});
 for(const a of [0n,1n,4n,8n])for(const b of [0n,1n,5n,9n]){
  const v=C.evaluate(g,W.inputs(g,[a,b]),200000);need(v.status==="halted"&&W.decode(v.registers,g.wordLayout[0])===a+b,"wide recursive result");need(v.memory.every(x=>x===0)&&v.stack.length===0,"ABI clear");calls++;
 }
 const unit={rung:"hf-u8",itemKey:"3",name:"unit",table,body:"local _0: t2 return\nlocal _1: t2 arg 0\nbb0:\n  _0 = copy _1\n  return\n"};
 const unitRoot={rung:"hf-u8",itemKey:"4",name:"unitRoot",table,body:"local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t2 temp e0 value\nlocal _3: t2 temp e1 value\nbb0:\n  _2 = tuple t2()\n  call fn k3<0,0>(copy _2) -> _3 then bb1 unwind continue\nbb1:\n  _0 = copy _1\n  return\n"};
 const ug=link([unit,unitRoot],"4",{wide:true});
 for(const a of [0n,1n,65535n]){const v=C.evaluate(ug,W.inputs(ug,[a]),10000);need(v.status==="halted"&&W.decode(v.registers,ug.wordLayout[0])===a&&v.memory.every(x=>x===0),"zero-lane unit ABI");unitCalls++}
 selected.push({name:"unit-abi",g:ug,input:[42n],budget:10000});
 const reject=f=>{let bad=false;try{f()}catch(e){bad=true}need(bad,"expected refusal");refusals++};
 reject(()=>link([rec,{...root,table:table.replace("Uint(U16)","Int(I16)")}],"2",{wide:true}));
 reject(()=>lower("local _0: t0 return\nbb0:\n  return\n","t0 Never\n",{wide:true}));
 reject(()=>lower("local _0: t0 return\nbb0:\n  return\n","t0 Tuple(List { start: 0, len: 0 })\n",{wide:true}));
 return {mul,traps,loop,divergent,calls,unitCalls,refusals};
}
module.exports={check};
if(require.main===module){
 const selected=[],report=check(selected);console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
  fs.mkdirSync(out);let serial=0;const records=[];
  function run(...args){
   const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
   fs.writeFileSync(path.join(out,"command-"+serial++ +".json"),JSON.stringify({args,status:p.status,signal:p.signal,stdout:p.stdout,stderr:p.stderr},null,2)+"\n");
   assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout);
  }
  function same(g,flat,state){const want=C.evaluate(g,flat,state.source_steps);
   for(const k of ["pc","registers","memory","effects","wraps","status","source_steps"])assert.deepEqual(state[k],want[k],k);
   assert.equal(state.fault??0,want.fault??0);assert.deepEqual(state.stack??[],want.stack??[]);
  }
  for(const {name,g,input,budget} of selected){
   const flat=W.inputs(g,input),stem=path.join(out,name),w=stem+".wire",ck=stem+".ck",direct=stem+".direct.ck";
   const bytes=C.wire(g,flat);fs.writeFileSync(w,bytes);
   fs.writeFileSync(stem+".source.json",JSON.stringify(g,null,2)+"\n");
   run("init","widecfg",ck,w);same(g,flat,run("resume","widecfg",ck,"5"));
   const got=run("resume","widecfg",ck,String(budget)),v=run("verify","widecfg",ck),want=C.evaluate(g,flat,budget);
   same(g,flat,got);assert.notEqual(want.status,"live_prefix");assert.equal(got.status,want.status);
   assert.equal(v.microclock,got.microclock);assert.deepEqual(v.registers,got.registers);
   run("init","widecfg",direct,w);run("resume","widecfg",direct,String(budget+5));
   assert.deepEqual(fs.readFileSync(direct),fs.readFileSync(ck));
   records.push({name,input:input.map(String),status:got.status,fault:got.fault??0,steps:got.source_steps,clock:got.microclock,wire_sha256:crypto.createHash("sha256").update(bytes).digest("hex")});
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records,commands:serial},null,2)+"\n");
 }
}
