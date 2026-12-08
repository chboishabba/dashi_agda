// Actual master record 0006 and synthetic wide owned array controls.
const {lower}=require("./lower_kept_cfg"),W=require("./wide_scalar_chart"),C=require("./cfg_wire"),{link}=require("./link_kept_calls");
const need=(b,m)=>{if(!b)throw Error(m)};
function check(selected=[]){
 const actual=lower("types t5 l0\ntylists t0 t5\nty t5 = bool\nty t6 = tuple <0,2>\nlocal _0: t0 return mut\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t3 binding pat2 mut\nlocal _4: t4 temp e7 value mut\nlocal _5: t1 temp e4 value mut\nlocal _6: t1 temp e5 value mut\nlocal _7: t5 temp e5 value mut\nlocal _8: t4 temp e16 value mut\nlocal _9: t0 temp e15 value mut\nlocal _10: t1 temp e12 value mut\nlocal _11: t1 temp e13 value mut\nlocal _12: t5 temp e13 value mut\nlocal _13: t6 temp e15 value mut\nlocal _14: t1 temp e9 value mut\nlocal _15: t1 temp e10 value mut\nlocal _16: t5 temp e10 value mut\nlocal _17: t1 temp e18 value mut\nlocal _18: t1 temp e19 value mut\nlocal _19: t5 temp e19 value mut\nconst c0 = scalar 0x1: t1\nconst c1 = scalar 0x0: t0\nconst c2 = scalar 0x0: t1\nbb0:\n  live _3 @53..63\n  _3 = repeat(const c1, c0) @66..74\n  live _4 @80..93\n  live _5 @87..88\n  _5 = const c2 @80..89\n  _6 = len _3 @80..89\n  _7 = lt(copy _5, copy _6) @80..89\n  assert move _7 == true, bounds(copy _6, copy _5) then bb1 unwind continue @80..89\nbb1:\n  _3[_5] = copy _1 @80..93\n  _4 = tuple t4() @80..93\n  dead _5 @80..93\n  dead _4 @80..93\n  live _8 @99..124\n  live _9 @111..124\n  live _10 @118..119\n  _10 = const c2 @111..120\n  _11 = len _3 @111..120\n  _12 = lt(copy _10, copy _11) @111..120\n  assert move _12 == true, bounds(copy _11, copy _10) then bb2 unwind continue @111..120\nbb2:\n  _13 = checked add(copy _3[_10], copy _2) @111..124\n  assert copy _13.1:t5 == false, overflow_add(copy _3[_10], copy _2) then bb3 unwind continue @111..124\nbb3:\n  _9 = copy _13.0:t0 @111..124\n  live _14 @106..107\n  _14 = const c2 @99..108\n  _15 = len _3 @99..108\n  _16 = lt(copy _14, copy _15) @99..108\n  assert move _16 == true, bounds(copy _15, copy _14) then bb4 unwind continue @99..108\nbb4:\n  _3[_14] = copy _9 @99..124\n  _8 = tuple t4() @99..124\n  dead _14 @99..124\n  dead _10 @99..124\n  dead _9 @99..124\n  dead _8 @99..124\n  live _17 @137..138\n  _17 = const c2 @130..139\n  _18 = len _3 @130..139\n  _19 = lt(copy _17, copy _18) @130..139\n  assert move _19 == true, bounds(copy _18, copy _17) then bb5 unwind continue @130..139\nbb5:\n  _0 = copy _3[_17] @130..139\n  dead _17 @43..141\n  dead _3 @43..141\n  return @43..141\n","t0 Uint(U8)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 1 }\nt3 Array(PTy(0), PTy(2))\nt4 Tuple(List { start: 0, len: 0 })\n",{wide:true,pointerBits:64});
 let actualChecks=0,wideChecks=0,traps=0,refused=0,recursiveChecks=0;
 for(const a of [0n,1n,42n,127n,128n,254n,255n])for(const b of [0n,1n,42n,127n,128n,254n,255n]){
  const x=C.evaluate(actual,W.inputs(actual,[a,b]),100000);
  need(x.status===(a+b>255n?"trapped":"halted"),"actual array status");
  if(a+b<=255n)need(W.decode(x.registers,actual.wordLayout[0])===a+b,"actual array value");
  else need(x.fault===8,"actual checked overflow");
  actualChecks++;
 }
 const table="t0 Uint(U16)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 3 }\nt3 Array(PTy(0), PTy(2))\n";
 const body=`local _0: t0 return
local _1: t1 arg 0
local _2: t0 arg 1
local _3: t3 binding pat0 mut
local _4: t3 binding pat1 mut
const c0 = scalar 0x0: t0
const c1 = scalar 0x3: t1
bb0:
  _3 = repeat(const c0, c1)
  _4 = repeat(const c0, c1)
  _3[_1] = copy _2
  _4[_1] = copy _3[_1]
  _4[_1] = copy _4[_1]
  _0 = copy _4[_1]
  return
`;
 for(const pointerBits of [32,64]){
  const g=lower(body,table,{wide:true,pointerBits});
  for(const i of [0n,1n,2n,3n,255n,1n<<BigInt(pointerBits-1)])for(const v of [0n,1n,32768n,65535n]){
   const x=C.evaluate(g,W.inputs(g,[i,v]),100000);
   if(i>=3n){need(x.status==="trapped"&&x.fault===3&&g.sourceFaults.find(f=>f.row===x.pc)?.reason==="bounds","array bounds");traps++}
   else{
    need(x.status==="halted"&&W.decode(x.registers,g.wordLayout[0])===v,"wide array result");
    for(const arr of [g.wordLayout[3],g.wordLayout[4]])for(let j=0;j<3;j++){
     const value=W.decode(x.registers,{...arr.array.elem,lanes:arr.lanes.slice(j*16,(j+1)*16)});need(value===(BigInt(j)===i?v:0n),"array isolation");
    }
   }
   wideChecks++;
  }
 }
 selected.push({name:"wide-array-copy",g:lower(body,table,{wide:true,pointerBits:32}),input:[2n,65535n]});
 selected.push({name:"wide-array-bounds",g:lower(body,table,{wide:true,pointerBits:32}),input:[3n,42n]});
 const recTable="t0 Uint(U8)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 1 }\nt3 Array(PTy(0), PTy(2))\n";
 const recBody=`local _0: t0 return
local _1: t0 arg 0
local _2: t3 binding pat0 mut
local _3: t1 temp e0 value
local _4: t0 temp e1 value
local _5: t0 temp e2 value
const c0 = scalar 0x0: t0
const c1 = scalar 0x1: t1
const c2 = scalar 0x0: t1
const c3 = scalar 0x1: t0
bb0:
  _2 = repeat(const c0, c1)
  _3 = const c2
  _2[_3] = copy _1
  switch copy _1 [0 -> bb2] else bb1
bb1:
  _4 = sub(copy _1, const c3)
  call fn k1<0,0>(copy _4) -> _5 then bb3 unwind continue
bb3:
  _0 = add(copy _2[_3], copy _5)
  return
bb2:
  _0 = copy _2[_3]
  return
`;
 const rg=link([{rung:"hf-u8",itemKey:"1",name:"recursive_array",table:recTable,body:recBody}],"1",{wide:true,pointerBits:32});
 for(const n of [0n,1n,2n,3n,5n,8n]){const x=C.evaluate(rg,W.inputs(rg,[n]),100000);need(x.status==="halted"&&W.decode(x.registers,rg.wordLayout[0])===n*(n+1n)/2n&&x.memory.every(v=>v===0)&&x.stack.length===0,"recursive owned array");recursiveChecks++}
 selected.push({name:"recursive-array",g:rg,input:[1n]});
 const reject=f=>{let bad=false;try{f()}catch(e){bad=true}need(bad,"expected refusal");refused++};
 reject(()=>lower(body,table,{wide:true}));
 reject(()=>lower(body.replace("  _4 = repeat(const c0, c1)\n",""),table,{wide:true,pointerBits:64}));
 reject(()=>lower(body.replace("_0 = copy _4[_1]","_0 = add(copy _3, copy _4)"),table,{wide:true,pointerBits:64}));
 return {actualChecks,wideChecks,traps,refused,recursiveChecks,actualRows:actual.rows.length,actualRegisters:actual.registers};
}
module.exports={check};
if(require.main===module){
 const cases=[],report=check(cases);console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
  const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
  fs.mkdirSync(out);let serial=0;const records=[];
  function run(...args){
   const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
   fs.writeFileSync(path.join(out,"command-"+serial++ +".json"),JSON.stringify({args,status:p.status,signal:p.signal,stdout:p.stdout,stderr:p.stderr},null,2)+"\n");
   assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout);
  }
  for(const {name,g,input} of cases){
   const flat=W.inputs(g,input),stem=path.join(out,name),w=stem+".wire",ck=stem+".ck",direct=stem+".direct.ck";
   const source=JSON.stringify(g,null,2)+"\n",bytes=C.wire(g,flat);
   fs.writeFileSync(stem+".source.json",source);fs.writeFileSync(w,bytes);
   function same(state){const want=C.evaluate(g,flat,state.source_steps);
    for(const k of ["pc","registers","memory","effects","wraps","status","source_steps"])assert.deepEqual(state[k],want[k],k);
    assert.equal(state.fault??0,want.fault??0);assert.deepEqual(state.stack??[],want.stack??[]);
   }
   run("init","widecfg",ck,w);same(run("resume","widecfg",ck,"5"));
   const got=run("resume","widecfg",ck,"10000"),v=run("verify","widecfg",ck);same(got);
   assert.equal(got.status,name==="wide-array-bounds"?"trapped":"halted");
   assert.equal(v.microclock,got.microclock);assert.deepEqual(v.registers,got.registers);
   run("init","widecfg",direct,w);run("resume","widecfg",direct,"10005");assert.deepEqual(fs.readFileSync(ck),fs.readFileSync(direct));
   records.push({name,input:input.map(String),status:got.status,source_fault:g.sourceFaults.find(f=>f.row===got.pc)??null,steps:got.source_steps,clock:got.microclock,source_sha256:sha(source),wire_sha256:sha(bytes),checkpoint_sha256:sha(fs.readFileSync(ck))});
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records,commands:serial},null,2)+"\n");
 }
}
