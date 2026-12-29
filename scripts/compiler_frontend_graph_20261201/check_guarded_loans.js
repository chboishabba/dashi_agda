// Conservative local scalar loan analysis; synthetic printed bodies.
// No claim of complete Rust/Blaze NLL or pointer semantics.
const C=require("./cfg_wire"),A=require("./lower_kept_guarded_array");
const table="t0 Uint(U8)\nt1 Ref(Mut, PTy(0))\nt2 Ref(Not, PTy(0))\n";
const decl="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t0 binding pat0 mut\nlocal _4: t1 binding pat1\nlocal _5: t2 binding pat2\nlocal _6: t2 binding pat3\norigin 'o0\norigin 'o1\norigin 'o2\nmentions _4 'o0\nmentions _5 'o1\nmentions _6 'o2\n";
const mut=decl+"bb0:\n  _3 = copy _1\n  live _4\n  _4 = borrow mut _3 L0 'o0\n  _4.* = copy _2\n  _0 = copy _4.*\n  dead _4\n  return\n";
const shared=decl+"bb0:\n  _3 = copy _1\n  _5 = borrow shared _3 L0 'o1\n  _6 = borrow shared _3 L1 'o2\n  _0 = copy _5.*\n  dead _5\n  _0 = copy _6.*\n  dead _6\n  return\n";
const join=decl+"bb0:\n  _3 = copy _1\n  switch copy _1 [0 -> bb1] else bb2\nbb1:\n  _5 = borrow shared _3 L0 'o1\n  goto bb3\nbb2:\n  goto bb3\nbb3:\n  _0 = copy _3\n  dead _5\n  _3 = copy _2\n  _0 = copy _3\n  return\n";
const recurrent=decl.replace("origin 'o0","const c0 = scalar 0xff: t0\norigin 'o0")+"bb0:\n  _3 = copy _1\n  goto bb1\nbb1:\n  switch copy _1 [0 -> bb3] else bb2\nbb2:\n  _4 = borrow mut _3 L0 'o0\n  _4.* = copy _2\n  dead _4\n  _1 = add(copy _1, const c0)\n  goto bb1\nbb3:\n  _0 = copy _3\n  return\n";
function fixtures(){return {mut:A.lower(mut,table),shared:A.lower(shared,table),join:A.lower(join,table),recurrent:A.lower(recurrent,table)}}
function check(){
 const f=fixtures(),need=(b,m)=>{if(!b)throw Error(m)};let cases=0,refused=0;
 for(let a=0;a<256;a++)for(const b of [0,1,42,255])for(const [kind,want] of [["mut",b],["shared",a],["join",b],["recurrent",a?b:0]]){
  const x=C.evaluate(f[kind],[a,b],5000);need(x.status==="halted"&&x.registers[0]===want&&x.memory.length===0,"loan result "+kind);cases++;
 }
 const reject=(body,ty=table)=>{let ok=false;try{A.lower(body,ty)}catch(e){ok=true}need(ok,"expected loan refusal");refused++};
 reject(mut.replace("_4.* = copy _2","_3 = copy _2")); // direct write through exclusive loan
 reject(mut.replace("_0 = copy _4.*","_0 = copy _3")); // direct read through exclusive loan
 reject(mut.replace("_4.* = copy _2","dead _3\n  _4.* = copy _2")); // owner death
 reject(mut.replace("  _0 = copy _4.*\n  dead _4","  dead _4\n  _0 = copy _4.*"));
 reject(mut.replace("  dead _4\n","")); // live loan at return
 reject(mut.replace("_4.* = copy _2","_5 = borrow shared _3 L1 'o1"));
 reject(shared.replace("_0 = copy _5.*","_5.* = copy _2\n  _0 = copy _5.*"));
 reject(shared.replace("_0 = copy _5.*","_3 = copy _2\n  _0 = copy _5.*"));
 reject(shared.replace("_6 = borrow shared _3 L1 'o2","_6 = borrow shared _3 L0 'o2"));
 reject(join.replace("_0 = copy _3\n  dead _5","_3 = copy _2\n  dead _5")); // may-loan at join
 reject(join.replace("_0 = copy _3\n  dead _5","_0 = copy _5.*\n  dead _5")); // no must-loan
 reject(recurrent.replace("  dead _4\n","")); // loan survives back edge
 reject(mut.replace("L0 'o0","L0 'o1"));
 reject(mut.replace("borrow mut","borrow 2ph"));
 reject(mut.replace("binding pat0 mut","binding pat0"));
 reject(mut.replace("_0 = copy _4.*","_5 = copy _4\n  _0 = copy _4.*"));
 reject(mut.replace("origin 'o0","origin 'o0 placeholder"));
 return {cases,refused,scope:"synthetic nonescaping scalar loans with conservative may/must CFG analysis"};
}
module.exports={check,fixtures};
if(require.main===module){
 const report=check();console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
  fs.mkdirSync(out);const f=fixtures(),records=[];
  for(const [kind,input] of [["mut",[7,42]],["shared",[255,17]],["join",[0,7]],["join",[1,42]],["recurrent",[32,42]]]){
   const stem=path.join(out,kind+"-"+input.join("-")),w=stem+".wire",ck=stem+".ck";
   fs.writeFileSync(w,C.wire(f[kind],input));const want=C.evaluate(f[kind],input,5000);
   function run(...args){const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout)}
   run("init","widecfg",ck,w);run("resume","widecfg",ck,"3");const got=run("resume","widecfg",ck,"5000"),v=run("verify","widecfg",ck);
   for(const k of ["pc","status","registers","memory","effects","wraps","source_steps"])assert.deepEqual(got[k],want[k]);
   assert.equal(got.fault,0);assert.deepEqual(got.stack,[]);assert.equal(v.microclock,got.microclock);
   records.push({kind,input,steps:got.source_steps,clock:got.microclock});
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records},null,2)+"\n");
 }
}
