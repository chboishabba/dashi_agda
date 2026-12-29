// Unified call + frame-local memory + local-loan source lowering.
const {link}=require("./link_kept_calls"),C=require("./cfg_wire");
const table="t0 Uint(U8)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 1 }\nt3 Array(PTy(0), PTy(2))\nt4 Bool\nt5 Ref(Mut, PTy(0))\n";
const decl="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\n";
const rec=decl+"local _3: t3 binding pat0 mut\nlocal _4: t1 temp e0 value\nlocal _5: t1 temp e1 value\nlocal _6: t4 temp e2 value\nlocal _7: t0 temp e3 value\nlocal _8: t0 temp e4 value\nlocal _9: t0 temp e5 value\nconst c0 = scalar 0x0: t0\nconst c1 = scalar 0x1: t1\nconst c2 = scalar 0x0: t1\nconst c3 = scalar 0xff: t0\nbb0:\n  _3 = repeat(const c0, c1)\n  _4 = const c2\n  _5 = len _3\n  _6 = lt(copy _4, copy _5)\n  assert move _6 == true, bounds(copy _5, copy _4) then bb1 unwind continue\nbb1:\n  _3[_4] = copy _1\n  switch copy _1 [0 -> bb3] else bb2\nbb2:\n  _7 = add(copy _1, const c3)\n  call fn ka<0,0>(copy _7, copy _2) -> _8 then bb4 unwind continue\nbb3:\n  _0 = copy _2\n  return\nbb4:\n  _9 = copy _3[_4]\n  _0 = add(copy _8, copy _9)\n  return\n";
const loan=decl+"local _3: t0 binding pat0 mut\nlocal _4: t5 binding pat1\nlocal _5: t0 temp e0 value\norigin 'o0\nmentions _4 'o0\nbb0:\n  _3 = copy _2\n  _4 = borrow mut _3 L0 'o0\n  call fn ka<0,0>(copy _1, copy _2) -> _5 then bb1 unwind continue\nbb1:\n  _4.* = copy _5\n  _0 = copy _4.*\n  dead _4\n  return\n";
const record=(itemKey,body)=>({itemKey,name:"fixture::"+itemKey,rung:"hf-u8",body,table});
function fixtures(){return {recursive:link([record("a",rec)],"a"),loan:link([record("a",rec),record("b",loan)],"b")}}
function check(){
 const f=fixtures(),need=(b,m)=>{if(!b)throw Error(m)};let cases=0,refused=0;
 for(const [kind,g] of Object.entries(f)){
  need(g.ownedMemory===1&&g.mailbox===1&&g.memory===2,"separate frame and ABI carriers");
  need(g.rows.some(r=>r.op==="callLocal"&&r.b===1),"owned call");
  for(let n=0;n<256;n++)for(const v of [0,1,42,255]){
   const s=C.evaluate(g,[n,v],10000);
   need(s.status==="halted"&&s.registers[0]===(v+n*(n+1)/2)%256&&s.stack.length===0,"recursive frame restoration "+kind);
   need(s.memory[0]===(kind==="recursive"?n:0)&&s.memory[1]===0,"root frame and mailbox");cases++;
  }
 }
 const reject=fn=>{let bad=false;try{fn()}catch(e){bad=true}need(bad,"expected refusal");refused++};
 reject(()=>link([record("a",rec),record("b",loan.replace("-> _5 then","-> _3 then"))],"b"));
 reject(()=>link([record("a",rec),record("b",loan.replace("copy _1, copy _2)","copy _1, copy _4)"))],"b"));
 reject(()=>link([record("a",rec.replace("copy _7, copy _2)","copy _7)"))],"a"));
 reject(()=>link([record("a",rec.replace("_9 = copy _3[_4]","_4 = const c2\n  _9 = copy _3[_4]"))],"a"));
 const mid=C.evaluate(f.recursive,[32,42],100);
 need(mid.status==="live_prefix"&&mid.stack.some(x=>x.saved_memory?.length===1),"active suspended memory");
 return {cases,refused,midFrames:mid.stack.length,recursiveRows:f.recursive.rows.length,loanRows:f.loan.rows.length};
}
module.exports={fixtures,check};
if(require.main===module){
 const report=check();console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
  fs.mkdirSync(out);const f=fixtures(),records=[];
  for(const [kind,inputs] of [["recursive",[[0,42],[1,255],[8,42],[32,42]]],["loan",[[0,7],[8,42]]]]){
   for(const input of inputs){
    const stem=path.join(out,kind+"-"+input.join("-")),w=stem+".wire",ck=stem+".ck";fs.writeFileSync(w,C.wire(f[kind],input));
    function run(...args){const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout)}
    function normalize(s){return {...s,stack:s.stack.map(f=>f.resume?{target:f.resume.target,phi:f.resume.phi,dst:f.dst,saved:f.saved,...(f.saved_memory?{saved_memory:f.saved_memory}:{})}:f)}}
    function same(got,want){got=normalize(got);want=normalize(want);for(const k of ["pc","registers","memory","effects","wraps","stack","status","fault","source_steps"])assert.deepEqual(got[k],want[k])}
    run("init","widecfg",ck,w);const part=run("resume","widecfg",ck,"40");same(part,C.evaluate(f[kind],input,40));
    if(kind==="recursive"&&input[0]===32){
     const held=run("resume","widecfg",ck,"10000");assert.equal(held.budget_complete,false);
     assert.equal(held.status,"live_prefix");same(held,C.evaluate(f[kind],input,held.source_steps));
    }
    const got=run("resume","widecfg",ck,"10000",String(1n<<8192n)),v=run("verify","widecfg",ck);
    if(kind==="recursive"&&input[0]===32){const direct=stem+".direct.ck";run("init","widecfg",direct,w);run("resume","widecfg",direct,"10000",String(1n<<8192n));assert.deepEqual(fs.readFileSync(direct),fs.readFileSync(ck));}
    same(got,C.evaluate(f[kind],input,10000));same(v,got);assert.equal(v.microclock,got.microclock);
    records.push({kind,input,steps:got.source_steps,clock:got.microclock,frames:part.stack.length});
   }
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records},null,2)+"\n");
 }
}
