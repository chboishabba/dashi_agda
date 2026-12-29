// Exact joined/recursive CFG analysis tests; synthetic BodyRef readouts.
const C=require("./cfg_wire"),A=require("./lower_kept_guarded_array");
const table="t0 Uint(U8)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 3 }\nt3 Array(PTy(0), PTy(2))\nt4 ConstValue { ty: PTy(1), bits: 1 }\nt5 Array(PTy(0), PTy(4))\nt6 Bool\n";
const decl="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t0 arg 2\nlocal _4: t3 binding pat0 mut\nlocal _5: t5 binding pat1 mut\nlocal _6: t1 temp e0 value\nlocal _7: t1 temp e1 value\nlocal _8: t6 temp e2 value\nlocal _9: t0 temp e3 value\nconst c0 = scalar 0x0: t0\nconst c1 = scalar 0x3: t1\nconst c2 = scalar 0x1: t1\nconst c3 = scalar 0x0: t1\nconst c4 = scalar 0xff: t0\n";
const setup="bb0:\n  _4 = repeat(const c0, c1)\n  _5 = repeat(const c0, c2)\n  _6 = cast int_to_int(copy _2) as t1\n  _7 = len _4\n  _8 = lt(copy _6, copy _7)\n  assert move _8 == true, bounds(copy _7, copy _6) then bb1 unwind continue\n";
const join=decl+setup+"bb1:\n  switch copy _1 [0 -> bb2] else bb3\nbb2:\n  _4[_6] = copy _3\n  goto bb4\nbb3:\n  _4[_6] = const c0\n  goto bb4\nbb4:\n  _9 = copy _4[_6]\n  _6 = const c3\n  _7 = len _5\n  _8 = lt(copy _6, copy _7)\n  assert move _8 == true, bounds(copy _7, copy _6) then bb5 unwind continue\nbb5:\n  _5[_6] = copy _9\n  _0 = copy _5[_6]\n  return\n";
const loop=decl+setup+"bb1:\n  switch copy _1 [0 -> bb3] else bb2\nbb2:\n  _4[_6] = copy _3\n  _1 = add(copy _1, const c4)\n  goto bb1\nbb3:\n  _0 = copy _4[_6]\n  return\n";
function fixtures(){return {join:A.lower(join,table),loop:A.lower(loop,table)}}
function check(){
 const {join:g,loop:h}=fixtures();let joins=0,loops=0,faults=0,refused=0;
 const need=(b,m)=>{if(!b)throw Error(m)};
 for(let i=0;i<256;i++)for(const a of [0,1,255])for(const v of [0,42,255]){
  const x=C.evaluate(g,[a,i,v],1000);
  if(i>=3){need(x.status==="trapped"&&x.fault===3&&x.memory.every(z=>z===0),"join bounds");faults++}
  else{const y=a===0?v:0,m=[0,0,0,y];m[i]=y;need(x.status==="halted"&&x.registers[0]===y&&x.memory.every((z,j)=>z===m[j]),"join result")}
  joins++;
 }
 for(let a=0;a<256;a++)for(const i of [0,2,3])for(const v of [0,42,255]){
  const x=C.evaluate(h,[a,i,v],5000);
  if(i>=3){need(x.status==="trapped"&&x.fault===3&&x.memory.every(z=>z===0),"loop bounds");faults++}
  else{const y=a?v:0,m=[0,0,0,0];m[i]=y;need(x.status==="halted"&&x.registers[0]===y&&x.memory.every((z,j)=>z===m[j])&&x.wraps.length===a,"loop result")}
  loops++;
 }
 const reject=body=>{let bad=false;try{A.lower(body,table)}catch(e){bad=true}need(bad,"expected refusal");refused++};
 reject(join.replace("_4[_6] = copy _3","_5[_6] = copy _3")); // foreign region
 reject(join.replace("_4[_6] = const c0","_6 = const c3")); // lost index on one predecessor
 reject(join.replace("_4[_6] = const c0","dead _4")); // lost object on one predecessor
 reject(join.replace("_4[_6] = const c0","_4 = repeat(const c0, c1)")); // new object epoch invalidates guard
 reject(loop.replace("_1 = add(copy _1, const c4)","_1 = add(copy _1, const c4)\n  _6 = const c3")); // invalid on back edge
 reject(loop.replace("_1 = add(copy _1, const c4)","dead _4")); // lifetime back edge
 reject(join.replace("bounds(copy _7, copy _6)","bounds(copy _6, copy _7)"));
 reject(join.replace("_9 = copy _4[_6]","_9 = copy _5[_6]"));
 return {joins,loops,faults,refused,joinRows:g.rows.length,loopRows:h.rows.length,memory:g.memory};
}
module.exports={fixtures,check};
if(require.main===module){
 console.log(JSON.stringify(check()));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
  fs.mkdirSync(out);const f=fixtures(),records=[];
  for(const [kind,inputs] of [["join",[[0,2,42],[1,1,255],[0,3,42]]],["loop",[[0,0,7],[1,2,255],[32,1,42],[255,2,42],[1,255,7]]]]){
   for(const input of inputs){
    const stem=path.join(out,kind+"-"+input.join("-")),w=stem+".wire",ck=stem+".ck";
    fs.writeFileSync(w,C.wire(f[kind],input));const want=C.evaluate(f[kind],input,5000);
    function run(...args){const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout)}
    run("init","widecfg",ck,w);run("resume","widecfg",ck,"5");const got=run("resume","widecfg",ck,"5000"),v=run("verify","widecfg",ck);
    for(const k of ["pc","status","fault","registers","memory","effects","wraps","stack","source_steps"])assert.deepEqual(got[k],want[k]);
    assert.equal(v.microclock,got.microclock);
    records.push({kind,input,status:got.status,fault:got.fault,steps:got.source_steps,clock:got.microclock});
   }
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report:check(),records},null,2)+"\n");
 }
}
