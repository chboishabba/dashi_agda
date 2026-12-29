// Exact retained master capture plus synthetic dynamic index and checked
// scalar readouts. Actual NEW Blaze compiler execution remains separate.
const C=require("./cfg_wire"),A=require("./lower_kept_guarded_array"),S=require("./lower_kept_cfg");
function fixtures(body,table){
 const dynamicTable="t0 Uint(U8)\nt1 Uint(Usize)\nt2 ConstValue { ty: PTy(1), bits: 3 }\nt3 Array(PTy(0), PTy(2))\nt4 Bool\n";
 const dynamicBody="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t3 binding pat0 mut\nlocal _4: t1 temp e0 value\nlocal _5: t1 temp e1 value\nlocal _6: t4 temp e2 value\nconst c0 = scalar 0x0: t0\nconst c1 = scalar 0x3: t1\nbb0:\n  _3 = repeat(const c0, c1)\n  _4 = cast int_to_int(copy _1) as t1\n  _5 = len _3\n  _6 = lt(copy _4, copy _5)\n  assert move _6 == true, bounds(copy _5, copy _4) then bb1 unwind continue\nbb1:\n  _3[_4] = copy _2\n  _0 = copy _3[_4]\n  return\n";
 const scalarTable="t0 Uint(U8)\n",scalarBody="types t1 l0\ntylists t0 t1\nty t1 = bool\nty t2 = tuple <0,2>\nlocal _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t2 temp e0 value\nbb0:\n  _3 = checked add(copy _1, copy _2)\n  assert copy _3.1:t1 == false, overflow_add(copy _1, copy _2) then bb1 unwind continue\nbb1:\n  _0 = copy _3.0:t0\n  return\n";
 return {body,table,dynamicBody,dynamicTable,scalarBody,scalarTable,retained:A.lower(body,table),dynamic:A.lower(dynamicBody,dynamicTable),scalar:S.lower(scalarBody,scalarTable,{guarded:true})};
}
function check(body,table){
 const f=fixtures(body,table),need=(b,m)=>{if(!b)throw Error(m)};let sums=0,overflows=0,scalar=0,indexed=0,bounds=0,refused=0;
 for(let a=0;a<256;a++)for(let b=0;b<256;b++){
  const q=C.evaluate(f.retained,[a,b],1000),z=C.evaluate(f.scalar,[a,b],1000);
  if(a+b<=255){need(q.status==="halted"&&q.registers[0]===a+b&&q.memory[0]===a+b,"retained sum");need(z.status==="halted"&&z.registers[0]===a+b,"scalar sum");sums++}
  else {need(q.status==="trapped"&&q.fault===8&&q.memory[0]===a&&!q.wraps.length,"retained overflow");need(z.status==="trapped"&&z.fault===8&&!z.wraps.length,"scalar overflow");overflows++}scalar++;
 }
 for(let i=0;i<256;i++)for(let v=0;v<256;v++){
  const q=C.evaluate(f.dynamic,[i,v],1000);
  if(i<3){const m=[0,0,0];m[i]=v;need(q.status==="halted"&&q.registers[0]===v&&q.memory.every((x,j)=>x===m[j]),"indexed result");indexed++}
  else{need(q.status==="trapped"&&q.fault===3&&q.memory.every(x=>x===0),"bounds fault");bounds++}
 }
 function reject(fn){let refusedHere=false;try{fn()}catch(_){refusedHere=true}need(refusedHere,"expected refusal");refused++}
 reject(()=>A.lower(body.replace("bounds(copy _6, copy _5)","bounds(copy _5, copy _6)"),table));
 reject(()=>A.lower(body.replace("overflow_add(copy _3[_10], copy _2)","overflow_add(copy _3[_10], copy _1)"),table));
 reject(()=>A.lower(body.replace("_3 = repeat(const c1, c0)","_3 = repeat(const c1, c2)"),table));
 reject(()=>A.lower(body.replace("tylists t0 t5","tylists t0 t0"),table));
 reject(()=>A.lower(f.dynamicBody.replace("_3[_4] = copy _2","_4 = const c0\n  _3[_4] = copy _2"),f.dynamicTable));
 reject(()=>A.lower(f.dynamicBody.replace("cast int_to_int(copy _1)","cast transmute(copy _1)"),f.dynamicTable));
 reject(()=>A.lower(f.dynamicBody.replace("then bb1","then bb0"),f.dynamicTable));
 reject(()=>S.lower(f.scalarBody.replace("overflow_add(copy _1, copy _2)","overflow_add(copy _2, copy _1)"),f.scalarTable,{guarded:true}));
 reject(()=>S.lower(f.scalarBody.replace("tylists t0 t1","tylists t0 t0"),f.scalarTable,{guarded:true}));
 reject(()=>S.lower(f.scalarBody.replace("  assert copy","  live _3\n  assert copy"),f.scalarTable,{guarded:true}));
 return {sums,overflows,scalar,indexed,bounds,refused,retainedRows:f.retained.rows.length,scope:"previously captured Blaze array readout, synthetic dynamic and scalar readouts; independent lowered JS reference"};
}
module.exports={check,fixtures};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process"),assert=require("node:assert/strict");
 const root=path.join(__dirname,"fixtures","retained_guarded_array");
 function source(name,hash){const b=fs.readFileSync(path.join(root,name));const sha=crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");assert.equal(sha,hash);return b.toString("utf8")}
 const body=source("body.txt","cda060a699a1c889542175a6134831cc29fa5947"),table=source("types.txt","c7800b280addaed4e8858a78040ffc6142f9042a");
 const report=check(body,table);console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  fs.mkdirSync(out);const f=fixtures(body,table),records=[];
  for(const [kind,inputs] of [["retained",[[42,7],[127,128],[255,1],[128,128],[0,0],[255,255]]],["dynamic",[[0,7],[2,255],[3,42],[255,1]]],["scalar",[[127,128],[255,1]]]]){
   for(const x of inputs){
    const stem=path.join(out,kind+"-"+x.join("-")),w=stem+".wire",ck=stem+".ck";
    fs.writeFileSync(w,C.wire(f[kind],x));const want=C.evaluate(f[kind],x,1000);
    function run(...args){const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000});assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout)}
    run("init","widecfg",ck,w);run("resume","widecfg",ck,"5");const got=run("resume","widecfg",ck,"1000"),v=run("verify","widecfg",ck);
    for(const k of ["pc","status","fault","registers","memory","effects","wraps","stack","source_steps"])assert.deepEqual(got[k],want[k]);
    assert.equal(v.microclock,got.microclock);assert.equal(run("source-point","widecfg",ck,String(got.source_steps)).status,got.status);
    records.push({kind,input:x,status:got.status,fault:got.fault,steps:got.source_steps,clock:got.microclock});
   }
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records},null,2)+"\n");
 }
}
