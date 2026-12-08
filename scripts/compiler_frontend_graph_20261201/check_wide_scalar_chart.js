// General-width Kept lowering; synthetic printed-body acceptance,
// then selected exact wires in the existing aggregate native executable.
const {lower}=require("./lower_kept_cfg"),W=require("./wide_scalar_chart"),C=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
function fixture(width,signed,op,checked){
 const ty=(signed?"Int(I":"Uint(U")+width+")";
 const table="t0 "+ty+"\nt1 Bool\nt2 Tuple(List { start: 0, len: 2 })\nl0 PTy(0)\nl1 PTy(1)\n";
 const head="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\n";
 const body=checked?head+"local _3: t2 temp e0 value\nbb0:\n  _3 = checked "+op+"(copy _1, copy _2)\n  assert copy _3.1:t1 == false, overflow_"+op+"(copy _1, copy _2) then bb1 unwind continue\nbb1:\n  _0 = copy _3.0:t0\n  return\n":
 head+"bb0:\n  _0 = "+op+"(copy _1, copy _2)\n  return\n";
 return {body,table,g:lower(body,table,{wide:true})};
}
function check(){
 let cases=0,traps=0,accepted=0,refused=0,extra=0;
 for(const width of [8,16,32,64,128])for(const signed of [false,true])for(const op of ["add","sub"])for(const checked of [false,true]){
  const {g}=fixture(width,signed,op,checked);
  const cast=signed?x=>BigInt.asIntN(width,x):x=>BigInt.asUintN(width,x);
  const values=[0n,1n,2n,(1n<<BigInt(width))-1n,1n<<BigInt(width-1),(1n<<BigInt(width-1))-1n,42n].map(cast);
  const min=signed?-(1n<<BigInt(width-1)):0n,max=signed?(1n<<BigInt(width-1))-1n:(1n<<BigInt(width))-1n;
  for(const a of values)for(const b of values){
   const s=C.evaluate(g,W.inputs(g,[a,b]),10000),value=op==="add"?a+b:a-b,fail=checked&&(value<min||value>max);
   if(fail){
    need(s.status==="trapped"&&s.fault===8,"wide trap");
    need(W.decode(s.registers,g.wordLayout[0])===0n&&W.decode(s.registers,g.wordLayout[3])===0n,"fault published value");traps++;
   }else{need(s.status==="halted"&&W.decode(s.registers,g.wordLayout[0])===cast(value),"wide value");accepted++}
   need(W.decode(s.registers,g.wordLayout[1])===a&&W.decode(s.registers,g.wordLayout[2])===b,"source mutation");cases++;
  }
 }
 const simple="local _0: t0 return\nlocal _1: t0 arg 0\nbb0:\n  _0 = copy _1\n  return\n";
 const reject=fn=>{let bad=false;try{fn()}catch(_){bad=true}need(bad,"expected refusal");refused++};
 reject(()=>lower(simple,"t0 Uint(Usize)\n",{wide:true}));
 need(lower(simple,"t0 Uint(U16)\n",{wide:true,linked:true}).returns.length===1,"wide linked return metadata");extra++;
 reject(()=>lower(simple,"t0 Uint(U16)\n",{wide:true,guarded:true}));
 reject(()=>lower(simple,"t0 Float(F64)\n",{wide:true}));
 reject(()=>lower(simple.replace("copy _1","copy _0"),"t0 Uint(U16)\n",{wide:true}));
 const u16=fixture(16,false,"add",true);
 reject(()=>lower(u16.body.replace("overflow_add(copy _1, copy _2)","overflow_add(copy _2, copy _1)"),u16.table,{wide:true}));
 reject(()=>lower(u16.body.replace("copy _3.0:t0","copy _3"),u16.table,{wide:true}));
 reject(()=>W.inputs(u16.g,[65536n,0n]));reject(()=>W.inputs(u16.g,[-1n,0n]));
 for(const pointerBits of [32,64])for(const signed of [false,true]){
  const g=lower(simple,"t0 "+(signed?"Int(Isize)":"Uint(Usize)")+"\n",{wide:true,pointerBits});
  const v=signed?-(1n<<BigInt(pointerBits-1)):(1n<<BigInt(pointerBits))-1n;
  const s=C.evaluate(g,W.inputs(g,[v]),10000);
  need(s.status==="halted"&&W.decode(s.registers,g.wordLayout[0])===v,"pointer width");extra++;
 }
 const alias="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nconst c0 = scalar 0x100: t0\nbb0:\n  _1 = add(copy _1, const c0)\n  switch copy _1 [0 -> bb1] else bb2\nbb1:\n  _0 = copy _2\n  return\nbb2:\n  _1 = sub(copy _1, copy _1)\n  _0 = copy _1\n  return\n";
 const g=lower(alias,"t0 Uint(U16)\n",{wide:true});
 for(const a of [0n,1n,255n,65280n,65535n]){
  const s=C.evaluate(g,W.inputs(g,[a,42n]),10000);
  need(s.status==="halted"&&W.decode(s.registers,g.wordLayout[0])===(a===65280n?42n:0n),"alias/branch/constant");extra++;
 }
 return {cases,traps,accepted,extra,refused};
}
module.exports={fixture,check};
if(require.main===module){
 const report=check();console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
  fs.mkdirSync(out);let serial=0;const records=[];
  function run(...args){
   const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
   fs.writeFileSync(path.join(out,"command-"+serial++ +".json"),JSON.stringify({args,status:p.status,signal:p.signal,stdout:p.stdout,stderr:p.stderr},null,2)+"\n");
   assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout);
  }
  for(const [width,signed,op,checked,input] of [[16,false,"add",false,[255n,1n]],[16,false,"add",true,[65535n,1n]],[16,true,"sub",true,[-32768n,1n]],[16,true,"sub",true,[5n,7n]]]){
   const {g}=fixture(width,signed,op,checked),flat=W.inputs(g,input),stem=path.join(out,"case-"+records.length),w=stem+".wire",ck=stem+".ck";
   fs.writeFileSync(w,C.wire(g,flat));run("init","widecfg",ck,w);
   const part=run("resume","widecfg",ck,"40");
   const wantPart=C.evaluate(g,flat,part.source_steps);assert.deepEqual(part.registers,wantPart.registers);
   const got=run("resume","widecfg",ck,"10000"),v=run("verify","widecfg",ck),want=C.evaluate(g,flat,10000);
   for(const k of ["pc","registers","memory","effects","wraps","status","source_steps"])assert.deepEqual(got[k],want[k]);
   assert.equal(got.fault??0,want.fault??0);assert.equal(v.microclock,got.microclock);assert.deepEqual(v.registers,got.registers);
   const direct=stem+".direct.ck";run("init","widecfg",direct,w);run("resume","widecfg",direct,"10000");assert.deepEqual(fs.readFileSync(direct),fs.readFileSync(ck));
   records.push({width,signed,op,checked,input:input.map(String),status:got.status,fault:got.fault??0,steps:got.source_steps,clock:got.microclock});
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records,commands:serial},null,2)+"\n");
 }
}
