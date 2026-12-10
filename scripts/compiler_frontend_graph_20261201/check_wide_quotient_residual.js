// BigInt independent oracle. No alternate execution backend.
const {lower}=require("./lower_kept_cfg"),W=require("./wide_scalar_chart"),C=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
function fixture(w,signed,op){
 const ty=(signed?"Int(I":"Uint(U")+w+")",table="t0 "+ty+"\n",body="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nbb0:\n  _0 = "+op+"(copy _1, copy _2)\n  return\n";
 return lower(body,table,{wide:true});
}
function check(){
 let div=0,shift=0,bitwise=0,traps=0,casts=0,assertions=0,refused=0,maxRows=0;
 for(const w of [8,16,32,64,128])for(const signed of [false,true]){
  const cast=x=>signed?BigInt.asIntN(w,x):BigInt.asUintN(w,x);
  const min=signed?-(1n<<BigInt(w-1)):0n,max=signed?(1n<<BigInt(w-1))-1n:(1n<<BigInt(w))-1n;
  for(const op of ["div","rem","shl","shr","bitand","bitor","bitxor"]){
   const g=fixture(w,signed,op);maxRows=Math.max(maxRows,g.rows.length);
   for(const a of [0n,1n,7n,-7n,min,max].map(cast))for(const b of [0n,1n,3n,-1n,BigInt(w-1),BigInt(w),max].map(cast)){
    const d=op==="div"||op==="rem",sh=op==="shl"||op==="shr";
    const reason=d?(b===0n?op+"_zero":signed&&a===min&&b===-1n?"overflow_"+op:null):sh&&(b<0n||b>=BigInt(w))?"shift_range":null;
    const x=C.evaluate(g,W.inputs(g,[a,b]),2000000);
    if(reason){need(x.status==="trapped"&&x.fault===8&&g.sourceFaults.find(f=>f.row===x.pc)?.reason===reason,"fault class "+op);need(W.decode(x.registers,g.wordLayout[0])===0n,"fault publication");traps++}
    else{const v=op==="div"?a/b:op==="rem"?a%b:op==="shl"?a<<b:op==="shr"?a>>b:op==="bitand"?a&b:a|b;
     need(x.status==="halted"&&W.decode(x.registers,g.wordLayout[0])===cast(op==="bitxor"?a^b:v),"value "+w+" "+op+" "+a+" "+b)}
    need(W.decode(x.registers,g.wordLayout[1])===a&&W.decode(x.registers,g.wordLayout[2])===b&&x.wraps.length===0,"source mutation");
    if(d)div++;else if(sh)shift++;else bitwise++;
   }
  }
 }
 for(const [from,to] of [["Int(I8)","Uint(U16)"],["Uint(U8)","Int(I16)"],["Int(I16)","Uint(U8)"],["Uint(U16)","Int(I8)"]]){
  const table="t0 "+from+"\nt1 "+to+"\n",body="local _0: t1 return\nlocal _1: t0 arg 0\nbb0:\n  _0 = cast int_to_int(copy _1) as t1\n  return\n",g=lower(body,table,{wide:true});
  const a=g.wordLayout[1],d=g.wordLayout[0],cast=(t,x)=>t.signed?BigInt.asIntN(t.width,x):BigInt.asUintN(t.width,x);
  for(const v of [0n,1n,-1n,128n,255n,32768n].map(x=>cast(a,x))){const x=C.evaluate(g,W.inputs(g,[v]),1000);need(x.status==="halted"&&W.decode(x.registers,d)===cast(d,v),"cast");casts++}
 }
 const table="t0 Int(I8)\nt1 Bool\n",body="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t1 temp e0 value\nconst c0 = scalar 0x0: t0\nbb0:\n  _3 = eq(copy _2, const c0)\n  assert move _3 == false, rem_zero(copy _1) then bb1 unwind continue\nbb1:\n  _0 = rem(copy _1, copy _2)\n  return\n",g=lower(body,table,{wide:true});
 for(const b of [0n,3n,-3n]){const x=C.evaluate(g,W.inputs(g,[-7n,b]),10000);need(b===0n?x.status==="trapped"&&g.sourceFaults.find(f=>f.row===x.pc)?.payload?.[0]==="copy _1":x.status==="halted"&&W.decode(x.registers,g.wordLayout[0])===-1n,"assert");assertions++}
 const reject=f=>{let bad=false;try{f()}catch(e){bad=true}need(bad,"expected refusal");refused++};
 reject(()=>lower(body.replace("unwind continue","unwind cleanup"),table,{wide:true}));
 reject(()=>lower(body.replace("rem_zero(copy _1)","rem_zero(move _1)"),table,{wide:true}));
 return {div,shift,bitwise,traps,casts,assertions,refused,maxRows};
}
module.exports={check,fixture};
if(require.main===module){
 const report=check();console.log(JSON.stringify(report));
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
  function same(g,flat,state){const want=C.evaluate(g,flat,state.source_steps);
   for(const k of ["pc","registers","memory","effects","wraps","status","source_steps"])assert.deepEqual(state[k],want[k],k);
   assert.equal(state.fault??0,want.fault??0);assert.deepEqual(state.stack??[],want.stack??[]);
  }
  for(const [name,signed,op,input,reason] of [
   ["quotient",false,"div",[255n,7n],null],
   ["signed-rem",true,"rem",[-7n,3n],null],
   ["zero",false,"div",[1n,0n],"div_zero"],
   ["signed-overflow",true,"rem",[-128n,-1n],"overflow_rem"],
   ["shift",true,"shr",[-7n,2n],null],
   ["shift-range",false,"shl",[7n,8n],"shift_range"]]){
   const g=fixture(8,signed,op),flat=W.inputs(g,input),stem=path.join(out,name),w=stem+".wire",ck=stem+".ck",direct=stem+".direct.ck";
   const source=JSON.stringify(g,null,2)+"\n",bytes=C.wire(g,flat);
   fs.writeFileSync(stem+".source.json",source);fs.writeFileSync(w,bytes);
   run("init","widecfg",ck,w);same(g,flat,run("resume","widecfg",ck,"5"));
   const got=run("resume","widecfg",ck,"10000"),v=run("verify","widecfg",ck);
   same(g,flat,got);assert.equal(got.status,reason?"trapped":"halted");
   assert.equal(v.microclock,got.microclock);assert.deepEqual(v.registers,got.registers);
   const observed=g.sourceFaults.find(f=>f.row===got.pc);
   if(reason){assert.equal(got.fault,8);assert.equal(observed?.reason,reason)}
   else assert.equal(observed,undefined);
   run("init","widecfg",direct,w);run("resume","widecfg",direct,"10005");
   assert.deepEqual(fs.readFileSync(direct),fs.readFileSync(ck));
   records.push({name,input:input.map(String),status:got.status,pc:got.pc,physical_fault:got.fault??0,source_fault:observed??null,steps:got.source_steps,clock:got.microclock,source_sha256:sha(source),wire_sha256:sha(bytes),checkpoint_sha256:sha(fs.readFileSync(ck))});
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records,commands:serial,native_sha256:sha(fs.readFileSync(native))},null,2)+"\n");
 }
}
