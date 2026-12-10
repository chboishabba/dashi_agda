// Synthetic verified-coordinate-shaped fixture; never claim a new actual Blaze capture.
const A=require("./lower_kept_guarded_array"),C=require("./cfg_wire"),{link}=require("./link_kept_calls");
const table="t0 Uint(U8)\nt1 Ref(Mut, PTy(0))\n";
const head="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nlocal _3: t0 binding pat0 mut\nlocal _4: t1 binding pat1\norigin 'o0\nmentions _4 'o0\n";
const body=head+"bb0:\n  _3 = copy _1\n  live _4\n  _4 = borrow mut _3 L0 'o0\n  _4.* = copy _2\n  _0 = copy _4.*\n  dead _4\n  return\n";
function coords(linked=false){
 const rows=[["H",linked?6:5,linked?7:6,1,1,linked?1:0,linked?2:1,linked?8:7]];
 for(let i=0;i<(linked?6:5);i++)rows.push(["P",i,i,-1,0,0,"base",0,0]);
 rows.push(["P",linked?6:5,4,4,1,0,"deref",0,0],["L",0,3,"mut",0,2]);
 if(linked)rows.push(["C",0,"fn","a",0,0],["B",0,0,4,"Normal"],["B",1,4,8,"Normal"],["D",3,0]);
 else rows.push(["B",0,0,7,"Normal"]);
 return rows.map(x=>x.join("\t")).join("\n")+"\n";
}
const caller=head.replace("origin 'o0","local _5: t0 temp e0 value\norigin 'o0")+"bb0:\n  _3 = copy _1\n  live _4\n  _4 = borrow mut _3 L0 'o0\n  call fn ka<0,0>(copy _1, copy _2) -> _5 then bb1 unwind continue\nbb1:\n  _4.* = copy _5\n  _0 = copy _4.*\n  dead _4\n  return\n";
const callee="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t0 arg 1\nbb0:\n  _0 = copy _2\n  return\n";
const calleeCoords="H\t3\t3\t0\t0\t0\t1\t2\nP\t0\t0\t-1\t0\t0\tbase\t0\t0\nP\t1\t1\t-1\t0\t0\tbase\t0\t0\nP\t2\t2\t-1\t0\t0\tbase\t0\t0\nB\t0\t0\t2\tNormal\n";
const record=(itemKey,body,coordinates)=>({rung:"hf-u8",name:itemKey,itemKey,body,table,coordinates});
function fixtures(){return {local:A.lower(body,table,{checkedLoans:true,coordinates:coords()}),
 linked:link([record("a",callee,calleeCoords),record("b",caller,coords(true))],"b",{checkedLoans:true})}}
function check(){
 const need=(b,m)=>{if(!b)throw Error(m)},f=fixtures();let comparisons=0,refusals=0,guardRefusals=0,suspendedChecks=0;
 for(const g of Object.values(f)){
  need(g.loanEvents.filter(e=>e.kind==="issue").length===1&&g.loanEvents.filter(e=>e.kind==="read"||e.kind==="write").length===2,"loan evidence");
  for(const e of g.loanEvents){
   need(g.origins[e.row]===e.origin,"relocated origin");
   if(e.kind==="issue")need(g.rows[e.row].op==="constant"&&g.rows[e.row].dst===e.holder&&g.rows[e.row].literal===1,"issue token");
   if(e.kind==="read"||e.kind==="write"){
    const r=g.rows[e.row];need(r.op==="branchZero"&&r.a===e.holder&&g.rows[r.yes.target].op==="loadIndexed"&&g.rows[r.yes.target].literal===0,"dereference guard");
    const z=C.evaluate({...g,entry:e.row},[7,42],2);need(z.status==="trapped"&&z.fault===3,"zero token refusal");guardRefusals++;
   }
  }
  for(let a=0;a<256;a++)for(const b of [0,1,42,255]){
   const z=C.evaluate(g,[a,b],1000);need(z.status==="halted"&&z.registers[0]===b,"checked loan result");comparisons++;
  }
 }
 const g=f.linked,issue=g.loanEvents.find(e=>e.kind==="issue"),access=g.loanEvents.find(e=>e.kind==="write");
 for(const input of [[0,42],[7,255],[255,1]]){
  let sawSuspended=false,sawRestored=false;
  for(let k=0;k<100;k++){
   const z=C.evaluate(g,input,k);
   if(z.stack?.some(frame=>frame.saved[issue.holder]===1&&frame.saved[issue.owner]===input[0]))sawSuspended=true;
   if(z.pc===access.row&&z.status==="live_prefix"){need(z.registers[issue.holder]===1,"restored permission");sawRestored=true;}
   if(z.status!=="live_prefix")break;
  }
  need(sawSuspended&&sawRestored,"suspended token and restoration");suspendedChecks++;
 }
 function reject(b,c){let refused=false;try{A.lower(b,table,{checkedLoans:true,coordinates:c})}catch(e){refused=true}need(refused,"expected source refusal");refusals++}
 reject(body,null);
 reject(body,coords().replace("L\t0\t3\tmut","L\t0\t1\tmut"));
 reject(body,coords().replace("P\t5\t4\t4\t1\t0\tderef","P\t5\t4\t4\t1\t1\tderef"));
 reject(body.replace("borrow mut","borrow shared"),coords());
 reject(body.replace("  _4.* = copy _2","  _3 = copy _2"),coords());
 reject(body.replace("  dead _4","  dead _3"),coords());
 return {comparisons,refusals,guardRefusals,suspendedChecks,localRows:f.local.rows.length,linkedRows:f.linked.rows.length};
}
module.exports={check,fixtures};
if(require.main===module){
 const report=check();console.log(JSON.stringify(report));
 const [native,out]=process.argv.slice(2);
 if(native&&out){
  const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
  fs.mkdirSync(out);const records=[];
  const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
  function run(...args){const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});assert.equal(p.status,0,p.stderr||p.error?.message);return JSON.parse(p.stdout)}
  for(const [kind,g] of Object.entries(fixtures()))for(const input of [[0,42],[7,255],[255,1]]){
   const stem=path.join(out,kind+"-"+input.join("-")),w=stem+".wire",ck=stem+".ck",direct=stem+".direct";
   fs.writeFileSync(w,C.wire(g,input));
   run("init","widecfg",ck,w,"epochs");run("resume","widecfg",ck,"5");const z=run("resume","widecfg",ck,"1000"),v=run("verify","widecfg",ck);
   run("init","widecfg",direct,w,"epochs");run("resume","widecfg",direct,"1000");
   assert(fs.readFileSync(ck).equals(fs.readFileSync(direct)));
   const want=C.evaluate(g,input,1000);
   for(const key of ["pc","registers","memory","effects","wraps","source_steps","status","fault","stack"])assert.deepEqual(z[key],want[key]);
   assert.equal(z.microclock,v.microclock);assert.equal(z.current_generation,"0");assert.deepEqual(z.suspended_generations,[]);
   if(kind==="linked"){
    const issue=g.loanEvents.find(e=>e.kind==="issue");
    let k=0;for(;k<z.source_steps;k++){const t=C.evaluate(g,input,k);if(t.stack?.some(frame=>frame.saved[issue.holder]===1&&frame.saved[issue.owner]===input[0]))break}
    assert(k<z.source_steps);const t=run("source-point","widecfg",ck,String(k));
    assert(t.stack.some(frame=>frame.saved[issue.holder]===1));assert.equal(t.stack.length,t.suspended_generations.length);
   }
   records.push({kind,input,source_steps:z.source_steps,clock:z.microclock,wire_sha256:sha(fs.readFileSync(w)),checkpoint_sha256:sha(fs.readFileSync(ck))});
  }
  fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify({report,records},null,2)+"\n");
 }
}
