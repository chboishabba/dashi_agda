// Actual new capture admission. Ignore legacy nonoverflow projection;
// consume the verified kept body text and portable table instead.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process"),assert=require("node:assert/strict");
const Coordinates=require("./bodyref_coordinates");
const {parse}=require("./extract_runtime_blaze"),S=require("./lower_kept_cfg"),A=require("./lower_kept_guarded_array"),C=require("./cfg_wire"),W=require("./wide_scalar_chart");
const [native,capture,out]=process.argv.slice(2);assert(native&&capture&&out);
const hash=b=>crypto.createHash("sha256").update(b).digest("hex");
const checked=cp.spawnSync("sha256sum",["--check","--strict","SHA256SUMS"],{cwd:capture,encoding:"utf8",timeout:90000});assert.equal(checked.status,0,checked.stderr);
assert.equal(fs.readFileSync(path.join(capture,"exit-status"),"utf8").trim(),"0");
assert.equal(fs.readFileSync(path.join(capture,"export-hook-sha256"),"utf8").trim(),hash(fs.readFileSync(path.join(__dirname,"blaze_kept_export_runtime.rs.inc"))));
assert.match(fs.readFileSync(path.join(capture,"instrumented-oracle-blob"),"utf8").trim(),/^[a-f0-9]{40}$/);
const source=fs.readFileSync(path.join(capture,"fixture.rs")),log=fs.readFileSync(path.join(capture,"test.log"),"utf8");
const profiles=[
 {file:"arithmetic.rs",fn:"hf_add",scalar:true},
 {file:"wide_arithmetic.rs",fn:"hf_wide_add",wide:true},
 {file:"memory_array.rs",fn:"hf_memory_array",scalar:false},
 {file:"dynamic_array.rs",fn:"hf_indexed",scalar:false,dynamic:true},
 {file:"memory_join.rs",fn:"hf_memory_join",join:true},
 {file:"local_loan.rs",fn:"hf_local_loan",loan:true}
].filter(p=>source.equals(fs.readFileSync(path.join(__dirname,"fixtures",p.file))));assert.equal(profiles.length,1);
const profile=profiles[0],parsed=parse(log,source,{requireKeys:true,requireTables:true});
const bodies=parsed.records.filter(x=>x.rung==="hf-u8"&&x.name.split("::").at(-1)===profile.fn);assert.equal(bodies.length,1);
const record=bodies[0],body=record.text.toString("utf8"),table=record.table.toString("utf8");
Coordinates.crossCheck(Coordinates.parse(record.coordinates.toString("utf8")),body);
const g=profile.wide?S.lower(body,table,{wide:true}):profile.scalar?S.lower(body,table,{guarded:true}):A.lower(body,table,{checkedLoans:!!profile.loan,coordinates:record.coordinates.toString("utf8")});
assert.equal(g.args,profile.wide?32:profile.join?3:2);
if(profile.wide)assert(g.sourceIntervals.some(r=>r.operation==="checkedAddWide"),"missing checked wide operation");
else if(profile.loan){assert.match(body,/borrow mut /);assert.match(body,/\.\* = /);assert.match(body,/dead _/);assert(g.loanEvents.some(e=>e.kind==="issue")&&g.loanEvents.some(e=>e.kind==="write"))}
else assert(g.rows.some(r=>r.op===(profile.dynamic||profile.join?"storeIndexed":"checkedAdd")),"guarded operation absent");
if(profile.join)assert(g.rows.some(r=>r.op==="branchZero")&&g.memory===4,"joined object geometry absent");
fs.mkdirSync(out);fs.writeFileSync(path.join(out,"lowered.json"),JSON.stringify(g,null,2)+"\n");
const inputs=profile.wide?[[0,0],[255,1],[65535,0],[65535,1],[32768,32768]]:profile.join?[[0,0,7],[1,2,255],[0,2,42],[0,3,42],[255,255,1]]:profile.loan?[[0,0],[1,42],[255,0],[0,255]]:profile.dynamic?[[0,7],[1,42],[2,255],[3,42],[255,1]]:[[0,0],[42,7],[127,128],[255,0],[255,1],[128,128],[255,255]];
const checks=[];let commands=0;
function run(...args){const p=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 fs.writeFileSync(path.join(out,"cmd-"+commands+++".json"),JSON.stringify({args,status:p.status,signal:p.signal,stdout:p.stdout,stderr:p.stderr},null,2)+"\n");
 assert.equal(p.status,0,p.stderr);return JSON.parse(p.stdout)}
for(const x of inputs){
 const [a,b,c]=x,expectedFault=profile.join?(b>=3?3:0):profile.loan?0:profile.dynamic?(a>=3?3:0):(a+b>(profile.wide?65535:255)?8:0),expectedValue=profile.join?(a===0?c:0):profile.loan||profile.dynamic?b:a+b;
 const flat=profile.wide?W.inputs(g,x.map(BigInt)):x;
 const want=C.evaluate(g,flat,1000);assert.equal(want.status,expectedFault?"trapped":"halted");assert.equal(want.fault??0,expectedFault);
 if(!expectedFault){if(profile.wide)assert.equal(W.decode(want.registers,g.wordLayout[0]),BigInt(expectedValue));else assert.equal(want.registers[0],expectedValue);}
 if(profile.join){const m=[0,0,0,0];if(!expectedFault){m[b]=expectedValue;m[3]=expectedValue}assert.deepEqual(want.memory,m)}
 else if(profile.loan)assert.deepEqual(want.memory,[]);
 else if(profile.dynamic){const m=[0,0,0];if(!expectedFault)m[a]=b;assert.deepEqual(want.memory,m)}
 else if(!profile.scalar&&!profile.wide)assert.deepEqual(want.memory,[expectedFault?a:a+b]);
 const stem=path.join(out,x.join("-")),w=stem+".wire",ck=stem+".ck";fs.writeFileSync(w,C.wire(g,flat));
 const init=run("init","widecfg",ck,w,...(profile.loan?["epochs"]:[]));
 const eq=(actual,expected)=>assert.deepEqual(C.sourceObservation(actual,true),C.sourceObservation(expected));
 eq(init,C.evaluate(g,flat,0));
 const first=run("resume","widecfg",ck,"5"),prefix=C.evaluate(g,flat,5);
 eq(first,prefix);const firstVerify=run("verify","widecfg",ck);eq(firstVerify,prefix);assert.equal(firstVerify.microclock,first.microclock);
 const got=run("resume","widecfg",ck,"1000"),v=run("verify","widecfg",ck);
 eq(got,want);eq(v,want);assert.equal(got.microclock,v.microclock);
 eq(run("source-point","widecfg",ck,String(first.source_steps)),prefix);
 eq(run("source-point","widecfg",ck,String(got.source_steps)),want);
 const point=run("point","widecfg",ck,String(got.microclock));
 assert.equal(point.microclock,got.microclock);
 assert.deepEqual(C.valuationWords(point,g),{registers:want.registers,memory:want.memory});
 // A trap lives at a generated literal control port; sourcePoint maps it
 // back to the original instruction. Do not equate these two PC charts.
 if(expectedFault){assert(point.pc>=g.rows.length);assert(got.pc<g.rows.length);}
 else assert.equal(point.pc,got.pc);
 if(profile.loan){assert.equal(got.current_generation,"0");assert.deepEqual(got.suspended_generations,[]);const direct=ck+".direct";run("init","widecfg",direct,w,"epochs");run("resume","widecfg",direct,"1000");assert(fs.readFileSync(direct).equals(fs.readFileSync(ck)),"epoch restart mismatch");}
 checks.push({input:x,status:got.status,fault:got.fault,steps:got.source_steps,clock:got.microclock,source_pc:got.pc,valuation_pc:point.pc,verified_source_prefix:first.source_steps,wire_sha256:hash(fs.readFileSync(w))});
}
const receipt={schema:"hf-blaze-guarded-capture-v1",profile:profile.file,checked_loans:!!profile.loan,lowered_sha256:hash(fs.readFileSync(path.join(out,"lowered.json"))),source_sha256:hash(source),capture_sha256:hash(log),itemKey:record.itemKey,body_sha256:hash(record.text),table_sha256:hash(record.table),coordinates_sha256:hash(record.coordinates),checks,commands,accepted:true};
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
