// Actual capture gate: consume the source-bound runtime log, not a
// hand-written graph or a function-name guessed relocation.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),cp=require("node:child_process"),assert=require("node:assert/strict");
const Coordinates=require("./bodyref_coordinates");
const {parse}=require("./extract_runtime_blaze"),{link}=require("./link_kept_calls"),C=require("./cfg_wire");
const [native,capture,out]=process.argv.slice(2);assert(native&&capture&&out);
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const checked=cp.spawnSync("sha256sum",["--check","--strict","SHA256SUMS"],{cwd:capture,encoding:"utf8",timeout:90000});
assert.equal(checked.status,0,checked.stderr);
assert.equal(fs.readFileSync(path.join(capture,"export-hook-sha256"),"utf8").trim(),
 sha(fs.readFileSync(path.join(__dirname,"blaze_kept_export_runtime.rs.inc"))));
assert.match(fs.readFileSync(path.join(capture,"instrumented-oracle-blob"),"utf8").trim(),/^[a-f0-9]{40}$/);
const source=fs.readFileSync(path.join(capture,"fixture.rs"));
const profiles=[
 {name:"identity",file:"linked_calls.rs",arity:1,want:([x])=>x},
 {name:"branch",file:"linked_calls_branch.rs",arity:1,want:([x])=>x===0?42:x},
 {name:"pair",file:"linked_calls_pair.rs",arity:2,want:([a,b])=>b||a},
 {name:"frame",file:"linked_memory.rs",arity:2,owned:true,functions:1,sites:2,want:([a,b])=>a===0?b:b===0?0:a},
 {name:"frame-loan",file:"linked_memory_loan.rs",arity:2,owned:true,loan:true,functions:2,sites:3,want:([a,b])=>a===0?b:b===0?0:a}
].filter(p=>source.equals(fs.readFileSync(path.join(__dirname,"fixtures",p.file))));
assert.equal(profiles.length,1,"unknown exact linked fixture");const profile=profiles[0];
const log=fs.readFileSync(path.join(capture,"test.log"),"utf8");
assert.equal(fs.readFileSync(path.join(capture,"exit-status"),"utf8").trim(),"0");
const parsed=parse(log,source,{requireKeys:true,requireTables:true});
const records=parsed.records.filter(x=>x.rung==="hf-u8").map(x=>({rung:x.rung,name:x.name,itemKey:x.itemKey,body:x.text.toString("utf8"),table:x.table.toString("utf8"),coordinates:x.coordinates.toString("utf8")}));
const roots=records.filter(x=>x.name.split("::").at(-1)==="hf_linked");assert.equal(roots.length,1);
const g=link(records,roots[0].itemKey,{checkedLoans:!!profile.loan});
for(const f of g.functions){const raw=parsed.records.find(x=>x.rung==="hf-u8"&&x.itemKey===f.key);Coordinates.crossCheck(Coordinates.parse(raw.coordinates.toString("utf8")),raw.text.toString("utf8"));}assert.equal(g.functions.length,profile.functions??3);
assert.equal(g.rows.filter(x=>x.op==="call"||x.op==="callLocal").length,profile.sites??4);
if(profile.owned){assert.equal(g.ownedMemory,1);assert.equal(g.mailbox,1);assert(g.rows.some(x=>x.op==="callLocal"));}
if(profile.loan){assert(records.some(x=>x.itemKey===g.root&&/borrow mut /.test(x.body)));assert(g.loanEvents.some(e=>e.kind==="issue")&&g.loanEvents.some(e=>e.kind==="write"));}
assert.equal(g.args,profile.arity);
if(profile.name!=="identity")assert(g.rows.some(r=>r.op==="branchZero"),"actual branch absent");
fs.mkdirSync(out);fs.writeFileSync(path.join(out,"linked.json"),JSON.stringify(g,null,2)+"\n");
let calls=0;function invoke(args){
 const x=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 fs.writeFileSync(path.join(out,"cmd-"+calls+++".json"),JSON.stringify({args,status:x.status,signal:x.signal,stdout:x.stdout,stderr:x.stderr,error:x.error?.message},null,2)+"\n");
 assert.equal(x.status,0,x.stderr||x.error?.message);return JSON.parse(x.stdout);
}
const checks=[];
const inputs=profile.arity===1?[0,1,2,7,42,127,128,255].map(x=>[x]):[[0,0],[0,42],[42,0],[7,42],[42,7],[127,128],[128,127],[255,1]];
for(const input of inputs){
 const stem=input.join("-"),w=path.join(out,stem+".wire"),ck=path.join(out,stem+".ck");
 fs.writeFileSync(w,C.wire(g,input));
 const expected=C.evaluate(g,input,1000);assert.equal(expected.status,"halted");assert.equal(expected.registers[0],profile.want(input));
 const eq=(actual,want)=>assert.deepEqual(C.sourceObservation(actual,true),C.sourceObservation(want));
 eq(invoke(["init","widecfg",ck,w,...(profile.loan?["epochs"]:[])]),C.evaluate(g,input,0));
 const prefixBudget=profile.loan?12:1,prefix=C.evaluate(g,input,prefixBudget);
 const first=invoke(["resume","widecfg",ck,String(prefixBudget)]);eq(first,prefix);
 const firstVerify=invoke(["verify","widecfg",ck]);eq(firstVerify,prefix);assert.equal(firstVerify.microclock,first.microclock);
 const result=invoke(["resume","widecfg",ck,"1000"]),verified=invoke(["verify","widecfg",ck]);
 eq(result,expected);eq(verified,expected);
 assert.equal(result.fault,0);assert.deepEqual(result.stack,[]);assert(result.memory.slice(g.ownedMemory).every(x=>x===0),"ABI mailbox not cleared");
 if(profile.owned)assert.equal(result.memory[0],profile.loan?0:input[0],"caller region restored");assert.equal(result.microclock,verified.microclock);assert(BigInt(result.microclock)>0n);
 for(const key of ["pc","registers","memory","effects","wraps","source_steps","status","fault","stack"])assert.deepEqual(verified[key],result[key]);
 eq(invoke(["source-point","widecfg",ck,String(first.source_steps)]),prefix);
 eq(invoke(["source-point","widecfg",ck,String(result.source_steps)]),expected);
 const point=invoke(["point","widecfg",ck,String(result.microclock)]);
 assert.equal(point.pc,result.pc);assert.equal(point.microclock,result.microclock);
 assert.deepEqual(C.valuationWords(point,g),{registers:expected.registers,memory:expected.memory});
 if(profile.loan){assert.equal(result.current_generation,"0");assert.deepEqual(result.suspended_generations,[]);assert.equal(verified.next_generation,result.next_generation);const direct=ck+".direct";invoke(["init","widecfg",direct,w,"epochs"]);invoke(["resume","widecfg",direct,"1000"]);assert(fs.readFileSync(direct).equals(fs.readFileSync(ck)),"epoch restart mismatch");}
 checks.push({input,result:result.registers[0],source_steps:result.source_steps,microclock:result.microclock,verified_source_prefix:first.source_steps,wire_sha256:sha(fs.readFileSync(w)),checkpoint_sha256:sha(fs.readFileSync(ck))});
}
const receipt={schema:"hf-blaze-linked-calls-v1",profile:profile.name,checked_loans:!!profile.loan,fixture_sha256:sha(source),capture_sha256:sha(log),root:g.root,functions:g.functions,rows:g.rows.length,linked_sha256:sha(fs.readFileSync(path.join(out,"linked.json"))),body_records:g.functions.map(f=>{const raw=parsed.records.find(x=>x.itemKey===f.key&&x.rung==="hf-u8");return {key:f.key,kept_sha256:sha(raw.record),body_sha256:sha(raw.text),types_sha256:sha(raw.table),coordinates_sha256:sha(raw.coordinates)}}),checks,calls,accepted:true};
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
