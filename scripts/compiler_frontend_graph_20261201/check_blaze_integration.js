// Actual captured Blaze fixture bodies -> typed CFG -> native checkpoint.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const C=require("./cfg_wire"),L=require("./lower_kept_cfg"),F=require("./frontend");
const [typed,hf,records,out]=process.argv.slice(2);assert(typed&&hf&&records&&out);fs.mkdirSync(out);
const m=JSON.parse(fs.readFileSync(path.join(records,"manifest.json"),"utf8"));
assert.equal(m.schema,"hf-blaze-kept-v1");assert.equal(m.source_blob,"a14f976814a6226ccea6475b91c1468d6374d732");
const fixtures={
 hf_identity:{inputs:[[0],[1],[42],[255]],want:([a])=>a},
 hf_literal:{inputs:[[]],want:()=>42},
 hf_branch:{inputs:[[0,255],[1,42],[255,0]],want:([a,b])=>a===0?b:a},
 hf_loop:{inputs:[[0],[1],[255]],want:()=>0},
 hf_memory_array:{inputs:[[0,0],[1,2],[42,7],[127,128]],want:([a,b])=>(a+b)&255}
};
const receipt={schema:"hf-blaze-integration-v1",upstream:m.source_blob,rows:[],missing:[],execution_scope:"capability-indexed control capture",common_checks:0,wide_only_checks:0};
let serial=0;
// Detect recurrence in the actual lowered CFG, not the fixture name.
// Kahn elimination is independent of runtime execution and bounds.
function hasCycle(g){
 const edges=g.rows.map(r=>r.op==="halt"?[]:r.op==="branchZero"?[r.yes.target,r.no.target]:[r.yes.target]);
 const degree=edges.map(()=>0);for(const es of edges)for(const v of es)degree[v]++;
 const queue=[];degree.forEach((d,i)=>{if(!d)queue.push(i)});
 for(let i=0;i<queue.length;i++)for(const v of edges[queue[i]])if(--degree[v]===0)queue.push(v);
 return queue.length!==edges.length;
}
function call(binary,...args){
 const r=cp.spawnSync(binary,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 fs.writeFileSync(path.join(out,"cmd-"+serial+++".json"),JSON.stringify({args,status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr,error:r.error?.message},null,2)+"\n");
 assert.equal(r.status,0,r.stderr||r.error?.message);return JSON.parse(r.stdout);
}
function programWire(g){
 const lines=[g.registers,g.memory,g.args,g.entry,g.rows.length];
 const edge=e=>[e.target,e.phi.length,...e.phi.flat()].join(" ");
 for(const r of g.rows)lines.push([r.op,r.dst,r.a,r.b,r.literal,edge(r.yes),edge(r.no)].join(" "));
 return lines.join("\n")+"\n";
}
// The direct text driver admits only this original entry-zero opcode set.
// The aggregate cfg checkpoint uses the same literal rule compiler; widecfg
// admits the extended stack/guard operations with its own checked history.
const commonOps=new Set(["constant","add","load","store","jump","branchZero","emit","halt"]);
function capability(g){
 const extended=[...new Set(g.rows.map(r=>r.op).filter(op=>!commonOps.has(op)))].sort();
 return {common:g.entry===0&&extended.length===0,extended,entry:g.entry};
}
function sourceProjection(native,js){
 if(Object.hasOwn(native,"fault")&&!Object.hasOwn(js,"fault"))assert.equal(native.fault,0);
 if(Object.hasOwn(native,"stack")&&!Object.hasOwn(js,"stack"))assert.deepEqual(native.stack,[]);
 for(const k of Object.keys(js)){
  // Wide native serializes a suspended resume edge as target/phi rather
  // than the JS reference's nested resume object. Keep every field.
  const value=k==="stack"?native.stack.map(f=>({
    resume:{target:f.target,phi:f.phi},dst:f.dst,saved:f.saved,
    ...(Object.hasOwn(f,"saved_memory")?{saved_memory:f.saved_memory}:{})
  })):native[k];
  assert.deepEqual(value,js[k],k);
 }
}
function checkpointRun(kind,g,input,stem,js){
 const wire=stem+".bin",ck=stem+".ck";
 fs.writeFileSync(wire,C.wire(g,input));
 const init=call(hf,"init",kind,ck,wire);
 sourceProjection(init,C.evaluate(g,input,0));
 const first=call(hf,"resume",kind,ck,"1");
 sourceProjection(first,C.evaluate(g,input,1));
 const prefix=call(hf,"verify",kind,ck);
 sourceProjection(prefix,C.evaluate(g,input,1));
 assert.equal(prefix.microclock,first.microclock);
 const prefixPoint=call(hf,"point",kind,ck,String(first.microclock));
 assert.equal(prefixPoint.pc,first.pc);
 assert.equal(String(prefixPoint.microclock),String(first.microclock));
 sourceProjection(call(hf,"source-point",kind,ck,String(first.source_steps)),C.evaluate(g,input,1));
 const end=call(hf,"resume",kind,ck,"1000");
 sourceProjection(end,js);
 const final=call(hf,"verify",kind,ck);
 sourceProjection(final,js);
 assert.equal(final.microclock,end.microclock);
 const point=call(hf,"point",kind,ck,String(end.microclock));
 assert.equal(point.pc,end.pc);
 assert.equal(String(point.microclock),String(end.microclock));
 sourceProjection(call(hf,"source-point",kind,ck,String(end.source_steps)),js);
 // Retain a historical prefix coordinate, not only the final endpoint.
 const reopened=call(hf,"point",kind,ck,String(first.microclock));
 assert.deepEqual(reopened,prefixPoint);
 sourceProjection(call(hf,"source-point",kind,ck,String(first.source_steps)),C.evaluate(g,input,1));
 const replay=call(hf,"resume",kind,ck,"1");
 sourceProjection(replay,js);
 assert.equal(replay.microclock,end.microclock);
 return {first,end,wire_sha256:crypto.createHash("sha256").update(fs.readFileSync(wire)).digest("hex"),
  checkpoint_sha256:crypto.createHash("sha256").update(fs.readFileSync(ck)).digest("hex")};
}
for(const entry of m.records){
 assert(/^\d{4}$/.test(entry.id));
 const dir=path.join(records,entry.id);
 for(const [name,hash] of Object.entries(entry.hashes)){
  assert(/^(kept\.bin|body\.txt|types\.txt|projection\.txt|graph\.json|graph\.bin|cfg\.json)$/.test(name));
  assert.equal(crypto.createHash("sha256").update(fs.readFileSync(path.join(dir,name))).digest("hex"),hash);
 }
 if(entry.rung!=="hf-u8")continue;
 const name=entry.function.split("::").at(-1);if(!Object.hasOwn(fixtures,name))continue;
 const spec=fixtures[name],row={name,id:entry.id,status:"pending",checks:[]};
 receipt.rows.push(row);
 try{
  const g=entry.projection==="cfg" ? C.validate(JSON.parse(fs.readFileSync(path.join(dir,"cfg.json"),"utf8"))) : L.lower(fs.readFileSync(path.join(dir,"body.txt"),"utf8"),fs.readFileSync(path.join(dir,"types.txt"),"utf8"));
  if(name==="hf_branch")assert(g.rows.some(r=>r.op==="branchZero"),"actual branch absent");
  if(name==="hf_loop")assert(hasCycle(g),"actual recurrent CFG absent");
  fs.writeFileSync(path.join(out,entry.id+"-cfg.json"),JSON.stringify(g,null,2)+"\n");
  const cap=capability(g);row.capability=cap;row.capture_hashes=entry.hashes;
  const program=path.join(out,entry.id+"-cfg.program");
  if(cap.common)fs.writeFileSync(program,programWire(g));
  for(let i=0;i<spec.inputs.length;i++){
   const input=spec.inputs[i],stem=path.join(out,entry.id+"-"+i),want=spec.want(input),js=C.evaluate(g,input,1000);
   assert.equal(js.status,"halted");assert.equal(js.registers[0],want);
   const checkpoint=checkpointRun(cap.common?"cfg":"widecfg",g,input,stem,js),end=checkpoint.end;
   assert.equal(end.status,"halted");assert.equal(end.registers[0],want);
   let direct=null;
   if(cap.common){
    const first=call(typed,program,"1",...input.map(String));
    assert(first.verified);sourceProjection(first,C.evaluate(g,input,1));
    assert.equal(String(first.microclock),String(checkpoint.first.microclock));
    direct=call(typed,program,"1000",...input.map(String));
    assert(direct.verified);sourceProjection(direct,js);
    assert.equal(String(direct.microclock),String(end.microclock));
    assert.equal(direct.source_observation_verified,true);assert.equal(first.source_observation_verified,true);
   }
   // Segment counts are not equated: the direct driver counts source steps,
   // while cfg checkpoint counts certified compressed rule segments.
   if(name==="hf_branch"||name==="hf_loop")assert(BigInt(end.microclock)>0n,"no FRACTRAN transitions exercised");
  if(entry.projection==="graph"){
    const pure=JSON.parse(fs.readFileSync(path.join(dir,"graph.json"),"utf8"));assert.equal(F.evaluate(pure,input).value,want);
    call(hf,"init","graph",stem+".graph.ck",path.join(dir,"graph.bin"),...input.map(String));
    assert.equal(call(hf,"resume","graph",stem+".graph.ck","1000").output,want);
   }
   row.checks.push({input,want,source_steps:end.source_steps,microclock:end.microclock,segments:end.segments,
    checkpoint_kind:cap.common?"cfg":"widecfg",direct_typed_checked:cap.common,
    direct_typed_microclock:direct?.microclock??null,direct_typed_segments:direct?.segments??null,
    wire_sha256:checkpoint.wire_sha256,checkpoint_sha256:checkpoint.checkpoint_sha256,
    prefix_checkpoint_verified:true,historical_point_reopened:true,terminal_replay_verified:true});
  }
  if(name==="hf_loop")assert(row.checks.slice(1).every(c=>c.source_steps>row.checks[0].source_steps),"nonzero inputs did not traverse additional loop steps");
  row.status="passed";
 }catch(e){row.status="refused_or_failed";row.reason=String(e)}
}
receipt.missing=Object.keys(fixtures).filter(n=>!receipt.rows.some(r=>r.name===n&&r.status==="passed"));
receipt.common_checks=receipt.rows.filter(r=>r.status==="passed").flatMap(r=>r.checks).filter(c=>c.direct_typed_checked).length;
receipt.wide_only_checks=receipt.rows.filter(r=>r.status==="passed").flatMap(r=>r.checks).filter(c=>!c.direct_typed_checked).length;
receipt.extended_opcodes_present_in_passed_programs=receipt.rows.filter(r=>r.status==="passed").flatMap(r=>r.capability.extended).filter((op,i,a)=>a.indexOf(op)===i).sort();
receipt.extended_profile_acceptance_scope="separate linked and guarded P0 campaign";
receipt.accepted=receipt.missing.length===0&&receipt.rows.every(r=>r.status==="passed")&&receipt.common_checks>0;
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
if(!receipt.accepted)process.exitCode=1;
