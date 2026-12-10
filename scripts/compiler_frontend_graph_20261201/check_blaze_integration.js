// Actual captured Blaze fixture bodies -> typed CFG -> native checkpoint.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const C=require("./cfg_wire"),L=require("./lower_kept_cfg"),F=require("./frontend");
const [hf,records,out]=process.argv.slice(2);assert(hf&&records&&out);fs.mkdirSync(out);
const m=JSON.parse(fs.readFileSync(path.join(records,"manifest.json"),"utf8"));
assert.equal(m.schema,"hf-blaze-kept-v1");assert.equal(m.source_blob,"a14f976814a6226ccea6475b91c1468d6374d732");
const fixtures={
 hf_identity:{inputs:[[0],[1],[42],[255]],want:([a])=>a},
 hf_literal:{inputs:[[]],want:()=>42},
 hf_branch:{inputs:[[0,255],[1,42],[255,0]],want:([a,b])=>a===0?b:a},
 hf_loop:{inputs:[[0],[1],[255]],want:()=>0}
};
const receipt={schema:"hf-blaze-integration-v1",upstream:m.source_blob,rows:[],missing:[]};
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
function call(...args){
 const r=cp.spawnSync(hf,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 fs.writeFileSync(path.join(out,"cmd-"+serial+++".json"),JSON.stringify({args,status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr,error:r.error?.message},null,2)+"\n");
 assert.equal(r.status,0,r.stderr||r.error?.message);return JSON.parse(r.stdout);
}
for(const entry of m.records){
 assert(/^\d{4}$/.test(entry.id));
 const dir=path.join(records,entry.id);
 for(const [name,hash] of Object.entries(entry.hashes)){
  assert(/^(kept\.bin|body\.txt|types\.txt|projection\.txt|graph\.json|graph\.bin)$/.test(name));
  assert.equal(crypto.createHash("sha256").update(fs.readFileSync(path.join(dir,name))).digest("hex"),hash);
 }
 if(entry.rung!=="hf-u8")continue;
 const name=entry.function.split("::").at(-1);if(!Object.hasOwn(fixtures,name))continue;
 const spec=fixtures[name],row={name,id:entry.id,status:"pending",checks:[]};
 receipt.rows.push(row);
 try{
  const g=L.lower(fs.readFileSync(path.join(dir,"body.txt"),"utf8"),fs.readFileSync(path.join(dir,"types.txt"),"utf8"));
  if(name==="hf_branch")assert(g.rows.some(r=>r.op==="branchZero"),"actual branch absent");
  if(name==="hf_loop")assert(hasCycle(g),"actual recurrent CFG absent");
  fs.writeFileSync(path.join(out,entry.id+"-cfg.json"),JSON.stringify(g,null,2)+"\n");
  for(let i=0;i<spec.inputs.length;i++){
   const input=spec.inputs[i],stem=path.join(out,entry.id+"-"+i),want=spec.want(input),js=C.evaluate(g,input,1000);
   assert.equal(js.status,"halted");assert.equal(js.registers[0],want);
   fs.writeFileSync(stem+".bin",C.wire(g,input));call("init","cfg",stem+".ck",stem+".bin");
   let first=call("resume","cfg",stem+".ck","1");assert.equal(call("verify","cfg",stem+".ck").microclock,first.microclock);
   const end=call("resume","cfg",stem+".ck","1000");assert.equal(end.status,"halted");assert.equal(end.registers[0],want);
   for(const k of Object.keys(js))assert.deepEqual(end[k],js[k],k);
   assert.equal(call("verify","cfg",stem+".ck").microclock,end.microclock);
   if(name==="hf_branch"||name==="hf_loop")assert(end.microclock>0,"no FRACTRAN transitions exercised");
   assert.equal(call("point","cfg",stem+".ck",String(end.microclock)).pc,end.pc);
   if(entry.projection==="graph"){
    const pure=JSON.parse(fs.readFileSync(path.join(dir,"graph.json"),"utf8"));assert.equal(F.evaluate(pure,input).value,want);
    call("init","graph",stem+".graph.ck",path.join(dir,"graph.bin"),...input.map(String));
    assert.equal(call("resume","graph",stem+".graph.ck","1000").output,want);
   }
   row.checks.push({input,want,source_steps:end.source_steps,microclock:end.microclock,segments:end.segments});
  }
  if(name==="hf_loop")assert(row.checks.slice(1).every(c=>c.source_steps>row.checks[0].source_steps),"nonzero inputs did not traverse additional loop steps");
  row.status="passed";
 }catch(e){row.status="refused_or_failed";row.reason=String(e)}
}
receipt.missing=Object.keys(fixtures).filter(n=>!receipt.rows.some(r=>r.name===n&&r.status==="passed"));
receipt.accepted=receipt.missing.length===0&&receipt.rows.every(r=>r.status==="passed");
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
if(!receipt.accepted)process.exitCode=1;
