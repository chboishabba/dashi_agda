// Actual captured Blaze control fixtures -> independent source referee + both native CFG executors.
// Extended/guarded/linked fixtures retain their existing widecfg acceptance gates.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const C=require("./cfg_wire"),L=require("./lower_kept_cfg"),F=require("./frontend"),Coordinates=require("./bodyref_coordinates");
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
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const receipt={schema:"hf-blaze-integration-v1",upstream:m.source_blob,manifest_sha256:sha(fs.readFileSync(path.join(records,"manifest.json"))),coverage:"control-common-cfg",native_paths:["typed_cfg_run","hf_run cfg"],rows:[],missing:[]};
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
 fs.writeFileSync(path.join(out,"cmd-"+serial+++".json"),JSON.stringify({binary,args,status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr,error:r.error?.message},null,2)+"\n");
 assert.equal(r.status,0,r.stderr||r.error?.message);return JSON.parse(r.stdout);
}
function programWire(g){
 const lines=[g.registers,g.memory,g.args,g.entry,g.rows.length];
 const edge=e=>[e.target,e.phi.length,...e.phi.flat()].join(" ");
 for(const r of g.rows)lines.push([r.op,r.dst,r.a,r.b,r.literal,edge(r.yes),edge(r.no)].join(" "));
 return lines.join("\n")+"\n";
}
for(const entry of m.records){
 assert(/^\d{4}$/.test(entry.id));
 const dir=path.join(records,entry.id);
 for(const [name,hash] of Object.entries(entry.hashes)){
  assert(/^(kept\.bin|body\.txt|types\.txt|projection\.txt|graph\.json|graph\.bin|cfg\.json|coordinates\.tsv)$/.test(name));
  assert.equal(crypto.createHash("sha256").update(fs.readFileSync(path.join(dir,name))).digest("hex"),hash);
 }
 if(entry.rung!=="hf-u8")continue;
 const name=entry.function.split("::").at(-1);if(!Object.hasOwn(fixtures,name))continue;
 const spec=fixtures[name],row={name,id:entry.id,status:"pending",checks:[],source_hashes:entry.hashes,...(entry.item_key===undefined?{}:{item_key:entry.item_key})};
 receipt.rows.push(row);
 try{
  for(const key of ["kept.bin","body.txt","types.txt","projection.txt"])assert(Object.hasOwn(entry.hashes,key),"missing source hash: "+key);
  if(entry.projection==="cfg")assert(Object.hasOwn(entry.hashes,"cfg.json"),"missing CFG hash");
  if(entry.projection==="graph")for(const key of ["graph.json","graph.bin"])assert(Object.hasOwn(entry.hashes,key),"missing graph hash: "+key);
  if(Object.hasOwn(entry.hashes,"coordinates.tsv")){
   assert(entry.item_key!==undefined,"unkeyed coordinates");
   Coordinates.crossCheck(Coordinates.parse(fs.readFileSync(path.join(dir,"coordinates.tsv"),"utf8")),fs.readFileSync(path.join(dir,"body.txt"),"utf8"));
  }
  const g=entry.projection==="cfg" ? C.validate(JSON.parse(fs.readFileSync(path.join(dir,"cfg.json"),"utf8"))) : L.lower(fs.readFileSync(path.join(dir,"body.txt"),"utf8"),fs.readFileSync(path.join(dir,"types.txt"),"utf8"));
  // Do not silently route a control fixture into a different semantic contract.
  const common=new Set(["constant","add","load","store","jump","branchZero","emit","halt"]);
  assert(g.entry===0&&g.rows.every(r=>common.has(r.op)),"outside common CFG admission; use the existing specialized widecfg gate");
  if(name==="hf_branch")assert(g.rows.some(r=>r.op==="branchZero"),"actual branch absent");
  if(name==="hf_loop")assert(hasCycle(g),"actual recurrent CFG absent");
  fs.writeFileSync(path.join(out,entry.id+"-cfg.json"),JSON.stringify(g,null,2)+"\n");
  const program=path.join(out,entry.id+"-cfg.program");fs.writeFileSync(program,programWire(g));
  for(let i=0;i<spec.inputs.length;i++){
   const input=spec.inputs[i],stem=path.join(out,entry.id+"-"+i),want=spec.want(input),js=C.evaluate(g,input,1000);
   assert.equal(js.status,"halted");assert.equal(js.registers[0],want);
   const end=call(typed,program,"1000",...input.map(String));assert(end.verified);assert.equal(end.status,"halted");assert.equal(end.registers[0],want);
   for(const k of Object.keys(js))assert.deepEqual(end[k],js[k],k);
   if(name==="hf_branch"||name==="hf_loop")assert(end.microclock>0,"no FRACTRAN transitions exercised");
   // Restore the incoming aggregate checkpoint path using the existing canonical wire.
   const wire=stem+".cfg.bin",ck=stem+".cfg.ck";fs.writeFileSync(wire,C.wire(g,input),{flag:"wx"});
   const eqSource=(got,expected)=>{for(const k of Object.keys(expected))assert.deepEqual(got[k],expected[k],k)};
   const init=call(hf,"init","cfg",ck,wire);eqSource(init,C.evaluate(g,input,0));
   const first=call(hf,"resume","cfg",ck,"1");eqSource(first,C.evaluate(g,input,1));
   const prefixHash=sha(fs.readFileSync(ck));
   const prefix=call(hf,"verify","cfg",ck);eqSource(prefix,C.evaluate(g,input,1));assert.equal(prefix.microclock,first.microclock);
   assert.equal(sha(fs.readFileSync(ck)),prefixHash,"verify mutated checkpoint");
   const last=call(hf,"resume","cfg",ck,"1000");eqSource(last,js);
   assert.equal(last.microclock,end.microclock,"native literal microclock disagreement");
   const checkpointHash=sha(fs.readFileSync(ck));
   const verified=call(hf,"verify","cfg",ck);eqSource(verified,js);assert.equal(verified.microclock,last.microclock);
   const point=call(hf,"point","cfg",ck,String(last.microclock));assert.equal(point.pc,last.pc);assert.equal(point.microclock,last.microclock);
   assert.deepEqual(point.lanes.slice(0,g.registers).map(d=>d.reduceRight((a,x)=>3*a+x,0)),last.registers);
   assert.equal(sha(fs.readFileSync(ck)),checkpointHash,"reopening mutated checkpoint");
  if(entry.projection==="graph"){
    const pure=JSON.parse(fs.readFileSync(path.join(dir,"graph.json"),"utf8"));assert.equal(F.evaluate(pure,input).value,want);
    call(hf,"init","graph",stem+".graph.ck",path.join(dir,"graph.bin"),...input.map(String));
    assert.equal(call(hf,"resume","graph",stem+".graph.ck","1000").output,want);
   }
   row.checks.push({input,want,source_steps:end.source_steps,microclock:end.microclock,segments:end.segments,aggregate:{source_steps:last.source_steps,microclock:last.microclock,segments:last.segments,wire_sha256:sha(fs.readFileSync(wire)),prefix_checkpoint_sha256:prefixHash,checkpoint_sha256:checkpointHash,verified:true}});
  }
  if(name==="hf_loop")assert(row.checks.slice(1).every(c=>c.source_steps>row.checks[0].source_steps),"nonzero inputs did not traverse additional loop steps");
  row.status="passed";
 }catch(e){row.status="refused_or_failed";row.reason=String(e)}
}
receipt.missing=Object.keys(fixtures).filter(n=>!receipt.rows.some(r=>r.name===n&&r.status==="passed"));
receipt.accepted=receipt.missing.length===0&&receipt.rows.every(r=>r.status==="passed");
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
if(!receipt.accepted)process.exitCode=1;
