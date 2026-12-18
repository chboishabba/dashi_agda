// Actual Blaze mutable-local body -> typed CFG -> native FRACTRAN.
// This profile exercises compiler-generated storage-lifetime statements and
// a checked addition whose result tuple is copied back into a mutable local.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const C=require("./cfg_wire"),L=require("./lower_kept_cfg"),F=require("./frontend");
const [typed,hf,records,out]=process.argv.slice(2);assert(typed&&hf&&records&&out);fs.mkdirSync(out);
const m=JSON.parse(fs.readFileSync(path.join(records,"manifest.json"),"utf8"));
assert.equal(m.schema,"hf-blaze-kept-v1");assert.equal(m.source_blob,"a14f976814a6226ccea6475b91c1468d6374d732");
const inputs=[[0,0],[1,2],[42,7],[127,128]],want=([a,b])=>a+b;
const receipt={schema:"hf-blaze-memory-v1",upstream:m.source_blob,rows:[],missing:[]};let serial=0;
function call(binary,...args){const r=cp.spawnSync(binary,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});fs.writeFileSync(path.join(out,"cmd-"+serial++ +".json"),JSON.stringify({args,status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr,error:r.error?.message},null,2)+"\n");assert.equal(r.status,0,r.stderr||r.error?.message);return JSON.parse(r.stdout)}
function wire(g){const lines=[g.registers,g.memory,g.args,g.entry,g.rows.length],edge=e=>[e.target,e.phi.length,...e.phi.flat()].join(" ");for(const r of g.rows)lines.push([r.op,r.dst,r.a,r.b,r.literal,edge(r.yes),edge(r.no)].join(" "));return lines.join("\n")+"\n"}
for(const entry of m.records){
 for(const [name,hash] of Object.entries(entry.hashes)){assert.equal(crypto.createHash("sha256").update(fs.readFileSync(path.join(records,entry.id,name))).digest("hex"),hash)}
 if(entry.rung!=="hf-u8"||entry.function.split("::").at(-1)!=="hf_memory")continue;
 const row={name:"hf_memory",id:entry.id,status:"pending",checks:[]};receipt.rows.push(row);
 try{
  const g=L.lower(fs.readFileSync(path.join(records,entry.id,"body.txt"),"utf8"),fs.readFileSync(path.join(records,entry.id,"types.txt"),"utf8"));
  assert.equal(g.rows.filter(r=>r.op==="add").length,1,"actual add absent");
  const pure=JSON.parse(fs.readFileSync(path.join(records,entry.id,"graph.json"),"utf8"));assert.equal(pure.checked_nonoverflow_add,true);
  fs.writeFileSync(path.join(out,entry.id+"-cfg.json"),JSON.stringify(g,null,2)+"\n");const program=path.join(out,entry.id+"-cfg.program");fs.writeFileSync(program,wire(g));
  for(let i=0;i<inputs.length;i++){const input=inputs[i],stem=path.join(out,entry.id+"-"+i),expected=want(input),js=C.evaluate(g,input,1000);assert.equal(js.status,"halted");assert.equal(js.registers[0],expected);const end=call(typed,program,"1000",...input.map(String));assert(end.verified);assert.equal(end.status,"halted");assert.equal(end.registers[0],expected);assert(end.microclock>0);for(const k of Object.keys(js))assert.deepEqual(end[k],js[k],k);assert.equal(F.evaluate(pure,input).value,expected);call(hf,"init","graph",stem+".graph.ck",path.join(records,entry.id,"graph.bin"),...input.map(String));assert.equal(call(hf,"resume","graph",stem+".graph.ck","1000").output,expected);row.checks.push({input,want:expected,source_steps:end.source_steps,microclock:end.microclock,segments:end.segments})}
  row.status="passed";
 }catch(e){row.status="refused_or_failed";row.reason=String(e)}
}
receipt.missing=receipt.rows.length===0?["hf_memory"]:[];receipt.accepted=receipt.missing.length===0&&receipt.rows.every(r=>r.status==="passed");fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));if(!receipt.accepted)process.exitCode=1;
