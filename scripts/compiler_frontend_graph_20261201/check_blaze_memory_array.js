// Actual Blaze indexed-place body -> fixed-address typed CFG -> FRACTRAN.
// This consumes either the narrow raw-body adapter or its promoted cfg record.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const L=require("./lower_kept_memory_array"),C=require("./cfg_wire");
const [typed,records,out]=process.argv.slice(2);assert(typed&&records&&out);fs.mkdirSync(out);
const m=JSON.parse(fs.readFileSync(path.join(records,"manifest.json"),"utf8"));
assert.equal(m.schema,"hf-blaze-kept-v1");assert.equal(m.source_blob,"a14f976814a6226ccea6475b91c1468d6374d732");
const entry=m.records.find(x=>x.rung==="hf-u8"&&x.function.split("::").at(-1)==="hf_memory_array");assert(entry,"hf_memory_array absent");assert(entry.projection==="refused"||entry.projection==="cfg");
for(const [name,hash] of Object.entries(entry.hashes))assert.equal(crypto.createHash("sha256").update(fs.readFileSync(path.join(records,entry.id,name))).digest("hex"),hash);
const g=entry.projection==="cfg" ? C.validate(JSON.parse(fs.readFileSync(path.join(records,entry.id,"cfg.json"),"utf8"))) : L.lower(fs.readFileSync(path.join(records,entry.id,"body.txt"),"utf8"),fs.readFileSync(path.join(records,entry.id,"types.txt"),"utf8"));
assert.equal(g.memory,1);assert(g.rows.some(r=>r.op==="load"));assert(g.rows.some(r=>r.op==="store"));assert(g.rows.some(r=>r.op==="add"));
const edge=e=>[e.target,e.phi.length,...e.phi.flat()].join(" ");
const wire=()=>{const lines=[g.registers,g.memory,g.args,g.entry,g.rows.length];for(const r of g.rows)lines.push([r.op,r.dst,r.a,r.b,r.literal,edge(r.yes),edge(r.no)].join(" "));return lines.join("\n")+"\n";};
fs.writeFileSync(path.join(out,"cfg.json"),JSON.stringify(g,null,2)+"\n");fs.writeFileSync(path.join(out,"cfg.program"),wire());
function run(input){const js=C.evaluate(g,input,2000);assert.equal(js.status,"halted");const r=cp.spawnSync(typed,[path.join(out,"cfg.program"),"2000",...input.map(String)],{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});assert.equal(r.status,0,r.stderr);const native=JSON.parse(r.stdout);assert(native.verified);assert.equal(native.status,"halted");assert.deepEqual(native.registers,js.registers);assert.deepEqual(native.memory,js.memory);assert.deepEqual(native.wraps,js.wraps);assert.equal(native.source_steps,js.source_steps);assert(native.microclock>0);return {input,want:input[0]+input[1],source_steps:native.source_steps,microclock:native.microclock,segments:native.segments};}
const checks=[[0,0],[1,2],[42,7],[127,128]].map(run);
const receipt={schema:"hf-blaze-memory-array-v1",upstream:m.source_blob,body:entry.id,projection:entry.projection==="cfg"?"promoted_cfg":"refused_raw_body_adapter",checks,accepted:true};fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
