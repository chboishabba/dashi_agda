// Synthetic transport fixtures only: actual upstream Kept verification belongs
// to blaze_kept_export.rs.inc. Test the exact local capture boundary.
const assert=require("node:assert/strict"),fs=require("node:fs"),os=require("node:os"),path=require("node:path"),crypto=require("node:crypto");
const C=require("./blaze_kept_capture"),F=require("./frontend");
const hex=x=>Buffer.from(x).toString("hex"), h=x=>crypto.createHash("sha256").update(x).digest("hex");
const g={arity:1,root:2,cells:[{kind:"input",a:0,b:0},{kind:"constant",a:42,b:0},{kind:"add",a:0,b:1}],origins:["blaze-stmt:4294967295","blaze-stmt:1","blaze-stmt:2"]};
const rec=(name,tag,data)=>["HF_KEEP_V1","hf-u8",hex(name),"012345",hex("bb0:\n  return\n"),hex("t0 Uint(U8)\n"),tag,hex(data)].join("\t");
const good=rec("sample","graph",JSON.stringify(g)),refused=rec("checked","refused","unsupported rvalue");
const typedCfg={registers:1,memory:0,args:0,entry:0,origins:["blaze:halt"],rows:[{op:"halt",dst:0,a:0,b:0,literal:0,yes:{target:0,phi:[]},no:{target:0,phi:[]}}]};
const cfgLog=["noise",rec("typed","cfg",JSON.stringify(typedCfg)),"HF_DONE_V1\t1\t1\t0"].join("\n");
const skip=["HF_SKIP_V1","2-exit",hex("loop"),hex("unsupported")].join("\t");
const end="HF_DONE_V1\t2\t1\t1",log=["noise",good,refused,skip,end].join("\n");
let positives=0,negatives=0;
const check=(a,b)=>{assert.deepEqual(a,b);positives++};
const reject=f=>{assert.throws(f);negatives++};
const p=C.extract(log);check(p.admitted,1);check(p.records.length,2);check(p.skips.length,1);check(p.records[0].record,Buffer.from([1,35,69]));check(p.records[1].g,null);
const cp=C.extract(cfgLog);check(cp.admitted,1);check(cp.records[0].cfg.rows.length,1);const badCfgLog=["noise",rec("typed","cfg",JSON.stringify({...typedCfg,registers:0})),"HF_DONE_V1\t1\t1\t0"].join("\n");reject(()=>C.extract(badCfgLog));
const source="mod tests {\n"+C.anchor+"\n    }\n}\n",hook="    // capture hook\n";
const patched=C.inject(source,hook,C.blob(source));check(patched,source.replace(C.anchor,hook+C.anchor));
check(C.inject(patched,hook,C.blob(source)),patched);
reject(()=>C.inject(source+"// changed\n",hook,C.blob(source)));
reject(()=>C.inject(source+C.anchor,hook,C.blob(source+C.anchor)));
reject(()=>C.inject(source,"no newline",C.blob(source)));
reject(()=>C.extract(log.replace(end,"")));
reject(()=>C.extract(log.replace(end,"HF_DONE_V1\t2\t2\t1")));
reject(()=>C.extract(log+"\n"+end));
reject(()=>C.extract(log+"\n"+good));
reject(()=>C.extract(log.replace(refused,good)));
reject(()=>C.extract(log.replace("012345","01zz")));
reject(()=>C.extract(log.replace("012345","012")));
reject(()=>C.extract(log.replace("hf-u8","other")));
reject(()=>C.extract(log.replace(good,rec("sample","bad","x"))));
for(const bad of [
 {...g,root:3},{...g,arity:2},{...g,origins:[]},{...g,cells:[...g.cells.slice(0,2),{kind:"add",a:2,b:1}]},
 {...g,cells:[...g.cells.slice(0,1),{kind:"constant",a:256,b:0},g.cells[2]]},
 {...g,cells:[...g.cells.slice(0,1),{kind:"input",a:0,b:0},g.cells[2]]}
])reject(()=>C.extract(log.replace(good,rec("sample","graph",JSON.stringify(bad)))));
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),"hf-kept-"));
try{
 const out=path.join(tmp,"records");C.writeResult(p,out);
 const m=JSON.parse(fs.readFileSync(path.join(out,"manifest.json"),"utf8"));
 check(m.admitted,1);check(m.skips,p.skips);check(m.records.length,2);
 for(const entry of m.records)for(const [name,sha] of Object.entries(entry.hashes))
  check(h(fs.readFileSync(path.join(out,entry.id,name))),sha);
 check(fs.readFileSync(path.join(out,"0000","graph.bin")),Buffer.from(F.wire(g)));
 check(fs.existsSync(path.join(out,"0001","graph.bin")),false);
 reject(()=>C.writeResult(p,out));
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
console.log(JSON.stringify({positive:positives,negative:negatives,synthetic_transport_only:true}));
