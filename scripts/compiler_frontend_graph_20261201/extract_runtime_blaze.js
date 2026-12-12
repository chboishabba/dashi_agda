// Runtime-source capture is a producer result, not native execution acceptance.
// Preserve even all-refused records; exact source bytes are bound to the log.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const C=require("./blaze_kept_capture");
const ArrayLower=require("./lower_kept_memory_array");
const need=(b,m)=>{if(!b)throw Error(m)};
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function parse(log,source,{requireKeys=false,requireTables=false}={}){
 need(Buffer.isBuffer(source)&&source.length>0&&source.length<=1048576,"fixture bytes");
 need(Buffer.byteLength(log)<=64*1024*1024,"log bound");
 const lines=log.split(/\r?\n/).map(s=>s.trim());
 const frames=lines.filter(s=>s.startsWith("HF_SOURCE_V1\t"));
 need(frames.length===1&&frames[0]==="HF_SOURCE_V1\t"+source.toString("hex"),"runtime fixture source mismatch");
 const start=lines.findIndex(s=>s.startsWith("HF_SOURCE_V1\t"));
 const first=lines.findIndex(s=>/^HF_(KEY|KEEP|TABLE|SKIP|DONE)_V1\t/.test(s));
 need(first>start,"source must precede body records");
 const summaries=lines.filter(s=>s.startsWith("test result: "));
 need(summaries.length===1&&/^test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; \d+ filtered out;/.test(summaries[0]),"successful single test required");
 const parsed=C.extract(log,{allowNoGraph:true});
 if(requireKeys||requireTables){
  const begin=lines.reduce((a,s,i)=>s==="HF_BEGIN_V1"?a.concat(i):a,[]);
  need(begin.length===1&&begin[0]<start,"keyed runtime begin frame");
  const completion=lines.findIndex(s=>s.startsWith("HF_DONE_V1\t"));
  need(completion>first&&lines.indexOf(summaries[0])>completion,"keyed completion before success");
  if(requireTables)need(parsed.records.every(x=>x.coordinates!==undefined),"missing verified coordinate table");
  need(parsed.records.length>0&&parsed.records.every(x=>x.itemKey!==undefined),"keyed capture requires item identity for every body");
  need(lines.filter(s=>s.startsWith("HF_")).every(s=>s==="HF_BEGIN_V1"||/^HF_(SOURCE|KEY|KEEP|TABLE|SKIP|DONE)_V1\t/.test(s)),"unknown keyed capture frame");
 }
 // Promote only the independently validated fixed-address array adapter.
 // The Rust hook may retain the raw body as refused; this post-capture weld
 // keeps the exact body/type bytes and makes the adapter's CFG explicit in
 // the same manifest without broadening the Rust projection domain.
 for(const record of parsed.records){
  if(record.tag!=="refused"||record.rung!=="hf-u8"||record.name.split("::").at(-1)!=="hf_memory_array")continue;
  try{
   record.cfg=ArrayLower.lower(record.text.toString("utf8"),record.table.toString("utf8"));
   record.tag="cfg";
   parsed.admitted++;
  }catch(_){
   // Unsupported array shapes remain explicit refusals.
  }
 }
 need(parsed.records.some(x=>x.rung==="hf-u8"),"no runtime fixture body records");
 return parsed;
}
function extract(logfile,fixture,out){
 need(fs.statSync(logfile).size<=64*1024*1024,"log bound");
 need(fs.statSync(fixture).size<=1048576,"fixture bound");
 const bytes=fs.readFileSync(logfile),source=fs.readFileSync(fixture);
 const p=parse(bytes.toString("utf8"),source);
 C.writeResult(p,out);
 fs.writeFileSync(path.join(out,"fixture.rs"),source,{flag:"wx"});
 const receipt={schema:"hf-blaze-runtime-capture-v1",fixture_sha256:sha(source),log_sha256:sha(bytes),record_manifest_sha256:sha(fs.readFileSync(path.join(out,"manifest.json"))),bodies:p.records.length,admitted:p.admitted,refusals:p.records.length-p.admitted,skips:p.skips.length,diagnostic_only:p.admitted===0,native_execution_accepted:false};
 fs.writeFileSync(path.join(out,"runtime-receipt.json"),JSON.stringify(receipt,null,2)+"\n",{flag:"wx"});console.log(JSON.stringify(receipt));
}
module.exports={parse,extract};
if(require.main===module){const [log,fixture,out]=process.argv.slice(2);need(log&&fixture&&out,"usage: node extract_runtime_blaze.js LOG FIXTURE NEW_RECORD_DIR");extract(log,fixture,out)}
