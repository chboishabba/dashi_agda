// Consume a completed direct host exporter log without rebuilding Blaze.
// Separate admitted-graph gate: does NOT replace the four-fixture CFG gate.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),crypto=require("node:crypto");
const C=require("./blaze_kept_capture"),F=require("./frontend");
const need=(b,m)=>{if(!b)throw Error(m)};
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function plan(parsed){
 const fixtures={hf_identity:{arity:1,inputs:[0,1,2,42,127,128,254,255].map(x=>[x]),want:([a])=>a},
  hf_literal:{arity:0,inputs:[[]],want:()=>42}};
 const names=new Set(),rows=[],refusals=[];
 for(const x of parsed.records){
  if(!x.g){refusals.push({rung:x.rung,function:x.name,reason:x.projection.toString("utf8")});continue}
  const name=x.name.split("::").at(-1);
  need(x.rung==="hf-u8"&&Object.hasOwn(fixtures,name),"unknown admitted fixture: "+x.name);
  need(!names.has(name),"duplicate fixture");names.add(name);
  const spec=fixtures[name],g=C.graph(x.g);need(g.arity===spec.arity,"fixture arity");
  const cases=spec.inputs.map(input=>{const expected=spec.want(input);need(F.evaluate(g,input).value===expected,"graph/reference mismatch: "+name);return {input,expected}});
  rows.push({name,record:x,cases});
 }
 need(rows.length>0&&rows.length===parsed.admitted,"no admitted supported fixture");
 return {rows,refusals,missing:Object.keys(fixtures).filter(x=>!names.has(x)),skips:parsed.skips};
}
function fromLog(log){
 // Check the named Rust test result, not merely a framed count. This is
 // evidence supplied by the caller, not authenticated upstream provenance.
 const summaries=log.split(/\r?\n/).filter(x=>/^test result: /.test(x.trim()));
 need(summaries.length===1&&/^test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; \d+ filtered out;/.test(summaries[0].trim()),"missing successful single-test summary");
 return C.extract(log);
}
function run(hf,logfile,out){
 need(fs.statSync(logfile).size<=64*1024*1024,"log budget");
 const bytes=fs.readFileSync(logfile),parsed=fromLog(bytes.toString("utf8")),p=plan(parsed);
 fs.mkdirSync(out);C.writeResult(parsed,path.join(out,"records"));
 const result={schema:"hf-blaze-admitted-graph-replay-v1",capture_log_sha256:sha(bytes),source_blob:C.pin,exported:parsed.records.length,admitted:parsed.admitted,refusals:p.refusals,missing:p.missing,skips:p.skips,rows:[],accepted:false,full_cfg_gate:false};
 let serial=0;
 function call(...args){
  const r=cp.spawnSync(hf,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
  fs.writeFileSync(path.join(out,"cmd-"+serial++ +".json"),JSON.stringify({args,status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr,error:r.error?.message},null,2)+"\n");
  need(r.status===0,r.stderr||r.error?.message||"native process failure");return JSON.parse(r.stdout);
 }
 try{
  for(const row of p.rows){
   const {name,record,cases}=row,idx=parsed.records.indexOf(record),id=String(idx).padStart(4,"0");
   const wire=path.join(out,"records",id,"graph.bin"),checks=[];
   for(let i=0;i<cases.length;i++){
    const {input,expected}=cases[i],ck=path.join(out,id+"-"+i+".ck");
    const init=call("init","graph",ck,wire,...input.map(String));
    const end=call("resume","graph",ck,"100000");
    need(end.status==="halted"&&end.output===expected,"native result mismatch");
    const verified=call("verify","graph",ck);
    need(verified.status==="halted"&&verified.output===expected&&verified.microclock===end.microclock,"native replay mismatch");
    const point=call("point","graph",ck,String(end.microclock));
    need(point.microclock===end.microclock,"native clock mismatch");
    const d=point.lanes[record.g.root];
    need(Array.isArray(d)&&d.every(t=>t===-1||t===0||t===1)&&d.reduceRight((a,t)=>3*a+t,0)===expected,"native endpoint fibre mismatch");
    checks.push({input,expected,initial_status:init.status,microclock:end.microclock,segments:end.segments});
   }
   result.rows.push({name,record_id:id,checks});
  }
  result.accepted=true;
 }catch(e){result.error=String(e)}
 fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(result,null,2)+"\n");
 console.log(JSON.stringify(result));if(!result.accepted)process.exitCode=1;
}
module.exports={plan,fromLog};
if(require.main===module){const [hf,log,out]=process.argv.slice(2);need(hf&&log&&out,"usage: node replay_blaze_admitted.js HF_RUN SUCCESSFUL_TEST_LOG NEW_OUTPUT_DIRECTORY");run(path.resolve(hf),log,out)}
