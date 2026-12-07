// Pinned source-hook injection and bounded output extraction; no upstream edits
// outside the explicitly selected scratch worktree. No semantic inference from
// unsupported records. Classical compiler prior art, Blaze D119, DASHI weld.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const frontend=require("./frontend");
const cfgWire=require("./cfg_wire"),Coordinates=require("./bodyref_coordinates");
const pin="a14f976814a6226ccea6475b91c1468d6374d732";
const anchor="    #[test]\n    fn d119_ladder_kept_body_flow_and_drops_oracle() {";
const need=(b,m)=>{if(!b)throw Error(m)};
const blob=b=>crypto.createHash("sha1").update("blob "+Buffer.byteLength(b)+"\0").update(b).digest("hex");
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
function inject(source,hook,expected=pin){
 need(hook.endsWith("\n"),"hook newline");
 if(source.includes(hook)){const original=source.replace(hook,"");need(blob(original)===expected,"patched source differs");return source}
 need(blob(source)===expected,"upstream task.rs blob mismatch; do not patch a different revision");
 need(source.indexOf(anchor)>=0&&source.indexOf(anchor)===source.lastIndexOf(anchor),"anchor cardinality");
 return source.replace(anchor,hook+anchor);
}
function unhex(s,cap=1048576){
 need(typeof s==="string"&&s.length<=cap*2&&s.length%2===0&&/^[0-9a-f]*$/.test(s),"hex field");
 return Buffer.from(s,"hex");
}
function graph(g){
 need(g&&Number.isSafeInteger(g.arity)&&g.arity>=0&&g.arity<=100000,"arity");
 need(Array.isArray(g.cells)&&g.cells.length>0&&g.cells.length<=100000,"cells");
 need(Number.isSafeInteger(g.root)&&g.root>=0&&g.root<g.cells.length,"root");
 need(Array.isArray(g.origins)&&g.origins.length===g.cells.length&&g.origins.every(o=>typeof o==="string"&&/^blaze-stmt:\d+$/.test(o)),"origins");
 let next=0;
 g.cells.forEach((c,i)=>{
  need(c&&Number.isSafeInteger(c.a)&&c.a>=0&&Number.isSafeInteger(c.b)&&c.b>=0,"cell operands");
  if(c.kind==="input"){need(i===next&&c.a===next&&next<g.arity&&c.b===0,"input sequence");next++}
  else if(c.kind==="constant")need(c.a<=255&&c.b===0,"constant");
  else need(c.kind==="add"&&c.a<i&&c.b<i,"backward reference");
 });
 need(next===g.arity,"missing input");return g;
}
function cfg(g){
 need(g&&Array.isArray(g.rows),"typed CFG");
 return cfgWire.validate(g);
}
function extract(log,{allowNoGraph=false}={}){
 need(Buffer.byteLength(log)<=64*1024*1024,"capture log bound");
 const records=[],skips=[],ids=new Set(),keys=new Map(),usedKeys=new Set();let done=null,pending=null,lastFrame=null;
 function identity(rung,encoded){
  need(rung==="2-exit"||rung==="hf-u8","unexpected fixture");
  const name=unhex(encoded,4096).toString("utf8");
  need(name.length>0&&!/[\x00-\x1f]/.test(name),"function path");
  const key=rung+"\0"+name;need(!ids.has(key),"duplicate function");ids.add(key);return name;
 }
 for(const raw of log.split(/\r?\n/)){
  const line=raw.trim();
  if(pending!==null&&line.startsWith("HF_"))need(line.startsWith("HF_KEEP_V1\t"),"key not immediately followed by body record");
  if(line.startsWith("HF_KEY_V1\t")){
   need(!done,"key after completion");const f=line.split("\t");need(f.length===4&&(f[1]==="2-exit"||f[1]==="hf-u8"),"key fields");
   const name=unhex(f[2],4096).toString("utf8"),key=f[3],id=f[1]+"\0"+name;
   need(/^(0|[1-9a-f][0-9a-f]{0,31})$/.test(key)&&!keys.has(id)&&!ids.has(id),"item key");
   need(!usedKeys.has(f[1]+"\0"+key),"duplicate item key");keys.set(id,key);usedKeys.add(f[1]+"\0"+key);pending=id;
  }else if(line.startsWith("HF_KEEP_V1\t")){
   need(!done,"record after completion");let f=line.split("\t");need(f.length===8,"record fields");
   let [_,rung,fn,bytes,body,types,tag,projection]=f;
   const name=identity(rung,fn),record=unhex(bytes),text=unhex(body),table=unhex(types),data=unhex(projection);
   if(pending!==null){need(pending===rung+"\0"+name,"key/body identity mismatch");pending=null;}
   need(record.length>0&&text.length>0,"empty body");
   need(tag==="graph"||tag==="cfg"||tag==="refused","projection tag");
   let g=tag==="graph"?graph(JSON.parse(data.toString("utf8"))):null;
   let typedCfg=tag==="cfg"?cfg(JSON.parse(data.toString("utf8"))):null;
   records.push({rung,name,record,text,table,tag,projection:data,g,cfg:typedCfg,itemKey:keys.get(rung+"\0"+name)});
   }else if(line.startsWith("HF_TABLE_V1\t")){
   need(!done,"table after completion");const f=line.split("\t"),last=records.at(-1);
   need(lastFrame==="keep"&&f.length===4&&last&&last.itemKey!==undefined&&!last.coordinates&&last.rung===f[1]&&last.name===unhex(f[2],4096).toString("utf8"),"table/body identity");
   last.coordinates=unhex(f[3]);Coordinates.parse(last.coordinates.toString("utf8"));
  }else if(line.startsWith("HF_SKIP_V1\t")){
   need(!done,"skip after completion");const f=line.split("\t");need(f.length===4,"skip fields");
   skips.push({rung:f[1],name:identity(f[1],f[2]),reason:unhex(f[3]).toString("utf8")});
  }else if(line.startsWith("HF_DONE_V1\t")){
   need(!done,"duplicate completion");let f=line.split("\t");need(f.length===4&&f.slice(1).every(v=>/^\d+$/.test(v)),"completion fields");done=f.slice(1).map(Number);
  }
  if(line.startsWith("HF_"))lastFrame=line.startsWith("HF_KEEP_V1\t")?"keep":"other";
 }
 need(pending===null,"unpaired item key");
 need(keys.size===0||records.every(x=>x.itemKey!==undefined)&&keys.size===records.length,"incomplete same-run item keys");
 const admitted=records.filter(x=>x.g||x.cfg).length;
 need(done&&done[0]===records.length&&done[1]===admitted&&done[2]===skips.length&&(allowNoGraph||admitted>0),"incomplete or empty capture");
 need(records.length+skips.length<=1000,"record count");
 return {records,skips,admitted};
}
function writeResult(parsed,out){
 // caller supplies a new directory; no overwrite of prior accepted result.
 fs.mkdirSync(out);
 const entries=[];
 for(let i=0;i<parsed.records.length;i++){
  const x=parsed.records[i],id=String(i).padStart(4,"0"),base=path.join(out,id);fs.mkdirSync(base);
  const files={"kept.bin":x.record,"body.txt":x.text,"types.txt":x.table,"projection.txt":x.projection};
  if(x.coordinates)files["coordinates.tsv"]=x.coordinates;
  if(x.g){files["graph.json"]=Buffer.from(JSON.stringify(x.g,null,2)+"\n");files["graph.bin"]=Buffer.from(frontend.wire(x.g))}
  if(x.cfg)files["cfg.json"]=Buffer.from(JSON.stringify(x.cfg,null,2)+"\n");
  const hashes={};for(const [k,v] of Object.entries(files)){fs.writeFileSync(path.join(base,k),v,{flag:"wx"});hashes[k]=sha(v)}
  entries.push({id,rung:x.rung,function:x.name,projection:x.tag,hashes,...(x.itemKey===undefined?{}:{item_key:x.itemKey})});
 }
 fs.writeFileSync(path.join(out,"manifest.json"),JSON.stringify({schema:"hf-blaze-kept-v1",source_blob:pin,records:entries,skips:parsed.skips,admitted:parsed.admitted},null,2)+"\n",{flag:"wx"});
}
module.exports={inject,extract,graph,writeResult,blob,pin,anchor};
if(require.main===module){
 const [op,a,b]=process.argv.slice(2);
 if(op==="patch"){
  const profile=b||"baseline";need(["baseline","control","runtime"].includes(profile),"capture fixture profile");
  const hook=fs.readFileSync(path.join(__dirname,({baseline:"blaze_kept_export.rs.inc",control:"blaze_kept_export_control.rs.inc",runtime:"blaze_kept_export_runtime.rs.inc"})[profile]),"utf8");
  const source=fs.readFileSync(a,"utf8"),next=inject(source,hook);if(next!==source)fs.writeFileSync(a,next);
 }else if(op==="extract"){
  need(fs.statSync(a).size<=64*1024*1024,"capture log bound");
  writeResult(extract(fs.readFileSync(a,"utf8")),b);
 }else throw Error("usage: node blaze_kept_capture.js patch TASK_RS [baseline|control] | extract LOG NEW_OUTPUT_DIR");
}
