// Select exactly the native libtest executable emitted by the pinned host Cargo build.
// This checks executable identity/format, not semantic correctness or authenticity.
const fs=require("node:fs"),path=require("node:path");
const need=(b,m)=>{if(!b)throw Error(m)};
function select(log,source,target){
 need(Buffer.byteLength(log)<=64*1024*1024,"cargo message budget");
 const root=fs.realpathSync(source),cache=fs.realpathSync(target);
 const candidates=new Set();let success=false,finished=false;
 for(const line of log.split(/\r?\n/)){
  if(!line.trim())continue;
  let x;try{x=JSON.parse(line)}catch{throw Error("non-JSON cargo message")}
  if(x.reason==="build-finished"){
   need(!finished,"duplicate build-finished");finished=true;success=x.success===true;
  }
  if(x.reason!=="compiler-artifact"||x.target?.name!=="blaze_ladder"||!x.target.kind?.includes("lib")||x.profile?.test!==true||!x.executable)continue;
  need(path.resolve(x.target.src_path)===path.join(root,"crates/blaze-ladder/src/lib.rs"),"unexpected library test source");
  need(typeof x.executable==="string"&&path.isAbsolute(x.executable),"executable path");
  const p=fs.realpathSync(x.executable);
  need(p.startsWith(path.join(cache,"x86_64-unknown-linux-gnu")+path.sep),"executable outside host target cache");
  candidates.add(p);
 }
 need(finished&&success,"Cargo did not report successful build");
 need(candidates.size===1,"expected exactly one blaze-ladder library test binary");
 return [...candidates][0];
}
function elfHeader(b){
 need(b.length>=64&&b[0]===0x7f&&b[1]===69&&b[2]===76&&b[3]===70,"not ELF");
 need(b[4]===2&&b[5]===1&&b[6]===1,"not ELF64 little-endian v1");
 need(b.readUInt16LE(18)===62,"not x86-64 ELF (e_machine)");
 need([2,3].includes(b.readUInt16LE(16)),"not executable or PIE");
 need(b.readUInt32LE(20)===1,"invalid ELF version");
 return {format:"ELF64-LE",machine:"x86_64",type:b.readUInt16LE(16)};
}
function inspect(p){
 const fd=fs.openSync(p,"r");try{
  const b=Buffer.alloc(64);need(fs.readSync(fd,b,0,64,0)===64,"short executable");
  return elfHeader(b);
 }finally{fs.closeSync(fd)}
}
module.exports={select,elfHeader,inspect};
if(require.main===module){
 const [log,source,target]=process.argv.slice(2);
 need(log&&source&&target,"usage: node select_host_test.js cargo.jsonl source target");
 need(fs.statSync(log).size<=64*1024*1024,"cargo message budget");
 const p=select(fs.readFileSync(log,"utf8"),source,target);inspect(p);console.log(p);
}
