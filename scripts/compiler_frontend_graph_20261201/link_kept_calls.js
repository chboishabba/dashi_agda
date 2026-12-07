// Link only same-run, source-bound, non-generic direct FnItem calls.
// Reuse the existing scalar CFG adapter and actual recursive valuation backend.
// No guessed item identity, indirect dispatch, unchecked assertion or new VM.
const {lower}=require("./lower_kept_cfg"),{validate}=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
const keyOK=k=>typeof k==="string"&&/^(0|[1-9a-f][0-9a-f]{0,31})$/.test(k);
function link(records,root){
 need(Array.isArray(records)&&records.length>0&&records.length<=1000&&keyOK(root),"link input");
 const byKey=new Map();
 for(const x of records){
  need(x&&x.rung==="hf-u8"&&keyOK(x.itemKey)&&!byKey.has(x.itemKey),"same-run unique item key");
  need(typeof x.name==="string"&&typeof x.body==="string"&&typeof x.table==="string","body identity");
  byKey.set(x.itemKey,x);
 }
 const bodies=new Map(),queue=[root];
 for(let i=0;i<queue.length;i++){
  const key=queue[i];if(bodies.has(key))continue;
  const x=byKey.get(key);need(x,"missing direct callee "+key);
  const g=lower(x.body,x.table,{linked:true});bodies.set(key,g);
  for(const call of g.calls){need(byKey.has(call.key),"unresolved direct callee "+call.key);if(!bodies.has(call.key))queue.push(call.key)}
  need(queue.length<=10000,"link discovery budget");
 }
 // Each function owns a local register chart, embedded in the common
 // max-width register carrier. Native call semantics save the caller,
 // clear the callee, pass argument in r0 and restore result on return.
 // Entry phi transports r0 to original Blaze argument local _1.
 const entries=new Map();let cursor=2,registers=2;
 for(const [key,g] of bodies){entries.set(key,cursor);cursor+=1+g.rows.length;registers=Math.max(registers,g.registers)}
 need(cursor<=10000,"linked row cap");
 const edge=(target=0,phi=[])=>({target,phi});
 const row=(op,dst=0,a=0,yes=edge(),no=edge())=>({op,dst,a,b:0,literal:0,yes,no});
 const rows=[row("call",0,1,edge(entries.get(root)),edge(1)),row("halt")];
 const origins=["link:entry:"+root,"link:halt:"+root],functions=[];
 for(const [key,g] of bodies){
  const entry=entries.get(key),base=entry+1,relocs=new Map(g.calls.map(c=>[c.row,c.key]));
  rows.push(row("jump",0,0,edge(base+g.entry,[[1,0]])));origins.push("link:argument:"+key);
  const shift=e=>edge(base+e.target,e.phi.map(p=>p.slice()));
  for(let i=0;i<g.rows.length;i++){
   const r=g.rows[i];let out={...r,yes:shift(r.yes),no:shift(r.no)};
   if(r.op==="call"){const target=entries.get(relocs.get(i));need(target!==undefined,"missing relocation");out.yes=edge(target)}
   if(r.op==="ret"){out.yes=edge();out.no=edge()}
   rows.push(out);origins.push("item:"+key+":"+g.origins[i]);
  }
  functions.push({key,name:byKey.get(key).name,entry,rows:g.rows.length+1,registers:g.registers});
 }
 return validate({registers,memory:0,args:1,entry:0,rows,origins,functions,root});
}
module.exports={link};
