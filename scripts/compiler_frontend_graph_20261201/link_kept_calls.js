// Link only same-run, source-bound, non-generic direct FnItem calls.
// Reuse the existing scalar CFG adapter and actual recursive valuation backend.
// Extra arguments use reserved fixed-address lanes (internal ABI mailbox).
// The callee consumes and clears them before any original body row executes.
// This is sequential scalar transport, not general source memory/borrowing.
// No guessed item identity, indirect dispatch, unchecked assertion or new VM.
const {lower}=require("./lower_kept_cfg"),G=require("./lower_kept_guarded_array"),{validate}=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
const keyOK=k=>typeof k==="string"&&/^(0|[1-9a-f][0-9a-f]{0,31})$/.test(k);
function link(records,root,{wide=false,pointerBits=null,checkedLoans=false}={}){
 need(!checkedLoans||!wide,"checked local loans use guarded scalar chart");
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
  // Deterministic source-feature admission: never fall back from a
  // failed guarded/loan check into the legacy scalar adapter.
  const guarded=/\b(?:repeat\(|borrow |checked add\(|len _|origin 'o)|\[[_]/.test(x.body);
  const g=wide?lower(x.body,x.table,{linked:true,wide:true,pointerBits}):checkedLoans?G.lower(x.body,x.table,{linked:true,checkedLoans:true,coordinates:x.coordinates}):guarded?G.lower(x.body,x.table,{linked:true}):lower(x.body,x.table,{linked:true});
  bodies.set(key,g);
  for(const call of g.calls){need(byKey.has(call.key),"unresolved direct callee "+call.key);if(!bodies.has(call.key))queue.push(call.key)}
  need(queue.length<=10000,"link discovery budget");
 }
 for(const g of bodies.values())for(const c of g.calls){
  const callee=bodies.get(c.key);need(c.args.length===callee.args,"direct call arity mismatch");
  if(wide){const W=require("./wide_scalar_chart");need(c.argumentTypes.length===callee.sourceArity&&c.argumentTypes.every((t,i)=>W.sameType(t,callee.wordLayout[i+1]))&&W.sameType(c.resultType,callee.wordLayout[0]),"direct wide call signature mismatch")}
 }
 const rootArity=bodies.get(root).args;
 let registers=Math.max(2,rootArity+1),mailbox=0,owned=0,resultMailbox=0;
 for(const g of bodies.values()){registers=Math.max(registers,g.registers);mailbox=Math.max(mailbox,g.args-1);owned=Math.max(owned,g.memory);if(wide)resultMailbox=Math.max(resultMailbox,g.wordLayout[0].lanes.length)}
 // The zero register is outside ALL local/constant/argument charts and
 // never written. No source row can address the mailbox or this register.
 const resultBase=owned+mailbox,memory=resultBase+resultMailbox;need(memory<=4096,"frame and mailbox capacity");
 const zero=registers;if(mailbox||wide)registers++;
 const layouts=new Map();let cursor=Math.max(0,rootArity-1)+2+(wide?2*bodies.get(root).wordLayout[0].lanes.length:0);
 for(const [key,g] of bodies){
  const entry=cursor,entryRows=1+2*Math.max(0,g.args-1),relocs=new Map(g.calls.map(c=>[c.row,c])),returns=new Map((g.returns??[]).map(c=>[c.row,c]));
  cursor+=entryRows;
  const starts=[];
  for(let i=0;i<g.rows.length;i++){starts.push(cursor);cursor+=1+Math.max(0,(relocs.get(i)?.args.length??1)-1)+(wide&&relocs.has(i)?2*relocs.get(i).resultLanes.length+1:0)+(wide&&returns.has(i)?returns.get(i).lanes.length:0)}
  layouts.set(key,{entry,entryRows,starts,relocs,returns,end:cursor});
 }
 need(cursor<=10000,"linked row cap");
 const edge=(target=0,phi=[])=>({target,phi});
 const row=(op,dst=0,a=0,yes=edge(),no=edge())=>({op,dst,a,b:0,literal:0,yes,no});
 const rows=[],origins=[],functions=[],sourceIntervals=[],sourceFaults=[],loanEvents=[];
 function emit(r,o){rows.push(r);origins.push(o)}
 function stores(args,o){for(let i=1;i<args.length;i++)emit(row("store",owned+i-1,args[i],edge(rows.length+1)),o+":arg-store:"+i)}
 function receive(lanes,o){for(let j=0;j<lanes.length;j++){emit(row("load",lanes[j],resultBase+j,edge(rows.length+1)),o+":result-load:"+j);emit(row("store",resultBase+j,zero,edge(rows.length+1)),o+":result-clear:"+j)}}
 const rootArgs=Array.from({length:rootArity},(_,i)=>i+1);
 stores(rootArgs,"link:entry:"+root);
 emit(row("call",0,rootArgs[0]??0,edge(layouts.get(root).entry),edge(rows.length+1)),"link:entry:"+root);
 if(wide)receive(bodies.get(root).wordLayout[0].lanes,"link:root-result");
 emit(row("halt"),"link:halt:"+root);
 for(const [key,g] of bodies){
  const {entry,entryRows,starts,relocs,returns,end}=layouts.get(key);
  need(rows.length===entry,"entry layout");
  // Passing the first argument via the existing native call lane; zero
  // arguments discard that lane. Load every remaining argument and clear
  // the corresponding mailbox slot BEFORE entering the original body.
  emit(g.args?row("jump",0,0,edge(rows.length+1,[[1,0]])):
               row("constant",0,0,edge(rows.length+1)),"link:argument:"+key);
  for(let i=1;i<g.args;i++){
   emit(row("load",i+1,owned+i-1,edge(rows.length+1)),"link:arg-load:"+key+":"+i);
   emit(row("store",owned+i-1,zero,edge(rows.length+1)),"link:arg-clear:"+key+":"+i);
  }
  need(rows.length===entry+entryRows&&rows.length===starts[g.entry],"entry body layout");
  const shift=e=>edge(starts[e.target],e.phi.map(p=>p.slice()));
  for(let i=0;i<g.rows.length;i++){
   need(rows.length===starts[i],"body relocation");
   const r=g.rows[i],o="item:"+key+":"+g.origins[i];
   let out={...r,yes:shift(r.yes),no:shift(r.no)};
   if(r.op==="call"){
    const c=relocs.get(i),target=layouts.get(c?.key)?.entry;need(target!==undefined,"missing relocation");
    stores(c.args,o);out.a=c.args[0]??0;out.yes=edge(target);
    if(owned){out.op="callLocal";out.b=owned};
   }
   if(wide&&r.op==="call"){
    const c=relocs.get(i),resume=out.no;
    out.no=edge(rows.length+1);emit(out,o);receive(c.resultLanes,o);
    emit(row("jump",0,0,resume),o+":result-publish");continue;
   }
   if(r.op==="ret"){
    if(wide){const t=returns.get(i);need(t,"wide return layout");for(let j=0;j<t.lanes.length;j++)emit(row("store",resultBase+j,t.lanes[j],edge(rows.length+1)),o+":result-store:"+j);out.a=zero}
    out.yes=edge();out.no=edge()
   }
   emit(out,o);
  }
  need(rows.length===end,"body extent");
  if(wide)for(const f of g.sourceFaults??[])sourceFaults.push({...f,row:starts[f.row],origin:"item:"+key+":"+f.origin});
  if(wide)for(const v of g.sourceIntervals)sourceIntervals.push({...v,origin:"item:"+key+":"+v.origin,start:starts[v.start],end:v.end===g.rows.length?end:starts[v.end]});
  if(checkedLoans)for(const e of g.loanEvents)loanEvents.push({...e,itemKey:key,row:starts[e.row],origin:"item:"+key+":"+e.origin});
  functions.push({key,name:byKey.get(key).name,entry,rows:end-entry,registers:g.registers,args:g.args,memory:g.memory});
 }
 return validate({registers,memory,args:rootArity,entry:0,rows,origins,functions,root,ownedMemory:owned,mailbox,...(checkedLoans?{loanEvents}:{}),...(wide?{resultMailbox,wordLayout:bodies.get(root).wordLayout,sourceArity:bodies.get(root).sourceArity,sourceIntervals,sourceFaults}:{})});
}
module.exports={link};
