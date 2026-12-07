// Guarded CFG subset of the actual retained Blaze array BodyRef.
// Reuses typed CFG wire and original finite valuation rule compiler.
// CFG joins/loops use must facts; disjoint local arrays own fixed regions.
// No references, arbitrary usize arithmetic or heap semantics.
// Bounds assertion is an indexed read into a PRIVATE, unobserved scratch
// (all array cells initialized); its fault precedes the original access.
const {validate}=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
function lower(body,table){
 need(typeof body==="string"&&body.length<=1048576&&typeof table==="string"&&table.length<=1048576,"body bounds");
 const types=new Map(),lists=new Map(),locals=[],constants=[],blocks=[];
 const put=(m,k,v)=>{need(!m.has(k),"duplicate portable coordinate");m.set(k,v)};
 for(const l of table.split(/\r?\n/)){if(!l.trim())continue;
  let m=l.match(/^t(\d+) (.+)$/);if(m){put(types,+m[1],m[2]);continue}
  m=l.match(/^l(\d+) PTy\((\d+)\)$/);need(m,"portable table row");put(lists,+m[1],+m[2]);
 }
 let listBase=null,overlay=false,current=null,args=0;
 for(const raw of body.split(/\r?\n/)){if(!raw.trim())continue;let m;
  if((m=raw.match(/^bb(\d+):$/))){need(+m[1]===blocks.length,"sequential block numbering");current=[];blocks.push(current);continue}
  if(current){m=raw.match(/^  (.+?)(?: @(\d+)\.\.(\d+))?$/);need(m&&!m[1].includes(" ; "),"statement or annotation");current.push(m[1]);continue}
  if((m=raw.match(/^types t\d+ l(\d+)$/))){need(listBase===null&&!locals.length,"overlay order");listBase=+m[1];continue}
  if(/^tylists(?: t\d+)+$/.test(raw)){need(listBase!==null&&!overlay&&!locals.length,"overlay lists");overlay=true;
   raw.slice(8).trim().split(/ +/).forEach((t,i)=>put(lists,listBase+i,+t.slice(1)));continue}
  if((m=raw.match(/^ty t(\d+) = (.+)$/))){need(listBase!==null&&!locals.length,"overlay type order");put(types,+m[1],m[2]);continue}
  if((m=raw.match(/^local _(\d+): t(\d+) (return|arg \d+|binding pat\d+|temp e\d+ value)(?: mut)?$/))){
   need(+m[1]===locals.length&&locals.length<256&&types.has(+m[2]),"local declaration");
   if(!locals.length)need(m[3]==="return","return local");
   else if(m[3].startsWith("arg ")){need(locals.length===args+1&&m[3]==="arg "+args,"argument order");args++}
   else need(m[3]!=="return","duplicate return");
   locals.push(+m[2]);continue}
  if((m=raw.match(/^const c(\d+) = scalar 0x([0-9a-f]+): t(\d+)$/))){
   need(+m[1]===constants.length&&m[2].length<=2&&constants.length<256,"bounded constant");constants.push({v:parseInt(m[2],16),ty:+m[3]});continue}
  throw Error("unsupported declaration: "+raw);
 }
 const u8=t=>["Uint(U8)","u8"].includes(types.get(t)),size=t=>["Uint(Usize)","usize"].includes(types.get(t)),bool=t=>["Bool","bool"].includes(types.get(t));
 const tup=t=>types.get(t)?.match(/^Tuple\(List \{ start: (\d+), len: (\d+) \}\)$/)||types.get(t)?.match(/^tuple <(\d+),(\d+)>$/);
 const local=x=>{const n=+x;need(Number.isSafeInteger(n)&&n>=0&&n<locals.length,"local index");return n};
 const cn=x=>{const n=+x;need(Number.isSafeInteger(n)&&n>=0&&n<constants.length,"constant index");return n};
 need(locals.length>args&&blocks.length>0&&blocks.length<=256&&locals.slice(0,args+1).every(u8),"scalar signature");
 const arrays=new Map();let memory=0;
 const tuple=new Map(),units=new Set();
 for(let i=0;i<locals.length;i++){const t=locals[i];if(u8(t)||size(t)||bool(t))continue;
  const a=types.get(t)?.match(/^Array\(PTy\((\d+)\), PTy\((\d+)\)\)$/)||types.get(t)?.match(/^array t(\d+) t(\d+)$/);
  if(a){need(i>args&&u8(+a[1]),"local u8 array");const n=types.get(+a[2])?.match(/^ConstValue \{ ty: PTy\((\d+)\), bits: (\d+) \}$/)||types.get(+a[2])?.match(/^constvalue t(\d+) 0x([0-9a-f]+)$/);
   // Debug ConstValue decimal is the current captured table grammar.
   need(n&&size(+n[1]),"array extent type");const extent=types.get(+a[2]).startsWith("constvalue")?parseInt(n[2],16):+n[2];
   need(Number.isInteger(extent)&&extent>=0&&extent<=255,"bounded usize extent");need(memory+extent<=4096,"array carrier cap");arrays.set(i,{base:memory,extent});memory+=extent;continue}
  const m=tup(t);need(m,"unsupported local type");
  if(+m[2]===0){units.add(i);continue}
  const v=lists.get(+m[1]),f=lists.get(+m[1]+1);need(+m[2]===2&&u8(v)&&bool(f),"checked tuple type");tuple.set(i,{v,f});
 }
 need(arrays.size>0,"missing local array");
 constants.forEach(c=>need(u8(c.ty)||size(c.ty),"constant type"));
 const R=locals.length,guardScratch=R+constants.length,operandScratch=guardScratch+1;
 // Facts are finite positive permissions. Join is intersection, never a
 // union or a guessed representative. An object-qualified length or bound
 // must refer to the current initialization of that same object.
 const empty=()=>({init:new Set(),lengths:new Set(),proved:new Set()});
 const clone=f=>Object.fromEntries(Object.entries(f).map(([k,v])=>[k,new Set(v)]));
 const meet=(a,b)=>Object.fromEntries(Object.keys(a).map(k=>[k,new Set([...a[k]].filter(x=>b[k].has(x)))]));
 const eq=(a,b)=>Object.keys(a).every(k=>a[k].size===b[k].size&&[...a[k]].every(x=>b[k].has(x)));
 const key=(object,i)=>object+":"+i;
 const initial=empty();for(let i=1;i<=args;i++)initial.init.add(i);
 const edge=(target=0,phi=[])=>({target,phi});
 const row=(op,dst=0,a=0,b=0,literal=0,yes=edge(),no=edge())=>({op,dst,a,b,literal,yes,no});
 // Each block is compiled from its entry facts. Relocations retain block
 // identity until ALL entry facts converge, then receive actual row PCs.
 function transfer(bi,entry){
  const f=clone(entry),rows=[],origins=[];let origin="",targets=null;
  function emit(op,dst=0,a=0,b=0,literal=0,phi=[]){rows.push(row(op,dst,a,b,literal,edge(rows.length+1,phi)));origins.push(origin);need(rows.length<=10000,"row cap")}
  function end(ts){need(!targets&&ts.every(t=>Number.isInteger(t)&&t>=0&&t<blocks.length),"block edge");targets=ts}
  function kill(i){f.init.delete(i);for(const set of [f.lengths,f.proved])for(const k of set){const [a,j]=k.split(":").map(Number);if(j===i||a===i)set.delete(k)}}
  function write(i){kill(i);f.init.add(i)}
  function read(i,pred){need(f.init.has(i)&&pred(locals[i]),"uninitialized or mistyped local at "+origin);return i}
  function operand(s,pred){
   let m=s.match(/^copy _(\d+)$/);if(m)return read(local(m[1]),pred);
   m=s.match(/^const c(\d+)$/);need(m,"scalar copy operand");const c=cn(m[1]);need(pred(constants[c].ty),"constant operand type");return R+c;
  }
  function region(i){const a=arrays.get(i);need(a&&f.init.has(i),"uninitialized array at "+origin);return a}
  function index(a,s){const i=read(local(s),size);need(f.proved.has(key(a,i)),"index lacks matching current bounds guard at "+origin);return i}
  function fromArray(s,d){const m=s.match(/^copy _(\d+)\[_(\d+)\]$/);if(!m)return false;
   const a=local(m[1]),r=region(a);emit("loadIndexed",d,index(a,m[2]),r.base,r.extent);return true}
  const lines=blocks[bi];need(lines.length>0,"empty block");
  for(let i=0;i<lines.length;i++){
   let s=lines[i],m;origin="blaze:bb"+bi+":"+i;need(!targets,"statement after terminator");
   if((m=s.match(/^(live|dead) _(\d+)$/))){kill(local(m[2]));emit("jump");continue}
   if((m=s.match(/^_(\d+) = repeat\(const c(\d+), c(\d+)\)$/))){
    const d=local(m[1]),v=cn(m[2]),n=cn(m[3]),r=arrays.get(d);
    need(r&&u8(constants[v].ty)&&size(constants[n].ty)&&constants[n].v===r.extent,"array repeat extent");
    write(d);for(let j=0;j<r.extent;j++)emit("store",r.base+j,R+v);if(!r.extent)emit("jump");continue}
   if((m=s.match(/^_(\d+) = len _(\d+)$/))){
    const d=local(m[1]),a=local(m[2]),r=region(a);need(size(locals[d]),"array len");
    write(d);f.lengths.add(key(a,d));emit("constant",d,0,0,r.extent);continue}
   if((m=s.match(/^_(\d+) = lt\(copy _(\d+), copy _(\d+)\)$/))){
    const d=local(m[1]),idx=read(local(m[2]),size),len=read(local(m[3]),size);
    const guard=lines[i+1]?.match(/^assert move _(\d+) == true, bounds\(copy _(\d+), copy _(\d+)\) then bb(\d+) unwind continue$/);
    const owners=[...arrays.keys()].filter(a=>f.lengths.has(key(a,len)));
    need(bool(locals[d])&&owners.length===1&&guard&&i+2===lines.length&&+guard[1]===d&&+guard[2]===len&&+guard[3]===idx,"exact bounds assertion");
    const a=owners[0],r=region(a);kill(d);f.proved.add(key(a,idx));
    emit("loadIndexed",guardScratch,idx,r.base,r.extent);end([+guard[4]]);i++;continue}
   if((m=s.match(/^_(\d+)\[_(\d+)\] = (.+)$/))){
    const a=local(m[1]),r=region(a),idx=index(a,m[2]);emit("storeIndexed",r.base,operand(m[3],u8),idx,r.extent);continue}
   if((m=s.match(/^_(\d+) = checked add\((.+), (.+)\)$/))){
    const d=local(m[1]),t=tuple.get(d),guard=lines[i+1]?.match(/^assert copy _(\d+)\.1:t(\d+) == false, overflow_add\((.+), (.+)\) then bb(\d+) unwind continue$/);
    need(t&&guard&&i+2===lines.length&&+guard[1]===d&&+guard[2]===t.f&&guard[3]===m[2]&&guard[4]===m[3],"exact overflow assertion");
    const x=fromArray(m[2],operandScratch)?operandScratch:operand(m[2],u8),y=operand(m[3],u8);
    write(d);emit("checkedAdd",d,x,y);end([+guard[5]]);i++;continue}
   if((m=s.match(/^_(\d+) = copy _(\d+)\.0:t(\d+)$/))){
    const d=local(m[1]),x=local(m[2]);need(u8(locals[d])&&tuple.get(x)?.v===+m[3]&&f.init.has(x),"checked result projection");write(d);emit("jump",0,0,0,0,[[d,x]]);continue}
   if((m=s.match(/^_(\d+) = tuple t(\d+)\(\)$/))){
    const d=local(m[1]);need(units.has(d)&&locals[d]===+m[2],"unit tuple");write(d);emit("jump");continue}
   if((m=s.match(/^_(\d+) = cast int_to_int\(copy _(\d+)\) as t(\d+)$/))){
    const d=local(m[1]),x=read(local(m[2]),u8);need(size(locals[d])&&locals[d]===+m[3],"bounded widening");write(d);emit("jump",0,0,0,0,[[d,x]]);continue}
   if((m=s.match(/^_(\d+) = add\((.+), (.+)\)$/))){
    const d=local(m[1]);need(u8(locals[d]),"wrapping add type");
    const x=operand(m[2],u8),y=operand(m[3],u8);write(d);emit("add",d,x,y);continue}
   if((m=s.match(/^_(\d+) = (.+)$/))){
    const d=local(m[1]);need(u8(locals[d])||size(locals[d]),"scalar destination");
    if(u8(locals[d])&&fromArray(m[2],d)){write(d);continue}
    const x=operand(m[2],u8(locals[d])?u8:size);write(d);emit("jump",0,0,0,0,[[d,x]]);continue}
   if(s==="return"){need(i+1===lines.length&&f.init.has(0),"terminal return");emit("halt");end([]);continue}
   if((m=s.match(/^goto bb(\d+)$/))){need(i+1===lines.length,"goto terminator");emit("jump");end([+m[1]]);continue}
   if((m=s.match(/^switch (.+) \[0 -> bb(\d+)\] else bb(\d+)$/))){
    need(i+1===lines.length,"switch terminator");emit("branchZero",0,operand(m[1],u8));end([+m[2],+m[3]]);continue}
   throw Error("unsupported guarded array statement: "+s);
  }
  need(targets!==null,"block terminator");return {f,rows,origins,targets};
 }
 // First-arrival facts are an upper approximation of the eventual must
 // facts. Each subsequent predecessor can only remove a fact. Recheck
 // the ENTIRE block whenever its entry shrinks, including back edges.
 const entries=new Map([[0,initial]]),out=new Map(),queue=[0],pending=new Set(queue);
 let iterations=0;
 for(let h=0;h<queue.length;h++){
  need(++iterations<=100000,"must analysis budget");const b=queue[h];pending.delete(b);
  const t=transfer(b,entries.get(b));out.set(b,t);
  for(const dest of t.targets){
   const old=entries.get(dest),next=old?meet(old,t.f):clone(t.f);
   if(!old||!eq(old,next)){entries.set(dest,next);if(!pending.has(dest)){queue.push(dest);pending.add(dest)}}
  }
 }
 // Conservatively refuse unsupported unreachable blocks rather than
 // silently erase original source material from the accepted subset.
 need(out.size===blocks.length,"unreachable block outside admitted subset");
 const rows=[],origins=[],starts=[];
 constants.forEach((c,i)=>{rows.push(row("constant",R+i,0,0,c.v,edge(i+1)));origins.push("constant")});
 let cursor=rows.length;for(let b=0;b<blocks.length;b++){starts[b]=cursor;cursor+=out.get(b).rows.length}
 need(cursor<=10000,"CFG row cap");
 for(let b=0;b<blocks.length;b++){
  const t=out.get(b),base=starts[b];
  for(let j=0;j<t.rows.length;j++){
   const x=t.rows[j],last=j===t.rows.length-1;
   const yes=last?edge(t.targets.length?starts[t.targets[0]]:0,x.yes.phi):edge(base+x.yes.target,x.yes.phi);
   const no=last&&t.targets.length===2?edge(starts[t.targets[1]]):edge();
   rows.push({...x,yes,no});origins.push(t.origins[j]);
  }
 }
 return validate({registers:operandScratch+1,memory,args,entry:0,rows,origins});
}
module.exports={lower};
