// Strict sequential subset of the actual retained Blaze array BodyRef.
// Reuses typed CFG wire and original finite valuation rule compiler.
// No loops/joins, references, arbitrary usize arithmetic or heap semantics.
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
 let array=-1,extent=0;
 const tuple=new Map(),units=new Set();
 for(let i=0;i<locals.length;i++){const t=locals[i];if(u8(t)||size(t)||bool(t))continue;
  const a=types.get(t)?.match(/^Array\(PTy\((\d+)\), PTy\((\d+)\)\)$/)||types.get(t)?.match(/^array t(\d+) t(\d+)$/);
  if(a){need(array<0&&u8(+a[1]),"one local u8 array");const n=types.get(+a[2])?.match(/^ConstValue \{ ty: PTy\((\d+)\), bits: (\d+) \}$/)||types.get(+a[2])?.match(/^constvalue t(\d+) 0x([0-9a-f]+)$/);
   // Debug ConstValue decimal is the current captured table grammar.
   need(n&&size(+n[1]),"array extent type");extent=types.get(+a[2]).startsWith("constvalue")?parseInt(n[2],16):+n[2];
   need(Number.isInteger(extent)&&extent>=0&&extent<=255,"bounded usize extent");array=i;continue}
  const m=tup(t);need(m,"unsupported local type");
  if(+m[2]===0){units.add(i);continue}
  const v=lists.get(+m[1]),f=lists.get(+m[1]+1);need(+m[2]===2&&u8(v)&&bool(f),"checked tuple type");tuple.set(i,{v,f});
 }
 need(array>args,"missing local array");
 constants.forEach(c=>need(u8(c.ty)||size(c.ty),"constant type"));
 const R=locals.length,guardScratch=R+constants.length,operandScratch=guardScratch+1;
 const rows=[],origins=[],init=new Set(Array.from({length:args},(_,i)=>i+1)),lengths=new Set(),proved=new Set();
 let arrayInit=false,origin="constant";
 const edge=(target=0,phi=[])=>({target,phi});
 function emit(op,dst=0,a=0,b=0,literal=0,phi=[]){rows.push({op,dst,a,b,literal,yes:edge(rows.length+1,phi),no:edge()});origins.push(origin);need(rows.length<=10000,"row cap")}
 function kill(i){init.delete(i);lengths.delete(i);proved.delete(i);if(i===array){arrayInit=false;lengths.clear();proved.clear()}}
 function write(i){kill(i);init.add(i)}
 function read(i,pred){need(init.has(i)&&pred(locals[i]),"uninitialized or mistyped local");return i}
 function operand(s,pred){
  let m=s.match(/^copy _(\d+)$/);if(m)return read(local(m[1]),pred);
  m=s.match(/^const c(\d+)$/);need(m,"scalar copy operand");const c=cn(m[1]);need(pred(constants[c].ty),"constant operand type");return R+c;
 }
 function index(s){const i=read(local(s),size);need(arrayInit&&proved.has(i),"index lacks matching current bounds guard");return i}
 function fromArray(s,d){const m=s.match(/^copy _(\d+)\[_(\d+)\]$/);if(!m)return false;
  need(local(m[1])===array,"array base");emit("loadIndexed",d,index(m[2]),0,extent);return true}
 constants.forEach((c,i)=>emit("constant",R+i,0,0,c.v));
 for(let bi=0;bi<blocks.length;bi++){
  const lines=blocks[bi];need(lines.length>0,"empty block");
  for(let i=0;i<lines.length;i++){
   let s=lines[i],m;origin="blaze:bb"+bi+":"+i;
   if((m=s.match(/^(live|dead) _(\d+)$/))){kill(local(m[2]));emit("jump");continue}
   if((m=s.match(/^_(\d+) = repeat\(const c(\d+), c(\d+)\)$/))){
    const d=local(m[1]),v=cn(m[2]),n=cn(m[3]);need(d===array&&u8(constants[v].ty)&&size(constants[n].ty)&&constants[n].v===extent,"array repeat extent");
    kill(array);arrayInit=true;for(let j=0;j<extent;j++)emit("store",j,R+v);if(!extent)emit("jump");continue}
   if((m=s.match(/^_(\d+) = len _(\d+)$/))){
    const d=local(m[1]);need(local(m[2])===array&&arrayInit&&size(locals[d]),"array len");write(d);lengths.add(d);emit("constant",d,0,0,extent);continue}
   if((m=s.match(/^_(\d+) = lt\(copy _(\d+), copy _(\d+)\)$/))){
    const d=local(m[1]),idx=read(local(m[2]),size),len=read(local(m[3]),size);
    const guard=lines[i+1]?.match(/^assert move _(\d+) == true, bounds\(copy _(\d+), copy _(\d+)\) then bb(\d+) unwind continue$/);
    need(bool(locals[d])&&arrayInit&&lengths.has(len)&&guard&&i+2===lines.length&&+guard[1]===d&&+guard[2]===len&&+guard[3]===idx&&+guard[4]===bi+1&&bi+1<blocks.length,"exact bounds assertion");
    kill(d);proved.add(idx);emit("loadIndexed",guardScratch,idx,0,extent);i++;continue}
   if((m=s.match(/^_(\d+)\[_(\d+)\] = (.+)$/))){
    need(local(m[1])===array,"store base");const idx=index(m[2]);emit("storeIndexed",0,operand(m[3],u8),idx,extent);continue}
   if((m=s.match(/^_(\d+) = checked add\((.+), (.+)\)$/))){
    const d=local(m[1]),t=tuple.get(d),guard=lines[i+1]?.match(/^assert copy _(\d+)\.1:t(\d+) == false, overflow_add\((.+), (.+)\) then bb(\d+) unwind continue$/);
    need(t&&guard&&i+2===lines.length&&+guard[1]===d&&+guard[2]===t.f&&guard[3]===m[2]&&guard[4]===m[3]&&+guard[5]===bi+1&&bi+1<blocks.length,"exact overflow assertion");
    const x=fromArray(m[2],operandScratch)?operandScratch:operand(m[2],u8),y=operand(m[3],u8);
    write(d);emit("checkedAdd",d,x,y);i++;continue}
   if((m=s.match(/^_(\d+) = copy _(\d+)\.0:t(\d+)$/))){
    const d=local(m[1]),x=local(m[2]);need(u8(locals[d])&&tuple.get(x)?.v===+m[3]&&init.has(x),"checked result projection");write(d);emit("jump",0,0,0,0,[[d,x]]);continue}
   if((m=s.match(/^_(\d+) = tuple t(\d+)\(\)$/))){
    const d=local(m[1]);need(units.has(d)&&locals[d]===+m[2],"unit tuple");write(d);emit("jump");continue}
   if((m=s.match(/^_(\d+) = cast int_to_int\(copy _(\d+)\) as t(\d+)$/))){
    const d=local(m[1]),x=read(local(m[2]),u8);need(size(locals[d])&&locals[d]===+m[3],"bounded widening");write(d);emit("jump",0,0,0,0,[[d,x]]);continue}
   if((m=s.match(/^_(\d+) = (.+)$/))){
    const d=local(m[1]);need(u8(locals[d])||size(locals[d]),"scalar destination");
    if(u8(locals[d])&&fromArray(m[2],d)){write(d);continue}
    const x=operand(m[2],u8(locals[d])?u8:size);write(d);emit("jump",0,0,0,0,[[d,x]]);continue}
   if(s==="return"){need(bi+1===blocks.length&&i+1===lines.length&&init.has(0),"terminal return");emit("halt");rows.at(-1).yes=edge();continue}
   if((m=s.match(/^goto bb(\d+)$/))){need(+m[1]===bi+1&&bi+1<blocks.length&&i+1===lines.length,"sequential goto");emit("jump");continue}
   throw Error("unsupported guarded array statement: "+s);
  }
  need(/^(assert |goto bb|return$)/.test(lines.at(-1)),"block terminator");
 }
 need(rows.at(-1)?.op==="halt","missing return");
 return validate({registers:operandScratch+1,memory:extent,args,entry:0,rows,origins});
}
module.exports={lower};
