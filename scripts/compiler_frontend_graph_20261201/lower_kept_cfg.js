// Strict subset of Blaze D119's actual printed, verified Kept BodyRef.
// The raw record and its type table remain the authority; this readout is
// admitted only within the captured manifest. No parser of arbitrary Rust.
const {validate}=require("./cfg_wire"),Wide=require("./wide_scalar_chart");
const {blockLabel,blockChart}=require("./bodyref_coordinates");
const need=(b,m)=>{if(!b)throw Error(m)};
function lower(body,table,{linked=false,guarded=false,wide=false,pointerBits=null}={}){
 need(!wide||!guarded,"wide guarded memory ABI not yet admitted");
 need(typeof body==="string"&&body.length<=1048576&&typeof table==="string"&&table.length<=1048576,"body bounds");
 const types=new Map(),typeRows=new Map(),lists=new Map(),locals=[],localTypes=[],constants=[],blocks=new Map();
 for(const l of table.split(/\r?\n/)){
  if(!l.trim())continue;
  let m=l.match(/^t(\d+) (.+)$/);
  if(m){need(!types.has(+m[1]),"duplicate type");types.set(+m[1],m[2]==="Uint(U8)");typeRows.set(+m[1],m[2]);continue}
  m=l.match(/^l(\d+) PTy\((\d+)\)$/);if(m){need(!lists.has(+m[1]),"duplicate list entry");lists.set(+m[1],+m[2]);continue}
  need(!guarded&&/^l\d+ .+$/.test(l),"type table row");
 }
 let current=null,args=0,header=false,listBase=0,listOverlay=false;
 const small=(s,cap)=>{let n=Number(s);need(Number.isSafeInteger(n)&&n>=0&&n<=cap,"index bound");return n};
 function type(id){let k=types.get(small(id,1000000));need(k!==undefined,"unknown type")}
 function u8(id){need(types.get(small(id,1000000))===true,"not a resolved u8 type")}
 function scalar(id,seen=new Set()){
  type(id);id=+id;need(!seen.has(id)&&seen.size<32,"recursive or excessively deep value type");
  const next=new Set([...seen,id]),name=typeRows.get(id);
  const tuple=name.match(/^Tuple\(List \{ start: (\d+), len: (\d+) \}\)$/)||name.match(/^tuple <(\d+),(\d+)>$/);
  if(wide&&tuple&&+tuple[2]>0){
   const start=small(tuple[1],1000000),n=small(tuple[2],256),fields=[];
   for(let j=0;j<n;j++){const t=lists.get(start+j);need(t!==undefined,"tuple field type");const f=scalar(t,next);need(!f.never,"uninhabited tuple field");fields.push(f)}
   const width=fields.reduce((v,f)=>v+f.width,0);need(width<=4096,"tuple chart capacity");
   return {width,signed:false,bool:false,fields};
  }
  const a=name.match(/^Array\(PTy\((\d+)\), PTy\((\d+)\)\)$/)||name.match(/^array t(\d+) t(\d+)$/);
  if(!a)return Wide.scalar(name,pointerBits);
  need(wide,"wide array type");const elemName=typeRows.get(+a[1]),length=typeRows.get(+a[2]);
  const elem=Wide.scalar(elemName,pointerBits),n=length?.match(/^ConstValue \{ ty: PTy\((\d+)\), bits: (\d+) \}$/)||length?.match(/^constvalue t(\d+) 0x([0-9a-f]+)$/);
  need(elem.width>0&&n,"scalar array element and extent");
  const extentType=Wide.scalar(typeRows.get(+n[1]),pointerBits);need(extentType.pointer&&!extentType.signed,"array extent usize");
  const extent=Number(length.startsWith("constvalue")?BigInt("0x"+n[2]):BigInt(n[2]));
  need(Number.isInteger(extent)&&extent>=0&&extent<=255&&extent*elem.width<=4096,"array chart capacity");
  return {width:extent*elem.width,signed:false,bool:false,array:{elem,extent}};
 }
 for(const raw of body.split(/\r?\n/)){
  if(!raw.trim())continue;
  let m=raw.match(/^bb(\d+):$/);
  if(m){let id=blockLabel(m[1]);need(!blocks.has(id),"duplicate block");current=[];blocks.set(id,current);continue}
  if(current!==null){
   m=raw.match(/^  (.+?)(?: @(\d+)\.\.(\d+))?$/);need(m&&!m[1].includes(" ; "),"statement or lifetime annotation");
   current.push({s:m[1],origin:m[2]===undefined?"unspanned":m[2]+".."+m[3]});continue;
  }
  if((m=raw.match(/^types t\d+ l(\d+)$/))){need(!header&&!locals.length,"type header order");header=true;listBase=+m[1];continue}
  if(/^tylists(?: t\d+)+$/.test(raw)){need(header&&!locals.length&&!listOverlay,"type lists order");listOverlay=true;raw.slice(8).trim().split(/ +/).forEach((t,i)=>{need(!lists.has(listBase+i),"overlay list collision");lists.set(listBase+i,+t.slice(1))});continue}
  m=raw.match(/^ty t(\d+) = (.+)$/);
  if(m){need(header&&!locals.length,"overlay order");let i=small(m[1],1000000);need(!types.has(i),"overlay collision");types.set(i,m[2]==="u8");typeRows.set(i,m[2]);continue}
  m=raw.match(/^local _(\d+): t(\d+) (return|arg \d+|binding pat\d+|temp e\d+ value)(?: mut)?$/);
  if(m){need(+m[1]===locals.length&&locals.length<256,"local order");type(m[2]);
   let kind=m[3];if(!locals.length)need(kind==="return","return local");
   else if(kind.startsWith("arg ")){need(locals.length===args+1&&kind==="arg "+args,"argument order");args++}
   else need(kind!=="return","second return");
   locals.push(kind);localTypes.push(+m[2]);continue;
  }
  m=raw.match(/^const c(\d+) = scalar 0x([0-9a-f]+): t(\d+)$/);
  if(m){need(+m[1]===constants.length&&constants.length<256&&m[2].length<=(wide?32:2),"constant row");
   if(wide){const t=scalar(m[3]),value=BigInt("0x"+m[2]);need(!t.array&&!t.fields&&!t.never&&value<(1n<<BigInt(t.width)),"wide constant range");constants.push({type:t,value})}
   else{u8(m[3]);constants.push(parseInt(m[2],16))}continue}
  throw Error("unsupported declaration: "+raw);
 }
 need(locals.length&&blocks.size&&blocks.has(0),"missing body");
 const chart=blockChart(blocks),target=chart.target;
 need(blocks.size<=1024,"block count");
 const tuples=new Map(),tupleDefs=new Set();
 const checkedLocals=new Set(chart.blocks.flatMap(lines=>lines.map(x=>x.s.match(/^_(\d+) = checked (?:add|sub|mul)\(/)?.[1]).filter(x=>x!==undefined).map(Number)));
 if(guarded||wide){
  for(let i=0;i<localTypes.length;i++){
   const ty=localTypes[i];if(types.get(ty)===true)continue;
   const m=typeRows.get(ty)?.match(/^Tuple\(List \{ start: (\d+), len: 2 \}\)$/)||typeRows.get(ty)?.match(/^tuple <(\d+),2>$/);
   if(wide&&!checkedLocals.has(i)){scalar(ty);continue}
   need(i>args&&m,"guarded non-scalar local");
   const start=+m[1],value=lists.get(start),flag=lists.get(start+1);
   need((wide?Wide.isInt(scalar(value)):types.get(value)===true)&&["Bool","bool"].includes(typeRows.get(flag)),"checked tuple type");
   tuples.set(i,{value,flag});
  }
 }else if(linked){localTypes.forEach(u8)}
 if(wide){localTypes.forEach((t,i)=>scalar(tuples.get(i)?.value??t));
  need(localTypes.slice(1,args+1).every(t=>!scalar(t).never),"uninhabited argument");
 }
 const R=locals.length,parsed=new Map(),totalRef={value:0};
 const local=s=>{let i=small(s,R-1);return i};
 function operand(s){
  const indexed=wide&&s.match(/^copy _(\d+)\[_(\d+)\]$/);if(indexed){const reg=local(indexed[1]),index=local(indexed[2]);need(scalar(localTypes[reg]).array&&scalar(localTypes[index]).pointer&&!scalar(localTypes[index]).signed,"array index type");return {reg,index,move:false,constant:false}}
  const projected=wide&&s.match(/^copy _(\d+)\.([0-9]+):t(\d+)$/);
  if(projected&&!tuples.has(local(projected[1]))){
   const reg=local(projected[1]),ty=typeRows.get(localTypes[reg]),m=ty.match(/^Tuple\(List \{ start: (\d+), len: (\d+) \}\)$/)||ty.match(/^tuple <(\d+),(\d+)>$/);
   need(m&&+projected[2]<+m[2]&&lists.get(+m[1]+ +projected[2])===+projected[3],"tuple projection type");
   return {reg,field:+projected[2],move:false,constant:false};
  }
  let field=s.match(/^copy _([0-9]+)\.0:t(\d+)$/);if(field){const li=local(field[1]);
   if(guarded||wide)need(tuples.has(li)&&tuples.get(li).value===+field[2],"checked value projection");
   else need(!linked,"projected operand in linked body");
   return {reg:li,move:false,constant:false};}
  let m=s.match(/^(copy|move) _(\d+)$/);if(m){const li=local(m[2]);if(wide){need(!tuples.has(li),"unprojected wide checked tuple");need(!scalar(localTypes[li]).never,"uninhabited operand")}else u8(localTypes[li]);return {reg:li,move:m[1]==="move",constant:false};}
  m=s.match(/^const c(\d+)$/);need(m&&constants.length,"operand");return {reg:R+small(m[1],constants.length-1),move:false,constant:true};
 }
 for(const [id,lines] of chart.blocks.entries()){
  const original=chart.labels[id];
  need(lines.length>0,"empty block");let rs=[];
  for(let i=0;i<lines.length;i++){
   need(++totalRef.value<=4096,"statement cap");const {s,origin}=lines[i];let m,r;const o="blaze:bb"+original+":"+i+"@"+origin;
   if((m=s.match(/^(?:live|dead) _(\d+)$/)))r={op:"kill",dst:local(m[1]),reads:[]};
   else if((m=s.match(/^fakeread _(\d+)$/)))r={op:"read",reads:[{reg:local(m[1]),move:false,constant:false}]};
   else if((m=s.match(/^_(\d+) = tuple t(\d+)\(\)$/))){
    if(wide){const dst=local(m[1]);need(localTypes[dst]===+m[2]&&scalar(localTypes[dst]).unit,"unit tuple type");r={op:"unit",dst,reads:[]}}
    else{need(!linked&&!guarded,"unsupported tuple initialization");r={op:"nop",reads:[]}}
   }
   else if(wide&&(m=s.match(/^_(\d+) = tuple t(\d+)\((.+)\)$/))){
    const dst=local(m[1]),t=scalar(localTypes[dst]);need(localTypes[dst]===+m[2]&&t.fields,"tuple construction type");
    const reads=m[3].split(", ").map(operand);need(reads.length===t.fields.length,"tuple arity");
    r={op:"tuple",dst,reads};
   }
   else if(wide&&(m=s.match(/^_(\d+)\.([0-9]+):t(\d+) = (.+)$/))){
    const dst=local(m[1]);need(!tuples.has(dst),"checked tuple field write");
    const field=operand("copy _"+m[1]+"."+m[2]+":t"+m[3]);need(field.field!==undefined,"tuple field write");
    const rhs=operand(m[4]);need(!rhs.move||rhs.reg!==dst,"move owner during field update");r={op:"fieldStore",dst,field:field.field,reads:[{reg:dst,move:false,constant:false},rhs]};
   }
   else if(wide&&(m=s.match(/^_(\d+) = checked (add|sub|mul)\((.+), (.+)\)$/))){
    const dst=local(m[1]),t=tuples.get(dst);need(t&&!tupleDefs.has(dst),"unique wide checked tuple");
    const guard=lines[i+1]?.s.match(/^assert copy _(\d+)\.1:t(\d+) == false, overflow_(add|sub|mul)\((.+), (.+)\) then bb(\d+) unwind continue$/);
    need(guard&&i+2===lines.length&&+guard[1]===dst&&+guard[2]===t.flag&&guard[3]===m[2]&&guard[4]===m[3]&&guard[5]===m[4],"adjacent exact wide checked guard");
    need(/^(?:copy _\d+(?:\[_\d+\])?|const c\d+)$/.test(m[3])&&/^(?:copy _\d+(?:\[_\d+\])?|const c\d+)$/.test(m[4]),"wide checked copy/constant operands");
    tupleDefs.add(dst);r={op:({add:"checkedAddWide",sub:"checkedSubWide",mul:"checkedMulWide"})[m[2]],dst,reads:[operand(m[3]),operand(m[4])],targets:[target(guard[6])],guardOrigin:"blaze:bb"+original+":"+(i+1)+"@"+lines[i+1].origin};i++;
   }
   else if(wide&&(m=s.match(/^_(\d+) = repeat\((.+), c(\d+)\)$/))){
    const dst=local(m[1]),t=scalar(localTypes[dst]),n=constants[small(m[3],constants.length-1)];
    need(t.array&&n.type.pointer&&!n.type.signed&&n.value===BigInt(t.array.extent),"exact array repeat extent");
    r={op:"arrayRepeat",dst,reads:[operand(m[2])]};
   }
   else if(wide&&(m=s.match(/^_(\d+) = len _(\d+)$/))){
    const dst=local(m[1]),reg=local(m[2]);need(scalar(localTypes[reg]).array&&scalar(localTypes[dst]).pointer&&!scalar(localTypes[dst]).signed,"array length type");
    r={op:"arrayLen",dst,reads:[{reg,move:false,constant:false}]};
   }
   else if(wide&&(m=s.match(/^_(\d+)\[_(\d+)\] = (.+)$/))){
    const dst=local(m[1]),index=local(m[2]);need(scalar(localTypes[dst]).array&&scalar(localTypes[index]).pointer&&!scalar(localTypes[index]).signed,"array store index");
    r={op:"arrayStore",dst,reads:[{reg:dst,move:false,constant:false},{reg:index,move:false,constant:false},operand(m[3])]};
   }
   else if(wide&&(m=s.match(/^_(\d+) = (eq|ne|lt|le|gt|ge)\((.+), (.+)\)$/))){
    r={op:"compare",comparison:m[2],dst:local(m[1]),reads:[operand(m[3]),operand(m[4])]};
   }
   else if(wide&&(m=s.match(/^_(\d+) = (div|rem|shl|shr|bitand|bitor|bitxor)\((.+), (.+)\)$/))){
    r={op:m[2],dst:local(m[1]),reads:[operand(m[3]),operand(m[4])]};
   }
   else if(wide&&(m=s.match(/^_(\d+) = cast int_to_int\((.+)\) as t(\d+)$/))){
    const dst=local(m[1]);need(localTypes[dst]===+m[3],"integer cast destination type");
    r={op:"cast",dst,reads:[operand(m[2])]};
   }
   else if(wide&&(m=s.match(/^assert ((?:copy|move) _\d+) == (true|false), (div_zero|rem_zero|overflow_div|overflow_rem|bounds)\(([^()]*)\) then bb(\d+) unwind continue$/))){
    const operands=m[4].split(", ");need(operands.length===(m[3].endsWith("_zero")?1:2),"division assertion operands");
    const payload=operands.map(operand);need(payload.every(x=>!x.move),"assertion payload move");
    r={op:"assertBool",expected:m[2]==="true",reason:m[3],reads:[operand(m[1]),...payload],targets:[target(m[5])],payload:operands};
   }
   else if(wide&&(m=s.match(/^_(\d+) = (add|sub|mul)\((.+), (.+)\)$/))){
    r={op:m[2],dst:local(m[1]),reads:[operand(m[3]),operand(m[4])]};
   }
   else if((m=s.match(/^_(\d+) = (checked )?add\((.+), (.+)\)$/))){
    need(!wide,"checked wide arithmetic requires exact fault and assertion transport");
    if(m[2]&&guarded){
     const dst=local(m[1]),t=tuples.get(dst);need(t&&!tupleDefs.has(dst),"unique checked tuple");
     const guard=lines[i+1]?.s.match(/^assert copy _(\d+)\.1:t(\d+) == false, overflow_add\((.+), (.+)\) then bb(\d+) unwind continue$/);
     need(guard&&i+2===lines.length&&+guard[1]===dst&&+guard[2]===t.flag&&guard[3]===m[3]&&guard[4]===m[4],"adjacent exact checked guard");
     need(/^copy _\d+$/.test(m[3])&&/^copy _\d+$/.test(m[4]),"checked copy operands");
     tupleDefs.add(dst);r={op:"checkedAdd",dst,reads:[operand(m[3]),operand(m[4])],targets:[target(guard[5])]};i++;
    }else{
    if(m[2])need(!linked,"checked arithmetic needs fault lowering");
    if(m[2])need(lines.some(x=>/^assert copy _\d+\.1:t\d+ == false, overflow_add\(copy _\d+, copy _\d+\) then bb\d+ unwind continue$/.test(x.s)),"checked add assertion");
    r={op:"add",dst:local(m[1]),reads:[operand(m[3]),operand(m[4])]};
    }
   }
   else if((m=s.match(/^assert copy _(\d+)\.1:t\d+ == false, overflow_add\(copy _(\d+), copy _(\d+)\) then bb(\d+) unwind continue$/))){
    need(!wide&&!linked&&!guarded,"unmatched checked assert");local(m[1]);u8(localTypes[local(m[2])]);u8(localTypes[local(m[3])]);r={op:"goto",targets:[target(m[4])],reads:[]};
   }
   else if((m=s.match(/^_(\d+) = (.+)$/)))r={op:"copy",dst:local(m[1]),reads:[operand(m[2])]};
   else if(linked&&(m=s.match(/^call fn k(0|[1-9a-f][0-9a-f]{0,31})<\d+,0>\(([^()]*)\) -> _(\d+) then bb(\d+) unwind continue$/))){
    const reads=m[2]?m[2].split(", ").map(operand):[];
    r={op:"call",callee:m[1],dst:local(m[3]),targets:[target(m[4])],reads};
   }
   else if((m=s.match(/^goto bb(\d+)$/)))r={op:"goto",targets:[target(m[1])],reads:[]};
   else if((m=s.match(/^switch (.+) \[0 -> bb(\d+)\] else bb(\d+)$/)))r={op:"branchZero",targets:[target(m[2]),target(m[3])],reads:[operand(m[1])]};
   else if(s==="unreachable"){r={op:"unreachable",targets:[],reads:[]};}
   else if(s==="return")r={op:"halt",targets:[],reads:[{reg:0,move:false,constant:false}]};
   else throw Error("unsupported statement: "+s);
   if((guarded||wide)&&r.dst!==undefined&&!["checkedAdd","checkedAddWide","checkedSubWide","checkedMulWide","kill"].includes(r.op))need(!tuples.has(r.dst),"non-checked write to tuple");
   need(Boolean(r.targets)===(i===lines.length-1),"terminator position");rs.push({...r,origin:o});
  }parsed.set(id,rs);
 }
 const reachable=new Set([0]),pred=Array.from({length:blocks.size},()=>[]);for(const [id,rs] of parsed)for(const t of rs.at(-1).targets)pred[t].push(id);
 const queue=[0];for(let k=0;k<queue.length;k++)for(const t of parsed.get(queue[k]).at(-1).targets)if(!reachable.has(t)){reachable.add(t);queue.push(t)}
 const initial=new Set(Array.from({length:args},(_,i)=>i+1)),all=new Set(Array.from({length:R},(_,i)=>i));let ins=Array.from({length:blocks.size},()=>new Set(all)),outs=Array.from({length:blocks.size},()=>new Set(all));
 function transfer(id,entry,check){const state=new Set(entry);for(const r of parsed.get(id)){for(const x of r.reads){if(!x.constant){if(check){need(state.has(x.reg),"uninitialized/moved local "+r.origin);if(x.index!==undefined)need(state.has(x.index),"uninitialized array index "+r.origin)}if(x.move)state.delete(x.reg)}}if(r.op==="kill")state.delete(r.dst);if(["div","rem","shl","shr","bitand","bitor","bitxor","cast","arrayRepeat","arrayLen","arrayStore","tuple","fieldStore"].includes(r.op)||r.op==="copy"||r.op==="unit"||r.op==="compare"||r.op==="add"||r.op==="sub"||r.op==="mul"||r.op==="checkedMulWide"||r.op==="checkedAdd"||r.op==="checkedAddWide"||r.op==="checkedSubWide"||r.op==="call")state.add(r.dst)}return state}
 const eq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));let changed=true,rounds=0;while(changed){need(++rounds<=R*blocks.size+2,"init fixed-point bound");changed=false;for(let i=0;i<blocks.size;i++){if(!reachable.has(i))continue;let incoming=pred[i].filter(p=>reachable.has(p)).map(p=>outs[p]);if(i===0)incoming.push(initial);need(incoming.length,"no incoming");let entry=new Set([...all].filter(x=>incoming.every(s=>s.has(x))));let exit=transfer(i,entry,false);if(!eq(ins[i],entry)||!eq(outs[i],exit))changed=true;ins[i]=entry;outs[i]=exit}}
 for(const i of reachable){const last=parsed.get(i).at(-1);need(last.op!=="unreachable","reachable unreachable terminator");if(wide&&last.op==="halt")need(!scalar(localTypes[0]).never,"reachable return of Never");transfer(i,ins[i],true)}
 if(wide)return Wide.lowerParsed({localTypes:localTypes.map((t,i)=>scalar(tuples.get(i)?.value??t)),constants,args,parsed,blocks:blocks.size,linked});
 const starts=[];let cursor=constants.length;for(let i=0;i<blocks.size;i++){starts[i]=cursor;cursor+=parsed.get(i).length}
 const rows=[],origins=[],calls=[];const edge=(target=0,phi=[])=>({target,phi});const row=(op,dst=0,a=0,b=0,literal=0,yes=edge(),no=edge())=>({op,dst,a,b,literal,yes,no});
 for(let i=0;i<constants.length;i++){rows.push(row("constant",R+i,0,0,constants[i],edge(i+1)));origins.push("blaze:constant:"+i)}
 for(let i=0;i<blocks.size;i++)for(const r of parsed.get(i)){let next=edge(rows.length+1),x=r.reads[0]?.reg,y=r.reads[1]?.reg,out;switch(r.op){case "kill":case "nop":case "read":out=row("jump",0,0,0,0,next);break;case "copy":out=row("jump",0,0,0,0,edge(next.target,[[r.dst,x]]));break;case "add":out=row("add",r.dst,x,y,0,next);break;case "checkedAdd":out=row("checkedAdd",r.dst,x,y,0,edge(starts[r.targets[0]]));break;case "goto":out=row("jump",0,0,0,0,edge(starts[r.targets[0]]));break;case "branchZero":out=row("branchZero",0,x,0,0,edge(starts[r.targets[0]]),edge(starts[r.targets[1]]));break;case "call":calls.push({row:rows.length,key:r.callee,args:r.reads.map(o=>o.reg)});out=row("call",r.dst,x??0,0,0,edge(0),edge(starts[r.targets[0]]));break;case "unreachable":out=row("halt");break;case "halt":out=linked?row("ret",0,0):row("halt");break;default:throw Error("unreachable lowering")}rows.push(out);origins.push(r.origin)}
 return validate({registers:R+constants.length,memory:0,args,entry:0,rows,origins,...(linked?{calls}:{})});
}
module.exports={lower};
