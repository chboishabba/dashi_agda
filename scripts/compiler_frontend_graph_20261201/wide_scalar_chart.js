// General-width scalar chart for the existing strict Kept CFG adapter.
// No alternate runtime: emit ONLY the existing constant/jump/branchZero/halt
// wire operations. Classical binary ripple arithmetic; DASHI valuation weld.
// Explicit bit lanes retain every input/output coordinate and source interval.
// This tranche admits modular add/sub, copies and zero branches only. No
// checked signed operations, calls, memory, generic or effect admission.
const {validate}=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
function scalar(name,pointerBits=null){
 let m=/^(Uint|Int)\(([UI])(8|16|32|64|128|size)\)$/.exec(name??"");
 if(m){
  need((m[1]==="Uint")===(m[2]==="U"),"integer sign type");
  return scalar(m[2].toLowerCase()+m[3],pointerBits);
 }
 if(name==="Bool"||name==="bool")return {width:1,signed:false,bool:true};
 m=/^([ui])(8|16|32|64|128|size)$/.exec(name??"");
 need(m,"unresolved integer type");
 const width=m[2]==="size"?pointerBits:Number(m[2]);
 if(m[2]==="size")need(width===32||width===64,"explicit target pointer width required");
 return {width,signed:m[1]==="i",bool:false};
}
const sameType=(a,b)=>a.width===b.width&&a.signed===b.signed&&a.bool===b.bool;
function bits(v,t){
 need(typeof v==="bigint","exact BigInt word input");
 const n=BigInt(t.width),lo=t.signed?-(1n<<(n-1n)):0n;
 const hi=t.signed?1n<<(n-1n):1n<<n;
 need(v>=lo&&v<hi,"word input range");
 const u=BigInt.asUintN(t.width,v);
 return Array.from({length:t.width},(_,i)=>Number((u>>BigInt(i))&1n));
}
function rawBits(v,w){
 need(typeof v==="bigint"&&v>=0n&&v<(1n<<BigInt(w)),"raw scalar constant range");
 return Array.from({length:w},(_,i)=>Number((v>>BigInt(i))&1n));
}
function decode(regs,word){
 let u=0n;for(let i=word.lanes.length;i-->0;){
  const b=regs[word.lanes[i]];need(b===0||b===1,"non-bit word boundary");u=2n*u+BigInt(b);
 }
 return word.signed?BigInt.asIntN(word.width,u):u;
}
function inputs(g,values){
 need(Array.isArray(values)&&values.length===g.sourceArity,"wide source arity");
 return values.flatMap((v,i)=>bits(v,g.wordLayout[i+1]));
}
function lowerParsed({localTypes,constants,args,parsed,blocks}){
 const R=localTypes.length,wordLayout=[],all=localTypes.concat(constants.map(c=>c.type));
 let count=1; // wire argument positions begin at 1
 function allocate(i){
  const t=all[i],lanes=Array.from({length:t.width},()=>count++);
  wordLayout[i]={...t,lanes};
 }
 for(let i=1;i<=args;i++)allocate(i);
 const inputBits=count-1;
 allocate(0);for(let i=args+1;i<all.length;i++)allocate(i);
 const width=Math.max(...localTypes.map(t=>t.width)),carry=count++;
 const scratch=Array.from({length:width},()=>count++);
 need(count<=4096,"wide register capacity");
 const rows=[],origins=[],sourceIntervals=[],relocations=[],starts=[];
 const edge=(target=0,phi=[])=>({target,phi});
 function row(op,dst=0,a=0,literal=0,yes=edge(),no=edge()){
  return {op,dst,a,b:0,literal,yes,no};
 }
 function emit(r,origin){need(rows.length<10000,"wide CFG row cap");const i=rows.length;rows.push(r);origins.push(origin);return i}
 function set(d,v,o){return emit(row("constant",d,0,v,edge(rows.length+1)),o)}
 function jump(o,phi=[]){return emit(row("jump",0,0,0,edge(rows.length+1,phi)),o)}
 function relocate(e,b){relocations.push([e,b]);return e}
 for(let i=0;i<constants.length;i++){
  const c=constants[i],w=wordLayout[R+i];rawBits(c.value,w.width).forEach((v,j)=>set(w.lanes[j],v,"blaze:constant:"+i+":bit:"+j));
 }
 // A bit operation branches on immutable original operands and the
 // incoming carry/borrow. Destination writes are deferred until ALL bits
 // are complete, so dst==a, dst==b and a==b are all valid.
 function digit(op,x,y,flag,out,o){
  const ends=[];
  function visit(level,values){
   if(level===3){
    const [a,b,c]=values,t=op==="add"?a+b+c:a-b-c;
    const bit=((t%2)+2)%2,high=op==="add"?Number(t>=2):Number(t<0);
    const begin=rows.length;set(out,bit,o);const k=set(flag,high,o);ends.push(rows[k].yes);return begin;
   }
   const reg=[x,y,flag][level],at=emit(row("branchZero",0,reg),o);
   rows[at].yes.target=visit(level+1,[...values,0]);
   rows[at].no.target=visit(level+1,[...values,1]);return at;
  }
  visit(0,[]);for(const e of ends)e.target=rows.length;
 }
 for(let i=0;i<blocks;i++){
  starts[i]=rows.length;
  for(const r of parsed.get(i)){
   const start=rows.length,o=r.origin,x=r.reads[0]?.reg,y=r.reads[1]?.reg,d=r.dst;
   const dest=wordLayout[d],left=wordLayout[x],right=wordLayout[y];let flag=null;
   switch(r.op){
    case "kill":case "read":case "nop":jump(o);break;
    case "copy":
     need(sameType(dest,left),"wide copy type mismatch");
     jump(o,dest.lanes.map((j,k)=>[j,left.lanes[k]]));break;
    case "add":case "sub":
     need(!dest.bool&&sameType(dest,left)&&sameType(dest,right),"wide arithmetic type mismatch");
     set(carry,0,o+":initial-carry");
     for(let j=0;j<dest.width;j++)digit(r.op,left.lanes[j],right.lanes[j],carry,scratch[j],o+":bit:"+j);
     jump(o+":publish",dest.lanes.map((v,j)=>[v,scratch[j]]));flag=carry;break;
    case "goto":emit(row("jump",0,0,0,relocate(edge(),r.targets[0])),o);break;
    case "branchZero":
     left.lanes.forEach((reg,j)=>{
      const yes=j+1===left.width?relocate(edge(),r.targets[0]):edge(rows.length+1);
      emit(row("branchZero",0,reg,0,yes,relocate(edge(),r.targets[1])),o+":zero:"+j);
     });break;
    case "halt":case "unreachable":emit(row("halt"),o);break;
    default:throw Error("unsupported wide operation: "+r.op);
   }
   sourceIntervals.push({origin:o,start,end:rows.length,operation:r.op,...(flag===null?{}:{carryOrBorrow:flag})});
  }
 }
 for(const [e,b] of relocations){need(Number.isInteger(starts[b]),"wide relocation");e.target=starts[b]}
 return validate({registers:count,memory:0,args:inputBits,sourceArity:args,entry:0,rows,origins,
  wordLayout:wordLayout.slice(0,R),sourceIntervals});
}
module.exports={scalar,sameType,lowerParsed,inputs,decode,bits};
