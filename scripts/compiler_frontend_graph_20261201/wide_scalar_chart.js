// General-width scalar chart for the existing strict Kept CFG adapter.
// No alternate runtime: emit ONLY the existing constant/jump/branchZero/halt
// wire operations. Classical binary ripple arithmetic; DASHI valuation weld.
// Explicit bit lanes retain every input/output coordinate and source interval.
// Modular and checked add/sub, typed comparisons, copies and zero branches. Checked signed
// overflow uses the sign chart; calls/memory/generics/effects remain refused.
const {validate}=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};
function scalar(name,pointerBits=null){
 let m=/^(Uint|Int)\(([UI])(8|16|32|64|128|size)\)$/.exec(name??"");
 if(m){
  need((m[1]==="Uint")===(m[2]==="U"),"integer sign type");
  return scalar(m[2].toLowerCase()+m[3],pointerBits);
 }
 if(/^Tuple\(List \{ start: \d+, len: 0 \}\)$/.test(name??"")||/^tuple <\d+,0>$/.test(name??""))return {width:0,signed:false,bool:false,unit:true};
 if(name==="Never"||name==="never")return {width:0,signed:false,bool:false,never:true};
 if(name==="Bool"||name==="bool")return {width:1,signed:false,bool:true};
 m=/^([ui])(8|16|32|64|128|size)$/.exec(name??"");
 need(m,"unresolved integer type");
 const width=m[2]==="size"?pointerBits:Number(m[2]);
 if(m[2]==="size")need(width===32||width===64,"explicit target pointer width required");
 return {width,signed:m[1]==="i",bool:false,...(m[2]==="size"?{pointer:true}:{})};
}
const isInt=t=>t.width>1&&!t.array&&!t.fields;
const sameType=(a,b)=>a.width===b.width&&a.signed===b.signed&&a.bool===b.bool&&!!a.pointer===!!b.pointer&&!!a.unit===!!b.unit&&!!a.never===!!b.never&&!!a.fields===!!b.fields&&(!a.fields||a.fields.length===b.fields.length&&a.fields.every((f,i)=>sameType(f,b.fields[i])))&&!!a.array===!!b.array&&(!a.array||a.array.extent===b.array.extent&&sameType(a.array.elem,b.array.elem));
function bits(v,t){
 if(t.fields){need(Array.isArray(v)&&v.length===t.fields.length,"tuple input arity");return t.fields.flatMap((f,i)=>bits(v[i],f))}
 if(t.array){need(Array.isArray(v)&&v.length===t.array.extent,"array input arity");return v.flatMap(x=>bits(x,t.array.elem))}
 need(!t.never&&typeof v==="bigint","exact inhabited BigInt word input");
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
function fieldWord(w,i){const f=w.fields[i],start=w.fields.slice(0,i).reduce((n,t)=>n+t.width,0);return {...f,lanes:w.lanes.slice(start,start+f.width)}}
function decode(regs,word){
 if(word.fields)return word.fields.map((_,i)=>decode(regs,fieldWord(word,i)));
 if(word.array)return Array.from({length:word.array.extent},(_,i)=>decode(regs,{...word.array.elem,lanes:word.lanes.slice(i*word.array.elem.width,(i+1)*word.array.elem.width)}));
 need(!word.never,"uninhabited result");let u=0n;for(let i=word.lanes.length;i-->0;){
  const b=regs[word.lanes[i]];need(b===0||b===1,"non-bit word boundary");u=2n*u+BigInt(b);
 }
 return word.signed?BigInt.asIntN(word.width,u):u;
}
function inputs(g,values){
 need(Array.isArray(values)&&values.length===g.sourceArity,"wide source arity");
 return values.flatMap((v,i)=>bits(v,g.wordLayout[i+1]));
}
function lowerParsed({localTypes,constants,args,parsed,blocks,linked=false}){
 const R=localTypes.length,wordLayout=[],all=localTypes.concat(constants.map(c=>c.type));
 let count=1; // wire argument positions begin at 1
 function allocate(i){
  const t=all[i],lanes=Array.from({length:t.width},()=>count++);
  wordLayout[i]={...t,lanes};
 }
 for(let i=1;i<=args;i++)allocate(i);
 const inputBits=count-1;
 allocate(0);for(let i=args+1;i<all.length;i++)allocate(i);
 const leafWidth=t=>t.fields?Math.max(0,...t.fields.map(leafWidth)):t.array?t.array.elem.width:t.width;
 const width=Math.max(...localTypes.map(leafWidth)),carry=count++;
 const hasMul=[...parsed.values()].some(rs=>rs.some(r=>r.op==="mul"||r.op==="checkedMulWide"));
 const alloc=n=>Array.from({length:n},()=>count++);
 const mulA=hasMul?alloc(2*width):[],mulB=hasMul?alloc(2*width):[],mulP=hasMul?alloc(2*width):[];
 const calls=[],returns=[];
 const indexedCount=Math.max(0,...[...parsed.values()].flatMap(rs=>rs.map(r=>r.reads.filter(x=>x.index!==undefined).length)));
 const indexedScratch=Array.from({length:indexedCount},()=>alloc(width));
 const hasDiv=[...parsed.values()].some(rs=>rs.some(r=>r.op==="div"||r.op==="rem"));
 const divA=hasDiv?alloc(width):[],divB=hasDiv?alloc(width+1):[],divR=hasDiv?alloc(width+1):[],divQ=hasDiv?alloc(width):[],divT=hasDiv?alloc(width+1):[],divMark=hasDiv?alloc(width):[],divSign=hasDiv?alloc(2):[];
 const scratch=Array.from({length:width},()=>count++),overflow=count++,faultA=count++,faultB=count++;
 need(count<=4096,"wide register capacity");
 const rows=[],origins=[],sourceIntervals=[],relocations=[],starts=[],sourceFaults=[];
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
 // Source fault class is separate from the existing physical overflow trap.
 function trap(reason,o){
  if(reason==="bounds"){
   const t=row("loadIndexed",faultA,faultB,0,edge(0));t.b=0;
   const at=emit(t,o+":fault:"+reason);sourceFaults.push({row:at,origin:o,reason,physicalFault:3});return;
  }
  set(faultA,255,o+":fault:"+reason);set(faultB,1,o+":fault:"+reason);
  const t=row("checkedAdd",faultA,faultA,0,edge(0));t.b=faultB;
  const at=emit(t,o+":fault:"+reason);sourceFaults.push({row:at,origin:o,reason,physicalFault:8});
 }
 function bitFn(x,y,d,f,o){
  const ends=[];
  function visit(k,v){if(k===2){const at=set(d,f(...v),o);ends.push(rows[at].yes);return at}
   const at=emit(row("branchZero",0,[x,y][k]),o);rows[at].yes.target=visit(k+1,[...v,0]);rows[at].no.target=visit(k+1,[...v,1]);return at}
  visit(0,[]);for(const e of ends)e.target=rows.length;
 }
 function negateIf(lanes,sign,o){
  const skip=emit(row("branchZero",0,sign),o);rows[skip].no.target=rows.length;
  set(carry,0,o);
  // Two's complement: preserve bits through first 1, then invert
  // every higher bit. A single prefix flag replaces a full subtractor.
  for(const q of lanes){
   const at=emit(row("branchZero",0,carry),o);
   rows[at].yes.target=rows.length;
   const first=emit(row("branchZero",0,q),o);
   rows[first].no.target=rows.length;
   const seen=set(carry,1,o);
   rows[at].no.target=rows.length;
   const inv=emit(row("branchZero",0,q),o);
   rows[inv].yes.target=rows.length;const one=set(q,1,o);
   rows[inv].no.target=rows.length;const zero=set(q,0,o);
   for(const e of [rows[first].yes,rows[seen].yes,rows[one].yes,rows[zero].yes])e.target=rows.length;
  }
  rows[skip].yes.target=rows.length;
 }
 function failIfPattern(lanes,pattern,o){
  const misses=[];
  for(let j=0;j<lanes.length;j++){
   const at=emit(row("branchZero",0,lanes[j]),o);
   const hit=pattern[j]?rows[at].no:rows[at].yes,miss=pattern[j]?rows[at].yes:rows[at].no;
   hit.target=rows.length;misses.push(miss);
  }
  return misses;
 }
 // Select the element chart by the source usize bits. No global memory
 // or host-side indexing: all selection and publication are CFG rows.
 function selectIndex(arr,idx,phi,o){
  need(arr.array&&idx.pointer&&!idx.signed,"typed array selection");
  const n=arr.array.extent,k=Math.ceil(Math.log2(Math.max(1,n))),failures=[],successes=[];
  for(let j=k;j<idx.width;j++){
   const at=emit(row("branchZero",0,idx.lanes[j],0,edge(rows.length+1)),o+":index-high");failures.push(rows[at].no);
  }
  function visit(j,v){
   if(j<0){
    if(v>=n){const at=emit(row("jump"),o+":index-oob");failures.push(rows[at].yes);return at}
    const at=jump(o+":element:"+v,phi(arr.lanes.slice(v*arr.array.elem.width,(v+1)*arr.array.elem.width)));
    successes.push(rows[at].yes);return at;
   }
   const at=emit(row("branchZero",0,idx.lanes[j]),o+":index-bit:"+j);
   rows[at].yes.target=visit(j-1,v);rows[at].no.target=visit(j-1,v+2**j);return at;
  }
  visit(k-1,0);for(const e of failures)e.target=rows.length;
  trap("bounds",o);for(const e of successes)e.target=rows.length;
 }
 for(let i=0;i<blocks;i++){
  starts[i]=rows.length;
  for(const r of parsed.get(i)){
   const start=rows.length,o=r.origin,d=r.dst;let used=0;
   const words=r.reads.map(x=>{
    const w=wordLayout[x.reg];if(x.field!==undefined)return fieldWord(w,x.field);if(x.index===undefined)return w;
    const elem=w.array.elem,lanes=indexedScratch[used++].slice(0,elem.width);
    selectIndex(w,wordLayout[x.index],cells=>lanes.map((q,j)=>[q,cells[j]]),o+":indexed-read:"+used);
    return {...elem,lanes};
   });
   const dest=wordLayout[d],left=words[0],right=words[1];let flag=null;
   switch(r.op){
    case "kill":case "read":case "nop":jump(o);break;
    case "unit":need(dest.unit,"unit destination");jump(o);break;
    case "copy":
     need(sameType(dest,left),"wide copy type mismatch");
     jump(o,dest.lanes.map((j,k)=>[j,left.lanes[k]]));break;
    case "tuple":{
     need(dest.fields&&dest.fields.length===words.length&&dest.fields.every((t,j)=>sameType(t,words[j])),"tuple construction fields");
     const from=words.flatMap(t=>t.lanes);jump(o+":tuple",dest.lanes.map((q,j)=>[q,from[j]]));break;
    }
    case "fieldStore":{
     const field=fieldWord(dest,r.field);need(sameType(field,right),"tuple field store type");
     jump(o+":field-write",field.lanes.map((q,j)=>[q,right.lanes[j]]));break;
    }
    case "arrayRepeat":{
     need(dest.array&&sameType(dest.array.elem,left),"array repeat type");
     jump(o+":repeat",dest.lanes.map((q,j)=>[q,left.lanes[j%left.width]]));break;
    }
    case "arrayLen":{
     need(left.array&&dest.pointer&&!dest.signed,"array length");
     rawBits(BigInt(left.array.extent),dest.width).forEach((v,j)=>set(dest.lanes[j],v,o+":len:"+j));break;
    }
    case "arrayStore":{
     need(dest.array&&sameType(dest.array.elem,words[2]),"array store type");
     selectIndex(dest,right,cells=>cells.map((q,j)=>[q,words[2].lanes[j]]),o+":indexed-write");break;
    }
    case "compare":{
     const cmp=r.comparison,eq=cmp==="eq",ne=cmp==="ne",greater=cmp==="gt"||cmp==="ge";
     need(dest.bool&&left.width>0&&!left.array&&!left.fields&&sameType(left,right)&&(!left.bool||eq||ne),"wide comparison type mismatch");
     need(["eq","ne","lt","le","gt","ge"].includes(cmp),"wide comparison op");
     set(carry,Number(eq||cmp==="le"||cmp==="ge"),o+":comparison-initial");
     // For order, a more significant unequal digit overrides the lower
     // prefix; equal digits preserve it. Signed order reverses the final
     // sign digit only. Equality/inequality retain any earlier mismatch.
     for(let j=0;j<left.width;j++){
      const ends=[],tag=o+":compare-bit:"+j;
      function visit(level,values){
       if(level===2){
        const [a,b]=values;
        if(a===b){const at=jump(tag);ends.push(rows[at].yes);return at}
        const signedTop=left.signed&&j===left.width-1;
        const less=signedTop?a>b:a<b;
        const at=set(carry,Number(eq?false:ne?true:greater?!less:less),tag);
        ends.push(rows[at].yes);return at;
       }
       const at=emit(row("branchZero",0,[left.lanes[j],right.lanes[j]][level]),tag);
       rows[at].yes.target=visit(level+1,[...values,0]);
       rows[at].no.target=visit(level+1,[...values,1]);return at;
      }
      visit(0,[]);for(const e of ends)e.target=rows.length;
     }
     jump(o+":compare-publish",[[dest.lanes[0],carry]]);break;
    }
    case "add":case "sub":case "checkedAddWide":case "checkedSubWide":{
     const op=r.op==="add"||r.op==="checkedAddWide"?"add":"sub",checked=r.op.startsWith("checked");
     need(isInt(dest)&&sameType(dest,left)&&sameType(dest,right),"wide arithmetic type mismatch");
     set(carry,0,o+":initial-carry");
     for(let j=0;j<dest.width;j++)digit(op,left.lanes[j],right.lanes[j],carry,scratch[j],o+":bit:"+j);
     const phi=dest.lanes.map((v,j)=>[v,scratch[j]]);
     flag=carry;
     if(!checked){jump(o+":publish",phi);break}
     if(dest.signed){
      // Sign overflow is not the unsigned carry/borrow. Preserve both.
      const last=dest.width-1,regs=[left.lanes[last],right.lanes[last],scratch[last]],ends=[];
      function sign(level,values){
       if(level===3){
        const [a,b,c]=values,at=set(overflow,Number((op==="add"?a===b:a!==b)&&c!==a),o+":signed-overflow");
        ends.push(rows[at].yes);return at;
       }
       const at=emit(row("branchZero",0,regs[level]),o+":signed-overflow");
       rows[at].yes.target=sign(level+1,[...values,0]);
       rows[at].no.target=sign(level+1,[...values,1]);return at;
      }
      sign(0,[]);for(const e of ends)e.target=rows.length;flag=overflow;
     }
     const decision=emit(row("branchZero",0,flag),r.guardOrigin);
     rows[decision].yes.target=rows.length;
     emit(row("jump",0,0,0,relocate(edge(0,phi),r.targets[0])),o+":publish");
     rows[decision].no.target=rows.length;
     // Use the EXISTING actual fault opcode. Only private scratch is
     // touched on the failure arm; no original word is published.
     set(faultA,255,r.guardOrigin);set(faultB,1,r.guardOrigin);
     const trap=row("checkedAdd",faultA,faultA,0,edge(0));trap.b=faultB;
     emit(trap,r.guardOrigin);break;
    }
    case "mul":case "checkedMulWide":{
     const checked=r.op==="checkedMulWide",w=dest.width,n=checked?2*w:w;
     need(isInt(dest)&&sameType(dest,left)&&sameType(dest,right),"wide multiplication type");
     const a=mulA.slice(0,n),b=mulB.slice(0,n),p=mulP.slice(0,n);
     set(faultB,0,o+":zero");
     const extend=(word,j)=>j<w?word.lanes[j]:word.signed?word.lanes[w-1]:faultB;
     jump(o+":multiply-input",a.map((q,j)=>[q,extend(left,j)]).concat(b.map((q,j)=>[q,extend(right,j)]),p.map(q=>[q,faultB])));
     // Shared static ripple adder, looped through a shifting multiplier.
     // P + A*B is invariant modulo 2^n. B is a nonnegative bit-vector
     // and strictly decreases under every nonzero logical right shift.
     const loop=rows.length,nonzero=[];
     for(const q of b){const at=emit(row("branchZero",0,q,0,edge(rows.length+1)),o+":multiply-test");nonzero.push(rows[at].no)}
     const done=emit(row("jump"),o+":multiply-done");
     for(const e of nonzero)e.target=rows.length;
     const select=emit(row("branchZero",0,b[0]),o+":multiply-select");
     rows[select].no.target=rows.length;
     set(carry,0,o+":multiply-carry");
     for(let j=0;j<n;j++)digit("add",p[j],a[j],carry,p[j],o+":multiply-bit:"+j);
     rows[select].yes.target=rows.length;
     emit(row("jump",0,0,0,edge(loop,a.map((q,j)=>[q,j?a[j-1]:faultB]).concat(b.map((q,j)=>[q,j+1<n?b[j+1]:faultB])))),o+":multiply-shift");
     rows[done].yes.target=rows.length;
     const phi=dest.lanes.map((q,j)=>[q,p[j]]);
     if(!checked){jump(o+":publish",phi);break}
     // Full 2w product fits signed or unsigned 2w. Fit at w iff
     // upper half is a sign extension (signed) or all zero (unsigned).
     const failures=[];
     for(let j=w;j<n;j++){
      if(dest.signed){
       const at=emit(row("branchZero",0,p[w-1]),o+":multiply-sign");
       rows[at].yes.target=rows.length;
       const z=emit(row("branchZero",0,p[j]),o+":multiply-fit");
       failures.push(rows[z].no);
       rows[at].no.target=rows.length;
       const one=emit(row("branchZero",0,p[j]),o+":multiply-fit");
       failures.push(rows[one].yes);
       rows[z].yes.target=rows.length;rows[one].no.target=rows.length;
      }else{
       const z=emit(row("branchZero",0,p[j],0,edge(rows.length+1)),o+":multiply-fit");failures.push(rows[z].no);
      }
     }
     emit(row("jump",0,0,0,relocate(edge(0,phi),r.targets[0])),o+":publish");
     for(const e of failures)e.target=rows.length;
     set(faultA,255,r.guardOrigin);set(faultB,1,r.guardOrigin);
     const trap=row("checkedAdd",faultA,faultA,0,edge(0));trap.b=faultB;emit(trap,r.guardOrigin);break;
    }
    case "bitand":case "bitor":case "bitxor":{
     need(dest.width>0&&!dest.array&&!dest.fields&&sameType(dest,left)&&sameType(dest,right),"bitwise type");
     const f=r.op==="bitand"?(a,b)=>a&b:r.op==="bitor"?(a,b)=>a|b:(a,b)=>a^b;
     for(let j=0;j<dest.width;j++)bitFn(left.lanes[j],right.lanes[j],scratch[j],f,o+":bit:"+j);
     jump(o+":publish",dest.lanes.map((q,j)=>[q,scratch[j]]));break;
    }
    case "cast":{
     need(isInt(dest)&&isInt(left),"integer cast type");
     set(faultB,0,o+":cast-zero");
     jump(o+":publish",dest.lanes.map((q,j)=>[q,j<left.width?left.lanes[j]:left.signed?left.lanes[left.width-1]:faultB]));break;
    }
    case "assertBool":{
     need(left.bool&&words.slice(1).every(isInt),"assertion payload type");
     if(r.reason==="bounds")need(words.slice(1).every(t=>t.pointer&&!t.signed),"bounds payload usize");
     const at=emit(row("branchZero",0,left.lanes[0]),o);
     const ok=r.expected?rows[at].no:rows[at].yes,bad=r.expected?rows[at].yes:rows[at].no;
     relocate(ok,r.targets[0]);bad.target=rows.length;trap(r.reason,o);
     sourceFaults[sourceFaults.length-1].payload=r.payload;break;
    }
    case "shl":case "shr":{
     const w=dest.width;need(isInt(dest)&&sameType(dest,left)&&isInt(right),"shift type");
     const k=Math.log2(w);need(Number.isInteger(k),"shift width");
     const failures=[];
     for(let j=k;j<right.width;j++){
      const at=emit(row("branchZero",0,right.lanes[j],0,edge(rows.length+1)),o+":shift-range");failures.push(rows[at].no)
     }
     set(faultB,0,o+":shift-zero");
     const t=scratch.slice(0,w);jump(o+":shift-input",t.map((q,j)=>[q,left.lanes[j]]));
     for(let j=0;j<Math.min(k,right.width);j++){
      const n=2**j,at=emit(row("branchZero",0,right.lanes[j]),o+":shift-select");
      rows[at].no.target=rows.length;
      jump(o+":shift-stage",t.map((q,i)=>[q,r.op==="shl"?(i>=n?t[i-n]:faultB):(i+n<w?t[i+n]:dest.signed?t[w-1]:faultB)]));
      rows[at].yes.target=rows.length;
     }
     jump(o+":publish",dest.lanes.map((q,j)=>[q,t[j]]));
     if(failures.length){const skip=emit(row("jump"),o+":shift-exit");for(const e of failures)e.target=rows.length;trap("shift_range",o);rows[skip].yes.target=rows.length}
     break;
    }
    case "div":case "rem":{
     const w=dest.width;need(isInt(dest)&&sameType(dest,left)&&sameType(dest,right),"division type");
     let misses=failIfPattern(right.lanes,Array(w).fill(0),o+":zero-test");
     trap(r.op+"_zero",o);for(const e of misses)e.target=rows.length;
     if(dest.signed){
      misses=failIfPattern(left.lanes,Array.from({length:w},(_,j)=>Number(j===w-1)),o+":min-test");
      misses.push(...failIfPattern(right.lanes,Array(w).fill(1),o+":minus-one-test"));
      trap("overflow_"+r.op,o);for(const e of misses)e.target=rows.length;
     }
     set(faultB,0,o+":div-zero");set(faultA,1,o+":div-one");
     const a=divA.slice(0,w),b=divB.slice(0,w+1),rr=divR.slice(0,w+1),q=divQ.slice(0,w),t=divT.slice(0,w+1),m=divMark.slice(0,w);
     jump(o+":div-input",a.map((v,j)=>[v,left.lanes[j]]).concat(b.map((v,j)=>[v,j<w?right.lanes[j]:faultB]),rr.map(v=>[v,faultB]),q.map(v=>[v,faultB]),m.map((v,j)=>[v,j===0?faultA:faultB])));
     if(dest.signed){
      jump(o+":div-signs",[[divSign[0],left.lanes[w-1]],[divSign[1],right.lanes[w-1]]]);
      negateIf(a,divSign[0],o+":abs-a");negateIf(b.slice(0,w),divSign[1],o+":abs-b");
     }
     // MSB restoring division. Extra residual lane prevents 2R+e
     // overflow; one-hot marker counts exactly w iterations.
     const loop=rows.length;
     jump(o+":div-bring",rr.map((v,j)=>[v,j?rr[j-1]:a[w-1]]).concat(a.map((v,j)=>[v,j?a[j-1]:faultB])));
     set(carry,0,o+":div-borrow");
     for(let j=0;j<=w;j++)digit("sub",rr[j],b[j],carry,t[j],o+":div-trial:"+j);
     const select=emit(row("branchZero",0,carry),o+":div-select");
     rows[select].yes.target=rows.length;
     const success=emit(row("jump",0,0,0,edge(0,rr.map((v,j)=>[v,t[j]]).concat(q.map((v,j)=>[v,j?q[j-1]:faultA])))),o+":div-subtract");
     rows[select].no.target=rows.length;
     jump(o+":div-keep",q.map((v,j)=>[v,j?q[j-1]:faultB]));
     rows[success].yes.target=rows.length;
     const end=emit(row("branchZero",0,m[w-1]),o+":div-count");
     rows[end].yes.target=rows.length;
     emit(row("jump",0,0,0,edge(loop,m.map((v,j)=>[v,j?m[j-1]:faultB]))),o+":div-next");
     rows[end].no.target=rows.length;
     const result=r.op==="div"?q:rr.slice(0,w);
     if(dest.signed){
      if(r.op==="div"){bitFn(divSign[0],divSign[1],overflow,(a,b)=>a^b,o+":quotient-sign");negateIf(result,overflow,o+":signed-quotient")}
      else negateIf(result,divSign[0],o+":signed-remainder");
     }
     jump(o+":publish",dest.lanes.map((v,j)=>[v,result[j]]));break;
    }
    case "call":{
     need(linked&&!dest.never,"wide call result type");
     need(words.every(t=>!t.never),"uninhabited call input");
     calls.push({row:rows.length,key:r.callee,args:words.flatMap(t=>t.lanes),argumentTypes:words,resultType:dest,resultLanes:dest.lanes});
     emit(row("call",0,0,0,edge(),relocate(edge(),r.targets[0])),o);break;
    }
    case "goto":emit(row("jump",0,0,0,relocate(edge(),r.targets[0])),o);break;
    case "branchZero":
     need(left.width>0&&!left.array&&!left.fields,"zero test requires inhabited scalar bits");left.lanes.forEach((reg,j)=>{
      const yes=j+1===left.width?relocate(edge(),r.targets[0]):edge(rows.length+1);
      emit(row("branchZero",0,reg,0,yes,relocate(edge(),r.targets[1])),o+":zero:"+j);
     });break;
    case "halt":
     if(linked){returns.push({row:rows.length,lanes:wordLayout[0].lanes});emit(row("ret"),o)}else emit(row("halt"),o);break;
    case "unreachable":emit(row("halt"),o);break;
    default:throw Error("unsupported wide operation: "+r.op);
   }
   sourceIntervals.push({origin:o,start,end:rows.length,operation:r.op,...(flag===null?{}:{carryOrBorrow:carry,overflowRegister:flag}),...(r.guardOrigin?{guardOrigin:r.guardOrigin}: {})});
  }
 }
 for(const [e,b] of relocations){need(Number.isInteger(starts[b]),"wide relocation");e.target=starts[b]}
 return validate({registers:count,memory:0,args:inputBits,sourceArity:args,entry:0,rows,origins,
  wordLayout:wordLayout.slice(0,R),sourceIntervals,sourceFaults,...(linked?{calls,returns}:{})});
}
module.exports={scalar,sameType,isInt,lowerParsed,inputs,decode,bits};
