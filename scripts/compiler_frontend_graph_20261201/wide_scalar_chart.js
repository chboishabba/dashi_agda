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
 return {width,signed:m[1]==="i",bool:false};
}
const sameType=(a,b)=>a.width===b.width&&a.signed===b.signed&&a.bool===b.bool&&!!a.unit===!!b.unit&&!!a.never===!!b.never;
function bits(v,t){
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
function decode(regs,word){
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
 const width=Math.max(...localTypes.map(t=>t.width)),carry=count++;
 const hasMul=[...parsed.values()].some(rs=>rs.some(r=>r.op==="mul"||r.op==="checkedMulWide"));
 const alloc=n=>Array.from({length:n},()=>count++);
 const mulA=hasMul?alloc(2*width):[],mulB=hasMul?alloc(2*width):[],mulP=hasMul?alloc(2*width):[];
 const calls=[],returns=[];
 const scratch=Array.from({length:width},()=>count++),overflow=count++,faultA=count++,faultB=count++;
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
    case "unit":need(dest.unit,"unit destination");jump(o);break;
    case "copy":
     need(sameType(dest,left),"wide copy type mismatch");
     jump(o,dest.lanes.map((j,k)=>[j,left.lanes[k]]));break;
    case "compare":{
     const cmp=r.comparison,eq=cmp==="eq",ne=cmp==="ne",greater=cmp==="gt"||cmp==="ge";
     need(dest.bool&&left.width>0&&sameType(left,right)&&(!left.bool||eq||ne),"wide comparison type mismatch");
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
     need(dest.width>1&&sameType(dest,left)&&sameType(dest,right),"wide arithmetic type mismatch");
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
     need(w>1&&sameType(dest,left)&&sameType(dest,right),"wide multiplication type");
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
    case "call":{
     need(linked&&!dest.never,"wide call result type");
     const words=r.reads.map(x=>wordLayout[x.reg]);need(words.every(t=>!t.never),"uninhabited call input");
     calls.push({row:rows.length,key:r.callee,args:words.flatMap(t=>t.lanes),argumentTypes:words,resultType:dest,resultLanes:dest.lanes});
     emit(row("call",0,0,0,edge(),relocate(edge(),r.targets[0])),o);break;
    }
    case "goto":emit(row("jump",0,0,0,relocate(edge(),r.targets[0])),o);break;
    case "branchZero":
     need(left.width>0,"zero test requires inhabited scalar bits");left.lanes.forEach((reg,j)=>{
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
  wordLayout:wordLayout.slice(0,R),sourceIntervals,...(linked?{calls,returns}:{})});
}
module.exports={scalar,sameType,lowerParsed,inputs,decode,bits};
