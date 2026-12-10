// Canonical typed CFG source wire [-1,+1], same support/sign packing
// and signed-natural prefixes as #1559 and compiler graph. DASHI extension.
const need=(b,m)=>{if(!b)throw Error(m)};
const ops=Object.freeze({constant:0,add:1,load:2,store:3,jump:4,branchZero:5,call:6,ret:7,emit:8,halt:9,checkedAdd:10,loadIndexed:11,storeIndexed:12,callLocal:13});
function nat(n,cap){need(Number.isSafeInteger(n)&&n>=0&&n<=cap,"CFG coordinate");return n}
function validate(g){
 need(g&&Array.isArray(g.rows)&&g.rows.length>0&&g.rows.length<=10000,"CFG rows");
 const regs=nat(g.registers,4096),mem=nat(g.memory,4096),args=nat(g.args,regs);
 need(regs>=1&&args<regs,"return/argument layout");
 nat(g.entry,g.rows.length-1);
 need(Array.isArray(g.origins)&&g.origins.length===g.rows.length&&g.origins.every(x=>typeof x==="string"),"CFG origins");
 function edge(e){need(e&&Array.isArray(e.phi)&&e.phi.length<=regs,"CFG edge");nat(e.target,g.rows.length-1);
  const seen=new Set();for(const p of e.phi){need(Array.isArray(p)&&p.length===2,"phi");nat(p[0],regs-1);nat(p[1],regs-1);need(!seen.has(p[0]),"duplicate phi");seen.add(p[0])}}
 for(const r of g.rows){
  need(r&&Object.hasOwn(ops,r.op),"CFG op");
  nat(r.dst,1000000);nat(r.a,1000000);nat(r.b,1000000);nat(r.literal,256);if(r.op==="constant")nat(r.literal,255);edge(r.yes);edge(r.no);
  if(["constant","add","load","call","callLocal","checkedAdd","loadIndexed"].includes(r.op))nat(r.dst,regs-1);
  if(["add","store","branchZero","emit","call","callLocal","ret","checkedAdd","loadIndexed","storeIndexed"].includes(r.op))nat(r.a,regs-1);
  if(r.op==="add"||r.op==="checkedAdd")nat(r.b,regs-1);
  if(r.op==="loadIndexed"||r.op==="storeIndexed"){
   const base=r.op==="loadIndexed"?r.b:r.dst;nat(base,mem);need(r.literal<=mem-base,"indexed extent");
   if(r.op==="storeIndexed")nat(r.b,regs-1);
  }
  if(r.op==="callLocal")nat(r.b,mem);
  if(r.op==="load")nat(r.a,mem-1);
  if(r.op==="store")nat(r.dst,mem-1);
 }
 return g;
}
function wire(g,input){
 validate(g);need(Array.isArray(input)&&input.length===g.args,"CFG input arity");
 const t=[-1,1];
 function put(n){let d=[];while(n){let r=n%3;if(r===2)r=-1;d.push(r);n=(n-r)/3}for(const _ of d)t.push(1);t.push(0,...d);need(t.length<=1000000,"wire trits")}
 put(g.rows.length);put(g.registers);put(g.memory);put(g.entry);
 const regs=Array(g.registers).fill(0);input.forEach((x,i)=>{regs[i+1]=nat(x,255)});
 regs.forEach(put);for(let i=0;i<g.memory;i++)put(0);
 function edge(e){put(e.target);put(e.phi.length);for(const p of e.phi){put(p[0]);put(p[1])}}
 for(const r of g.rows){put(ops[r.op]);put(r.dst);put(r.a);put(r.b);put(r.literal);edge(r.yes);edge(r.no)}
 const bits=[];for(const x of t){bits.push(x===0?0:1);if(x)bits.push(x<0?1:0)}
 const b=Buffer.alloc(4+Math.ceil(bits.length/8));b.writeUInt32BE(bits.length);bits.forEach((x,i)=>b[4+(i>>3)]|=x<<(7-i%8));return b;
}
function evaluate(g,input,budget=1000){
 validate(g);need(input.length===g.args,"arity");
 let pc=g.entry,regs=Array(g.registers).fill(0),memory=Array(g.memory).fill(0),effects=[],wraps=[],stack=[],steps=0,halted=false,trapped=false,fault=0;
 input.forEach((v,i)=>regs[i+1]=nat(v,255));
 while(steps<budget&&!halted&&!trapped){
  const r=g.rows[pc];let e=r.yes;steps++;
  switch(r.op){
   case "constant":regs[r.dst]=r.literal;break;
   case "add":{let v=regs[r.a]+regs[r.b];regs[r.dst]=v%256;wraps.push(v>=256?1:0);break}
   case "checkedAdd":{const v=regs[r.a]+regs[r.b];if(v>255){trapped=true;fault=8;continue}regs[r.dst]=v;break}
   case "loadIndexed":{const i=regs[r.a];if(i>=r.literal){trapped=true;fault=3;continue}regs[r.dst]=memory[r.b+i];break}
   case "storeIndexed":{const i=regs[r.b];if(i>=r.literal){trapped=true;fault=3;continue}memory[r.dst+i]=regs[r.a];break}
   case "load":regs[r.dst]=memory[r.a];break;
   case "store":memory[r.dst]=regs[r.a];break;
   case "branchZero":e=regs[r.a]===0?r.yes:r.no;break;
   case "emit":effects.push(regs[r.a]);break;
   case "jump":break;
   case "call":case "callLocal":{const arg=regs[r.a],f={resume:r.no,dst:r.dst,saved:regs.slice()};
    if(r.op==="callLocal"&&r.b){f.saved_memory=memory.slice(0,r.b);memory.fill(0,0,r.b)}
    stack.push(f);regs.fill(0);regs[0]=arg;break}
   case "ret":{if(!stack.length){trapped=true;fault=5;continue}const result=regs[r.a],frame=stack.pop();if(frame.saved_memory)frame.saved_memory.forEach((v,i)=>memory[i]=v);regs=frame.saved;regs[frame.dst]=result;e=frame.resume;break}
   case "halt":if(stack.length){trapped=true;fault=5}else halted=true;continue;
  }
  const old=regs.slice();for(const [d,s] of e.phi)regs[d]=old[s];pc=e.target;
 }
 return {pc,registers:regs,memory,effects,wraps,source_steps:steps,status:trapped?"trapped":halted?"halted":"live_prefix",...(g.rows.some(r=>["call","callLocal","ret","checkedAdd","loadIndexed","storeIndexed"].includes(r.op))?{fault,stack}: {})};
}
// One source-observation chart for the original JS interpreter, direct
// typed driver and both native checkpoint modes. Wide output must retain
// explicit fault/stack; the restricted carrier has neither by construction.
// Native suspended frames flatten resume.target/phi; no frame field is lost.
function sourceObservation(s,requireWide=false){
 need(s&&Number.isSafeInteger(s.pc)&&s.pc>=0&&Number.isSafeInteger(s.source_steps)&&s.source_steps>=0,"source observation coordinate");
 need(["live_prefix","halted","trapped"].includes(s.status),"source observation status");
 for(const k of ["registers","memory","effects","wraps"])need(Array.isArray(s[k]),"missing source observation "+k);
 if(requireWide)need(Number.isSafeInteger(s.fault)&&Array.isArray(s.stack),"missing wide source observation");
 if(Object.hasOwn(s,"fault"))nat(s.fault,8);
 if(Object.hasOwn(s,"stack"))need(Array.isArray(s.stack),"source stack");
 const fault=s.fault??0,stack=s.stack??[];
 nat(fault,8);need(Array.isArray(stack),"source stack");
 need((s.status==="trapped")===(fault!==0),"source status/fault");
 const frames=stack.map(f=>{
  const resume=f.resume??{target:f.target,phi:f.phi};
  need(resume&&Number.isSafeInteger(resume.target)&&Array.isArray(resume.phi)&&Number.isSafeInteger(f.dst)&&Array.isArray(f.saved),"source frame");
  if(Object.hasOwn(f,"saved_memory"))need(Array.isArray(f.saved_memory),"saved memory words");
  return {resume:{target:resume.target,phi:resume.phi},dst:f.dst,saved:f.saved,
   ...(Object.hasOwn(f,"saved_memory")?{saved_memory:f.saved_memory}:{})};
 });
 return {pc:s.pc,registers:s.registers,memory:s.memory,effects:s.effects,wraps:s.wraps,
  source_steps:s.source_steps,status:s.status,fault,stack:frames};
}
// Raw valuation readout has its own PC, in particular at generated trap
// ports. Decode just the original byte-valued register/memory prefix.
function valuationWords(point,g){
 const n=g.registers+g.memory;
 need(point&&Array.isArray(point.lanes)&&point.lanes.length>=n,"valuation prefix");
 const words=point.lanes.slice(0,n).map(ds=>{
  need(Array.isArray(ds)&&ds.every(d=>d===-1||d===0||d===1),"valuation digits");
  return nat(ds.reduceRight((a,d)=>3*a+d,0),255);
 });
 return {registers:words.slice(0,g.registers),memory:words.slice(g.registers)};
}
module.exports={validate,wire,evaluate,ops,sourceObservation,valuationWords};
