'use strict';
// Johl Brown / DASHI agent-assisted; original unary compiler and stage
// owners retained. Independent register execution predicts physical
// row count; actual emitted tables are separately executed, no skip.
function sourceMeter(d,input,cap=1000000){
 const ck=(x,m)=>{if(!x)throw Error(m)},R=d.regs.length;
 const values=Array(R).fill(0),widths=Array(R).fill(0),peak=Array(R).fill(0);
 let pc=0,cursor=0,output=[],instructions=0,rows=0,maxExtent=R+input.length+3,maxValue=0;
 const frameExtent=()=>R+input.length+output.length+3+widths.reduce((a,b)=>a+b,0);
 const registerBody=i=>2+i+widths.slice(0,i).reduce((a,b)=>a+b,0);
 const byPC=new Map(),counts={};let q;
 while(instructions<cap){
  const op=d.program[pc];ck(!!op,"source pc");
  const k=op[0],z=frameExtent();let cost=1,next=pc;
  if(k==="halt")q=op[1];
  else if(k==="jmp")next=op[1];
  else if(k==="inc"||k==="dec"){
   const i=d.regs.indexOf(op[1]);ck(i>=0,"source register");
   const j=registerBody(i)+values[i];
   if(k==="inc"){
    if(values[i]===widths[i]){widths[i]++;cost=2*z+3}else cost=2*j+1;
    values[i]++;peak[i]=Math.max(peak[i],values[i]);maxValue=Math.max(maxValue,values[i]);next=op[2]
   }else{cost=2*j+1;if(values[i]===0)next=op[2];else{values[i]--;next=op[3]}}
  }else if(k==="read"){
   const j=2+R+widths.reduce((a,b)=>a+b,0)+cursor;
   const symbol=cursor===input.length?"EOF":input[cursor++];
   next=op[1][symbol];ck(next!==undefined,"source inadmissible read");cost=2*j+1
  }else if(k==="emit"){output.push(op[1]);cost=2*z+3;next=op[2]}
  else throw Error("source opcode");
  instructions++;rows+=cost;counts[k]=(counts[k]||0)+1;byPC.set(pc,(byPC.get(pc)||0)+1);
  maxExtent=Math.max(maxExtent,frameExtent());
  ck(cost<=2*frameExtent()+1,"primitive bound");
  ck(widths.every((w,i)=>w===peak[i]&&values[i]<=w),"historic width");
  if(q)break;pc=next
 }
 ck(q,"source cap");
 ck(rows<=instructions*(2*maxExtent+1),"whole row bound");
 return {q,out:output,steps:rows,extent:maxExtent,instructions,maxValue,peak,counts,maxPCVisits:Math.max(...byPC.values())}
}
function campaign(V,J,T,G){
 const ck=(x,m)=>{if(!x)throw Error(m)},records=[];
 const M={states:2,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:1,step(q,a){return q===1?[1,a,0]:[a===0?1:0,a,0]}};
 const run=(stage,d,input)=>{
  const p=V.compiler(d.program,d.regs,d.io),expected=sourceMeter(d,input),actual=V.execute(p,input,50000000);
  ck(expected.q==="DONE"&&actual.q===expected.q&&actual.steps===expected.steps&&actual.extent===expected.extent&&JSON.stringify(actual.out)===JSON.stringify(expected.out),"stage correspondence "+JSON.stringify({stage,expected,actual}));
  records.push({stage,input:input.length,output:actual.out.length,steps:actual.steps,extent:actual.extent,instructions:expected.instructions,maxValue:expected.maxValue,maxPCVisits:expected.maxPCVisits,registers:d.regs.length});
 };
 for(let n=1;n<=3;n++)for(let s=0;s<=1;s++){
  let q=0;for(let j=0;j<s;j++)q+=2*Math.ceil(Math.log2(n+j))+2;q+=Math.ceil(Math.log2(n+s));
  for(let bit of ["0","1"])run("decoder",V.decoderProgram(),[...Array(n).fill("u"),"e",...Array(s).fill("u"),"e",...Array(q).fill(bit)]);
 }
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++)for(let symbolic of [false,true])
  run(symbolic?"gate-D":"gate-A",G.gateProgram(J.assembler,symbolic),G.gateInput(n,s,0n,1,symbolic?{gates:[],out:0}:null));
 for(let t=0;t<=1;t++)for(let width=0;width<=1;width++)
  run("tableau",T.tableauProgram(J.assembler,M),T.tableauInput({width,bits:width?[{i:0,neg:false}]:[0]},t));
 for(let q=0;q<=2;q++)run("join",J.joinProgram(),J.input({nv:q+2,inputs:Array.from({length:q},(_,i)=>i+2),F:[[-1],[q+2]]},{F:[[-1],[q+2,-(q+3)]]}));
 return {cases:records.length,steps:records.reduce((s,r)=>s+r.steps,0),instructions:records.reduce((s,r)=>s+r.instructions,0),maxExtent:Math.max(...records.map(r=>r.extent)),records}
}
module.exports={sourceMeter,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_physical_selector_decode.js'),require('./check_pnp_physical_tableau_join.js'),require('./check_pnp_physical_clocked_tableau.js'),require('./check_pnp_physical_gate_cnf.js')),null,2));
