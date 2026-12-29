'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Original gate emitter and independent source meter retained; source-level envelope checks.
function envelope(L){if(!Number.isSafeInteger(L)||L<1)throw Error("length");let t=BigInt(L)+1n;return {register:20n*t*t,instructions:1000000n*t**5n,extent:1001000n*t**5n,rows:3000000000000n*t**10n}}
function campaign(G,J,V,M){
 const ck=(x,m)=>{if(!x)throw Error(m)},rows=[];
 for(let [symbolic,prepared,paired] of [[false,false,false],[false,false,true],[true,false,false],[true,true,false]]){
  const d=G.gateProgram(J.assembler,symbolic,prepared,paired);
  const P=V.compiler(d.program,d.regs,d.io);
  for(let [n,s] of [[1,0],[1,1],[2,0],[2,1],[3,1],[3,2],[4,3],[5,4]]){
   let old={gates:Array.from({length:s},(_,i)=>[i%2?14:8,Math.max(0,n+i-1),0]),out:n+s-1};
   let input=G.gateInput(n,s,BigInt((1<<n)-1),1,symbolic||paired?old:null);
   let z=M.sourceMeter(d,input,10000000),e=envelope(input.length);
   ck(z.q==="DONE"&&BigInt(z.maxValue)<=e.register&&BigInt(z.instructions)<=e.instructions&&BigInt(z.extent)<=e.extent&&BigInt(z.steps)<=e.rows,"bound");
   let physical=false;
   if(n===1&&s===0||n===1&&s===1){let q=V.execute(P,input,100000000);ck(q.q===z.q&&q.steps===z.steps&&q.extent===z.extent&&JSON.stringify(q.out)===JSON.stringify(z.out),"actual row differential");physical=true}
   rows.push({symbolic,prepared,paired,n,s,L:input.length,registers:d.regs.length,peak:z.maxValue,instructions:z.instructions,extent:z.extent,steps:z.steps,output:z.out.length,physical})
  }
 }
 return {rows,cases:rows.length,physicalCases:rows.filter(r=>r.physical).length,physicalSteps:rows.filter(r=>r.physical).reduce((a,r)=>a+r.steps,0),predictedSteps:rows.reduce((a,r)=>a+r.steps,0)}
}
module.exports={envelope,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(...["check_pnp_physical_gate_cnf.js","check_pnp_physical_tableau_join.js","check_pnp_physical_selector_decode.js","check_pnp_physical_stage_source_meter.js"].map(n=>require('./'+n))),null,2));
