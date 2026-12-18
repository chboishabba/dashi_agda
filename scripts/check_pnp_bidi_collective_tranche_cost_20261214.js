'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Finite tranche cost ledger.
// Separate counters are not interchangeable CPU/bit-clock units.
// Acquisition of predecessor proof inventory and export reruns are not free.
const ck=(x,s)=>{if(!x)throw Error(s)};
function ledger(first,second,third){
 let rounds=[first,second,third],seen=new Set(),active=new Set(first.map(z=>z.seed+":"+z.index));
 let summary=rounds.map((rows,i)=>{
  let T={attempts:rows.length,core:0,witness:0,unknown:0,searchWork:0,projectionChecks:0,subsumptionChecks:0,generatedNodes:0,generatedProofBytes:0,retainedNodes:0,independentIncidenceChecks:0,independentReferences:0};
  let incomplete=[];for(let z of rows){let k=z.seed+":"+z.index;ck(active.has(k)&&!seen.has(k),"duplicate or alien completed state");ck(["CORE","WITNESS","UNKNOWN"].includes(z.status),"status");T[z.status.toLowerCase()]++;
   ck(Number.isSafeInteger(z.T.work)&&z.T.work>=0,"search work");T.searchWork+=z.T.work;
   for(let [a,b] of [["projectionChecks","projectionChecks"],["subsumptionChecks","subsumptionChecks"],["generatedNodes","proofNodes"],["generatedProofBytes","proofBytes"]]){if(Number.isSafeInteger(z.T[b]))T[a]+=z.T[b];else incomplete.push({index:z.index,field:b})}
   if(z.status!=="UNKNOWN"){seen.add(k);T.retainedNodes+=z.compact?.count??z.proof?.length??0;T.independentIncidenceChecks+=z.check?.incidenceChecks??0;T.independentReferences+=z.check?.references??0}
  }return {round:i+1,...T,incomplete}
 });
 return {summary,distinctNew:seen.size,remaining:[...active].filter(k=>!seen.has(k)),searchWork:summary.reduce((s,z)=>s+z.searchWork,0),generatedNodes:summary.reduce((s,z)=>s+z.generatedNodes,0),generatedProofBytes:summary.reduce((s,z)=>s+z.generatedProofBytes,0),retainedNodes:summary.reduce((s,z)=>s+z.retainedNodes,0),independentIncidenceChecks:summary.reduce((s,z)=>s+z.independentIncidenceChecks,0),scope:"One logical campaign per arm; exclude deterministic reruns for export, prior inventory acquisition, parsing/replay and machine overhead from search work. Counters separately reported; not a total machine clock."}
}
// Reference bit-resource envelope parameter. An explicit polynomial in supplied
// inventory and numeric budget is not a polynomial in original source length.
function referenceParameters(N,S,Q,L){for(let x of [N,S,Q,L])ck(typeof x==="bigint"&&x>=0n,"nonnegative bit counts");let R=N+S+Q*(L+1n)+1n;return {R:R.toString(),scope:"Conditional reference implementation size parameter, not a machine-clock receipt. C1 must bound S and L by fixed polynomials in N and prove productive success."}}
module.exports={ledger,referenceParameters};
