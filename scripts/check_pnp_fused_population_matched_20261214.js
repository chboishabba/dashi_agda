'use strict';
// Johl Brown / DASHI. Same original final boundary comparison, exact count and cap.
const J=require('./check_pnp_joint_boundary_population_20261214.js');const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results,old=require('./receipts/pnp_adaptive_population_windows_20261214.json').results,base=require('./receipts/pnp_joint_boundary_windows_20261214.json').results;
function compare(n,C,pools,records){
 let pool=pools.flat(),T={queries:0,matchedComplete:0,additionalFusedComplete:0,additionalSeparateComplete:0,bothUnknown:0,separateWork:0,fusedWork:0,separatePeak:0,fusedPeak:0,fusedFrontier:0,forwardLiveInputs:0,positive:0,matchedSeparateWork:0,matchedFusedWork:0},details=[];
 for(const w of records){if(!w.live)continue;
  let U=[...new Set(pool[w.i].concat(pool[w.j]))],us=new Set(U);
  // The adaptive receipt stores the final boundary size and every added original ID,
  // but not its initial row list; caller attaches the exact initial window.
  let B=new Set(w.initialB);for(let a of w.history)for(let r of C[a.added])B.add(r);
  if(B.size!==w.boundary)throw Error("receipt boundary mismatch");
  let V=C.flatMap((a,j)=>!us.has(j)&&a.every(r=>B.has(r))?[j]:[]);
  let a=J.jointBoundary(n,C,U,V,[...B],350000),b=J.jointBoundary(n,C,U,V,[...B],350000,"fused");
  T.queries++;T.forwardLiveInputs++;T.separateWork+=a.work;T.fusedWork+=b.work;T.separatePeak=Math.max(T.separatePeak,a.peak);T.fusedPeak=Math.max(T.fusedPeak,b.peak);T.fusedFrontier=Math.max(T.fusedFrontier,b.frontierWidth??0);
  if(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN"){if(a.count!==b.count||a.status!==b.status)throw Error("matched mismatch");T.matchedComplete++;T.matchedSeparateWork+=a.work;T.matchedFusedWork+=b.work}else if(a.status==="UNKNOWN"&&b.status!=="UNKNOWN")T.additionalFusedComplete++;else if(a.status!=="UNKNOWN")T.additionalSeparateComplete++;else T.bothUnknown++;
  T.positive+=Number(a.status==="WITNESS"||b.status==="WITNESS");details.push({i:w.i,j:w.j,boundary:B.size,V:V.length,separate:a,fused:b})
 }
 return {metrics:T,details}
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let a=retained.find(x=>x.seed===o.seed),b=old.find(x=>x.seed===o.seed),c=base.find(x=>x.seed===o.seed);let records=b.records.map((w,i)=>({...w,initialB:c.records[i].B}));results.push({seed:o.seed,...compare(n,C,a.pools,records)})}return {}});return results}
module.exports={compare,actual};if(require.main===module)console.log(JSON.stringify(actual()));
