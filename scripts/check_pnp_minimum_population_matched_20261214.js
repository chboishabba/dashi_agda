'use strict';
const J=require('./check_pnp_joint_boundary_population_20261214.js'),G=require('./check_pnp_bidi_partition_synthesis_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results,old=require('./receipts/pnp_adaptive_population_windows_20261214.json').results,base=require('./receipts/pnp_joint_boundary_windows_20261214.json').results;
function matched(n,C,pools,records){
 let pool=pools.flat(),T={queries:0,complete:0,unknown:0,empty:0,full:0,bestRank:0,rankHistogram:{},work:0,peak:0,optimalMultiple:0,maxPopulation:"0",maxHoleSupport:0},details=[];
 for(const w of records){if(!w.live)continue;
  let U=[...new Set(pool[w.i].concat(pool[w.j]))],us=new Set(U),B=new Set(w.initialB);for(let a of w.history)for(let r of C[a.added])B.add(r);if(B.size!==w.boundary)throw Error("boundary replay");
  let V=C.flatMap((a,j)=>!us.has(j)&&a.every(r=>B.has(r))?[j]:[]),z=J.jointBoundary(n,C,U,V,[...B],1000000,"minimum");
  T.queries++;T.work+=z.work;T.peak=Math.max(T.peak,z.peak);if(z.status==="UNKNOWN")T.unknown++;else if(z.status==="REFUSED")T.empty++;else{T.complete++;T.bestRank=Math.max(T.bestRank,z.rank);T.rankHistogram[z.rank]=(T.rankHistogram[z.rank]??0)+1;T.full+=Number(z.status==="WITNESS");T.optimalMultiple+=Number(BigInt(z.count)>1n);if(BigInt(z.count)>BigInt(T.maxPopulation))T.maxPopulation=z.count;T.maxHoleSupport=Math.max(T.maxHoleSupport,z.marginal.filter(v=>v!=="0").length)}
  details.push({i:w.i,j:w.j,B:[...B],V,...z})
 }
 return {metrics:T,details}
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let a=retained.find(x=>x.seed===o.seed),b=old.find(x=>x.seed===o.seed),c=base.find(x=>x.seed===o.seed);results.push({seed:o.seed,...matched(n,C,a.pools,b.records.map((w,i)=>({...w,initialB:c.records[i].B})))})}return {}});return results}
module.exports={matched,actual};if(require.main===module)console.log(JSON.stringify(actual()));
