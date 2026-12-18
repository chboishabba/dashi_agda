'use strict';
// Johl Brown / DASHI, agent-assisted. Replays retained source-address portfolio; scoped only.
const Bidi=require('./check_pnp_bidi_partition_synthesis_20261214.js');const {backwardPull:pull}=require('./check_pnp_defect_carrier_core_pull_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results;
function actualPull(n,C,pools,cap=25000000){
 const pool=pools.flatMap((p,E)=>p.map(Z=>({Z,E}))),pairs=[];let setup=0;
 for(let i=0;i<pool.length;i++){const S=new Set(pool[i].Z);setup+=pool[i].Z.length;for(let j=i+1;j<pool.length;j++){let dist=pool[j].Z.filter(v=>!S.has(v)).length;setup+=pool[j].Z.length;let E=pool[i].E+pool[j].E;pairs.push({i,j,dist,E});setup++}}
 pairs.sort((a,b)=>a.E-b.E||b.dist-a.dist||a.i-b.i||a.j-b.j);
 let work=0,queries=0,refused=0,unknown=0,coreCount=0,branches=0,corePrunes=0,witness=null,originPair=null,results=[];
 for(let a of pairs){if(cap-work<n+C.length)break;let z=pull(n,C,[pool[a.i].Z,pool[a.j].Z],2,Math.min(250000,cap-work));work+=z.work;queries+=z.queries;coreCount+=z.coreCount;branches+=z.branches;corePrunes+=z.corePrunes;results.push({i:a.i,j:a.j,E:a.E,dist:a.dist,...z});if(z.status==="WITNESS"){witness=z.chosen;originPair=[pool[a.i].Z,pool[a.j].Z];break}if(z.status==="UNKNOWN")unknown++;else refused++}
 return {cap,setup,pairsAttempted:results.length,refused,unknown,work,queries,coreCount,branches,corePrunes,witness,originPair,results}
}
function actual(){const results=[];Bidi.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let row=retained.find(x=>x.seed===o.seed);results.push({seed:o.seed,...actualPull(n,C,row.pools)})}return {}});return results}
module.exports={actualPull,actual};if(require.main===module)console.log(JSON.stringify(actual()));
