'use strict';
// Johl Brown / DASHI, agent-assisted. Reproduce all persistent owner modes on the same retained original inputs.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),J=require('./check_pnp_collective_anchored_demand_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_forced_owner_transport_20261214.json').results;
function replay(){
 let results=[];
 G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let q=ret.find(x=>x.seed===o.seed).closure.queue;for(let L of [8,10])for(let i=0;i<q.length;i++){let row={seed:o.seed,i,L,modes:{}};for(let m of ["transport","transportCore","bitDomain","propagate","unitBatch"]){row.modes[m]=J.anchored(n,C,q[i].P,L,1000000,m)}let p=prior.find(x=>x.seed===o.seed&&x.i===i&&x.L===L);for(let m of ["bitDomain","propagate"])if(row.modes[m].status!==p[m].status||row.modes[m].work!==p[m].work)throw Error("exact prior replay "+m);results.push(row)}}return {}});
 return results
}
const modes=['transport','transportCore','bitDomain','propagate','unitBatch'];module.exports={replay};if(require.main===module)console.log(JSON.stringify({tests:Object.fromEntries(modes.map(m=>[m,J.campaign(m)])),results:replay()}));
