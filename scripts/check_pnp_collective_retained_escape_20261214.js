'use strict';
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),E=require('./check_pnp_collective_owner_escape_20261214.js'),A=require('./check_pnp_collective_anchored_demand_20261214.js');const prev=require('./receipts/pnp_collective_owner_escape4_20261214.json').results,base=require('./receipts/pnp_collective_owner_escape_20261214.json').results;
function continuation(n,C,row,oldRow){
 let z=E.actual(n,C,{records:[{allOptimal:row.records.map(r=>r.P)}]},5,25000000),oldKeys=new Set(oldRow.records.map(x=>x.P.slice().sort((a,b)=>a-b).join(","))),fresh=z.queue.filter(x=>!oldKeys.has(x.P.join(",")));
 let checks=[],work=0;
 for(let p of fresh)for(let L of [8,10,63]){let q=A.anchored(n,C,p.P,L,1000000);work+=q.work;checks.push({origin:p.origin,L,...q});if(q.status==="WITNESS")return {closure:z,fresh,checks,work,witness:q.chosen}}
 return {closure:z,fresh,checks,work,witness:null}
}
function run(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...continuation(n,C,prev.find(r=>r.seed===o.seed),base.find(r=>r.seed===o.seed))});return {}});return results}
module.exports={continuation,run};if(require.main===module)console.log(JSON.stringify(run()));
