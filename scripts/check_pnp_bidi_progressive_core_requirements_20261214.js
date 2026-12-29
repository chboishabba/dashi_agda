'use strict';
// Johl Brown / DASHI, agent-assisted. Joint core requirement retention with heuristic exploration floor, no global exclusion from floor or cap.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),J=require('./check_pnp_bidi_original_core_pull_20261214.js'),R=require('./check_pnp_bidi_collective_core_requirements_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results;
function progressive(n,C,carriers,limit=25000000){
 let S=J.session(n,C,limit,128),cores=[],coreSet=new Set(),attempts=[],chosen=null,bit=i=>1n<<BigInt(i),toMask=a=>{let m=0n;for(let j of a){S.pay();m|=bit(j)}return m},T={plans:0,uniqueCores:0,coreReuse:0,releaseFloor:0,soft:0,complete:0,unknown:0};
 // Use at most four source-derived bases, not planted endpoints.
 const indices=[...new Set([0,Math.floor(carriers.length/3),Math.floor(carriers.length*2/3),carriers.length-1])];
 try{
 for(let i of indices){if(S.left<5000)break;let P=carriers[i],trail=[],before=S.work,soft=[],floor=0,seen=new Set(),allowance=Math.ceil(limit/indices.length),record={i,work:0,trail};attempts.push(record);
  try{
  while(S.left>5000&&S.work-before<allowance){
   let plan=R.requirements(P,cores,soft,S.pay,(Math.imul(i+1,369)+trail.length)>>>0);if(!plan)break;
   let pins=plan.pins.slice(),released=plan.released.slice();while(released.length<floor&&pins.length){let j=S.release(pins,pins,(Math.imul(i+1,369)+trail.length+released.length)>>>0,trail.length%3===2?"random":"geometry");pins=pins.filter(x=>x!==j);released.push(j)}
   let key=pins.slice().sort((a,b)=>a-b).join(",");S.pay(pins.length+1);if(seen.has(key)){if(floor>=P.length)break;floor++;continue}seen.add(key);
   T.plans++;T.releaseFloor=Math.max(T.releaseFloor,floor);T.coreReuse+=plan.requirements;
   let remaining=Math.min(S.left,allowance-(S.work-before));if(remaining<1000)break;
   let z=S.solve(pins,Math.min(remaining,750000), "plain");trail.push({floor,pins,released,requirements:plan.requirements,...z});
   if(z.status==="WITNESS"){chosen=z.chosen;break}
   if(z.status==="CORE"){T.complete++;let K=toMask(z.core);if(!K)break;if(!coreSet.has(K)){coreSet.add(K);cores.push(K);T.uniqueCores++}else throw Error("planner violated known core")}
   else{T.unknown++;if(!pins.length)break;soft.push(toMask(pins));T.soft++}
   // A policy exploration floor, NOT a proven lower bound on release.
   floor=Math.max(floor+2,released.length+1);
  }
  }finally{record.work=S.work-before}if(chosen)break
 }
 }catch(e){if(e!==S.stop)throw e}
 return {status:chosen?"WITNESS":"UNKNOWN",...S.stats(),planner:T,attempts,chosen}
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...progressive(n,C,ret.find(x=>x.seed===o.seed).closure.queue.map(x=>x.P))});return {}});return results}
module.exports={progressive,actual};if(require.main===module)console.log(JSON.stringify(actual()));
