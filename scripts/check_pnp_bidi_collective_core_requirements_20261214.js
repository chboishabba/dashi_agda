'use strict';
// Johl Brown / DASHI, agent-assisted. Original core-guided joint retention, classical hitting set (greedy, not minimum cardinality).
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),J=require('./check_pnp_bidi_original_core_pull_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results;
function requirements(P,cores,soft,pay,seed){
 const bit=i=>1n<<BigInt(i),idx=v=>(v&-v).toString(2).length-1;let M=0n;for(let j of P){pay();M|=bit(j)}
 let H=[],seen=new Set();for(let K of cores.concat(soft)){pay();if((K&M)!==K||seen.has(K))continue;if(!K)return null;seen.add(K);H.push(K)}
 // Backward row/refusal cores are joint hit constraints. The forward
 // relation is a set of actual retained original columns, not a
 // sequence of deletions. Construct a hitting set, then restore every
 // redundant release (maximal retained set relative to these clauses).
 let D=0n,active=H.slice(),chosen=[];
 while(active.length){let votes=new Map();for(let K of active)for(let v=K;v;v&=v-1n){pay();let a=v&-v;votes.set(a,(votes.get(a)??0)+1)}
  let pick=0n,best=-1,tie=Infinity;for(let [a,count] of votes){pay();let k=(Math.imul(idx(a)+1,2654435761)^seed)>>>0;if(count>best||count===best&&k<tie){pick=a;best=count;tie=k}}
  if(!pick)throw Error("unpaid core");D|=pick;chosen.push(pick);let next=[];for(let K of active){pay();if(!(K&pick))next.push(K)}active=next
 }
 for(let a of chosen){pay();let E=D&~a,ok=true;for(let K of H){pay();if(!(K&E)){ok=false;break}}if(ok)D=E}
 let pins=[],released=[];for(let j of P){pay();(D&bit(j)?released:pins).push(j)}
 for(let K of H){pay();if(!(K&D))throw Error("core replay")}
 return {pins,released,requirements:H.length}
}
function collective(n,C,carriers,limit=25000000){
 let S=J.session(n,C,limit,256),cores=[],coreSet=new Set(),attempts=[],chosen=null,bit=i=>1n<<BigInt(i),toMask=a=>{let m=0n;for(let j of a){S.pay();m|=bit(j)}return m},T={coreReuse:0,uniqueCores:0,plans:0,readded:0,soft:0,complete:0,unknown:0};
 try{
 for(let i=0;i<carriers.length;i++){
  if(S.left<5000)break;let P=carriers[i],soft=[],trail=[],before=S.work,previous=new Set(P);
  while(S.left>5000&&S.work-before<Math.ceil(limit/carriers.length)){
   let plan=requirements(P,cores,soft,S.pay,(Math.imul(i+1,369)+trail.length)>>>0);if(!plan)break;T.plans++;for(let j of plan.pins){S.pay();if(!previous.has(j))T.readded++}previous=new Set(plan.pins);
   let z=S.solve(plan.pins,Math.min(350000,S.left),"plain");trail.push({...plan,...z});if(z.status==="WITNESS"){chosen=z.chosen;break}
   if(z.status==="CORE"){T.complete++;let K=toMask(z.core);if(!K)break;if(!coreSet.has(K)){coreSet.add(K);cores.push(K);T.uniqueCores++}else throw Error("known core violated by planner")}
   else{T.unknown++;if(!plan.pins.length)break;soft.push(toMask(plan.pins));T.soft++}
   T.coreReuse+=plan.requirements
  }
  attempts.push({i,work:S.work-before,trail});if(chosen)break
 }
 }catch(e){if(e!==S.stop)throw e}
 return {status:chosen?"WITNESS":"UNKNOWN",...S.stats(),planner:T,attempts,chosen}
}
function campaign(){let seed=369710,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={fixtures:0,requirements:0,minimal:0,empty:0};
 for(let t=0;t<800;t++){let m=1+rnd(16),P=Array.from({length:m},(_,i)=>i),K=[];for(let i=0;i<rnd(30);i++){let a=0n;for(let j=0;j<m;j++)if(rnd(4)===0)a|=1n<<BigInt(j);K.push(a)}
 let z=requirements(P,K,[],()=>{},seed);if(K.includes(0n)){if(z!==null)throw Error("empty");T.empty++}else{let R=z.released.reduce((a,j)=>a|1n<<BigInt(j),0n);if(!K.every(k=>k&R))throw Error("hit");for(let j of z.released){if(K.every(k=>k&(R&~(1n<<BigInt(j)))))throw Error("redundant");T.minimal++}}T.fixtures++;T.requirements+=K.length
 }return T
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...collective(n,C,ret.find(x=>x.seed===o.seed).closure.queue.map(x=>x.P))});return {}});return results}
module.exports={requirements,collective,campaign,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:actual()}));
