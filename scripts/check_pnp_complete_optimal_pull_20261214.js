'use strict';
// Johl Brown / DASHI, agent-assisted. Complete small optimal populations and source-owned bounded gain.
const J=require('./check_pnp_joint_boundary_population_20261214.js'),G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),R=require('./check_pnp_optimal_residual_pull_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results,matched=require('./receipts/pnp_minimum_population_matched_20261214.json').results;
function threeGain(n,C,P,S,pay){
 const {post,masks,byMask,full}=S;let owner=new Int32Array(n).fill(-1),occ=0n;pay(n);for(let j of P){pay();if(occ&masks[j])throw Error("packing");occ|=masks[j];for(let r of C[j]){pay();owner[r]=j}}
 let H=full^occ,h=(H&-H).toString(2).length-1,tests=0,probes=0;
 function fill(M,t){pay();tests++;if(!t)return M===0n?[]:null;if(t===1){let j=byMask.get(M);return j===undefined?null:[j]}
  let r=(M&-M).toString(2).length-1;for(let j of post[r]){pay();if((M&masks[j])!==masks[j])continue;let q=fill(M^masks[j],t-1);if(q)return [j,...q]}return null
 }
 for(let j of post[h]){pay();let a=[...new Set(C[j].map(r=>owner[r]).filter(x=>x>=0))];pay(3);let free=H;for(let x of a){pay();free|=masks[x]}
  function pull(start,removed,M){pay();probes++;let q=fill(M^masks[j],removed.length);if(q)return {gain:P.filter(x=>!removed.includes(x)).concat(j,q),removed,added:[j,...q]};
   if(removed.length===3)return null;
   for(let i=start;i<P.length;i++){pay();let x=P[i];if(a.includes(x))continue;let z=pull(i+1,removed.concat(x),M|masks[x]);if(z)return z}
   return null
  }
  let q=pull(0,a,free);if(q)return {...q,tests,probes}
 }return {gain:null,tests,probes}
}
function tests(){let seed=369211,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={fixtures:0,subsets:0,positive:0,negative:0};
 for(let t=0;t<450;t++){let n=3*(3+rnd(3)),k=n/3,C=Array.from({length:k-1},(_,i)=>[3*i,3*i+1,3*i+2]),P=C.map((_,j)=>j);for(let i=0;i<3+rnd(9);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}if(t%4===0)C.push([n-3,n-2,n-1]);
  let z=threeGain(n,C,P,R.source(n,C,()=>{}),()=>{}),yes=false;for(let m=0;m<2**C.length;m++){T.subsets++;let ids=C.flatMap((_,j)=>m>>j&1?[j]:[]);if(ids.length===k&&P.filter(j=>!ids.includes(j)).length<=3&&new Set(ids.flatMap(j=>C[j])).size===n)yes=true}
  if(Boolean(z.gain)!==yes)throw Error("three-owner oracle");if(z.gain&&new Set(z.gain.flatMap(j=>C[j])).size!==n)throw Error("replay");T.fixtures++;T.positive+=Number(yes);T.negative+=Number(!yes)
 }return T
}
function complete(n,C,pools,details,cap=25000000){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},T={windows:0,reopened:0,unopened:0,paths:0,distinctSeeds:0,states:0,neutralEdges:0,threeQueries:0,threeProbes:0,threeTests:0,duplicates:0},queue=[],seen=new Set(),pool=pools.flat(),records=[];
 function admit(P,origin){pay(P.length);let p=P.slice().sort((a,b)=>a-b),key=p.join(",");if(seen.has(key)){T.duplicates++;return}seen.add(key);queue.push({P:p,origin})}
 try{
  let S=R.source(n,C,pay);
  for(let w of details){if(w.rank!==n/3-1)continue;T.windows++;let U=[...new Set(pool[w.i].concat(pool[w.j]))];pay(U.length+w.B.length+w.V.length);let z=J.jointBoundary(n,C,U,w.V,w.B,Math.min(1000000,cap-work),"minimum",[],64);pay(z.work);
   if(z.status==="UNKNOWN"||!z.allOptimal){T.unopened++;admit(w.chosen,{i:w.i,j:w.j,fallback:true});continue}
   if(z.rank!==w.rank||z.count!==w.count)throw Error("reopen mismatch");T.reopened++;T.paths+=z.allOptimal.length;for(let p of z.allOptimal)admit(p,{i:w.i,j:w.j});records.push({i:w.i,j:w.j,count:z.count,allOptimal:z.allOptimal,work:z.work})
  }
  T.distinctSeeds=queue.length;
  for(let head=0;head<queue.length;head++){pay();let {P,origin}=queue[head],z=R.nearStep(n,C,P,S,pay);T.states++;
   if(!z.gain){T.threeQueries++;let q=threeGain(n,C,P,S,pay);T.threeProbes+=q.probes;T.threeTests+=q.tests;if(q.gain)z=q}
   if(z.gain){pay(n);let rows=new Uint8Array(n);for(let j of z.gain)for(let r of C[j]){pay();rows[r]++}if(z.gain.length!==n/3||!rows.every(x=>x===1))throw Error("gain replay");return {status:"WITNESS",work,metrics:T,records,chosen:z.gain,origin,predecessor:P,removed:z.removed,added:z.added}}
   for(let e of z.neutral){pay();T.neutralEdges++;admit(P.filter(j=>j!==e.removed).concat(e.added),{parent:head,...e})}
  }
  return {status:T.unopened?"UNKNOWN":"SCOPED_REFUSED",work,metrics:T,records,states:queue.length}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,metrics:T,records};throw e}
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let a=retained.find(x=>x.seed===o.seed),b=matched.find(x=>x.seed===o.seed);results.push({seed:o.seed,...complete(n,C,a.pools,b.details)})}return {}});return results}
module.exports={threeGain,tests,complete,actual};if(require.main===module)console.log(JSON.stringify({tests:tests(),actual:actual()}));
