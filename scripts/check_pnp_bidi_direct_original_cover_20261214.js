'use strict';
// Johl Brown / DASHI, agent-assisted. Original-source exact cover, reversible incidence domains (classical Algorithm X / Knuth); direct C1 bypass, no planted labels.
const G={exports:require('./check_pnp_bidi_partition_synthesis_20261214.js')},ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results;
function direct(n,C,carriers=[],cap=25000000,seed=369,mode="vote"){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},T={nodes:0,branches:0,dead:0,units:0,maxRank:0,retainedVotes:0};
 const bit=i=>1n<<BigInt(i),idx=v=>(v&-v).toString(2).length-1,rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 try{
  let posts=Array.from({length:n},()=>[]),m=C.length,live=new Uint8Array(m).fill(1),unpaid=new Uint8Array(n).fill(1),degree=new Int32Array(n),vote=new Int32Array(m),trail=[],path=[],best=[],buckets=[];
  pay(n+m);for(let j=0;j<m;j++){if(C[j].length!==3||new Set(C[j]).size!==3)throw Error("triple");for(let r of C[j]){pay();if(r<0||r>=n)throw Error("row");posts[r].push(j);degree[r]++}}
  for(let p of carriers){let rows=new Set();for(let j of p){pay();vote[j]++;for(let r of C[j]){pay();if(rows.has(r))throw Error("carrier");rows.add(r)}}}
  let max=Math.max(...degree);buckets=Array(max+1).fill(0n);pay(max+1+n);for(let r=0;r<n;r++)buckets[degree[r]]|=bit(r);
  function change(r,d){pay();if(unpaid[r])buckets[degree[r]]&=~bit(r);degree[r]+=d;if(unpaid[r])buckets[degree[r]]|=bit(r)}
  function select(j){
   pay();let save=trail.length;for(let r of C[j]){pay();if(!unpaid[r])throw Error("overlap");unpaid[r]=0;buckets[degree[r]]&=~bit(r)}
   for(let r of C[j])for(let k of posts[r]){pay();if(!live[k])continue;live[k]=0;trail.push(k);for(let s of C[k])change(s,-1)}
   path.push(j);return save
  }
  function undo(j,save){pay();path.pop();while(trail.length>save){pay();let k=trail.pop();live[k]=1;for(let s of C[k])change(s,1)}for(let r of C[j]){pay();unpaid[r]=1;buckets[degree[r]]|=bit(r)}}
  function go(){
   pay();T.nodes++;if(path.length>T.maxRank){T.maxRank=path.length;pay(path.length);best=path.slice()}
   if(path.length*3===n)return path.slice();
   if(buckets[0]){T.dead++;return null}
   let d=1;while(d<=max&&!buckets[d]){pay();d++}if(d>max)throw Error("unpaid state");
   if(d===1)T.units++;
   let r=idx(buckets[d]);
   // Prefer a constrained row whose alternatives intersect fewer future
   // source obligations. Seeded rotation only changes complete branch order.
   if(mode==="random"){let a=buckets[d],offset=rnd()%8;while(offset--&&a&(a-1n)){pay();a&=a-1n}r=idx(a)}
   let opts=[];for(let j of posts[r]){pay();if(!live[j])continue;let score=0;for(let s of C[j]){pay();score+=degree[s]}opts.push({j,score,vote:vote[j],tie:rnd()})}
   if(opts.length!==d)throw Error("domain count");
   opts.sort((a,b)=>mode==="vote"?b.vote-a.vote||a.score-b.score||a.tie-b.tie:mode==="least"?a.score-b.score||a.tie-b.tie:a.tie-b.tie);
   for(let o of opts){pay();T.branches++;let save=select(o.j),z=go();if(z)return z;undo(o.j,save)}
   return null
  }
  let z=go();if(z){pay(n+z.length);let rows=new Uint8Array(n);for(let j of z)for(let r of C[j]){pay();rows[r]++}if(z.length!==n/3||!rows.every(x=>x===1))throw Error("witness replay");T.retainedVotes=z.reduce((s,j)=>s+vote[j],0);return {status:"WITNESS",work,...T,chosen:z}}
  return {status:"REFUSED",work,...T,best}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,...T};throw e}
}
function campaign(){let s=369514,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},T={fixtures:0,subsets:0,queries:0,caps:0,yes:0,no:0};
 for(let t=0;t<400;t++){let n=3*(2+rnd(3)),C=[];for(let i=0;i<3+rnd(11);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
 let yes=false;for(let a=0;a<2**C.length;a++){T.subsets++;let Y=C.flatMap((_,j)=>a>>j&1?[j]:[]);if(Y.length===n/3&&new Set(Y.flatMap(j=>C[j])).size===n)yes=true}
 for(let mode of ["vote","least","random"]){let z=direct(n,C,[],1e7,369,mode);if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("oracle");if(direct(n,C,[],z.work-1,369,mode).status!=="UNKNOWN")throw Error("cap");T.queries++;T.caps++;T.yes+=Number(yes);T.no+=Number(!yes)}T.fixtures++
 }return T}
function actual(){let results=[];G.exports.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let p=ret.find(x=>x.seed===o.seed).closure.queue.map(x=>x.P),r={seed:o.seed,attempts:[]};let cap=50000000;
 for(let [mode,seed] of [["vote",369],["least",370],["random",369],["random",370]]){let z=direct(n,C,p,Math.min(12500000,cap),seed,mode);cap-=z.work;r.attempts.push({mode,seed,...z});if(z.status==="WITNESS"||z.status==="REFUSED")break}results.push(r)}return {}});return results}
module.exports={direct,campaign,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:actual()}));
