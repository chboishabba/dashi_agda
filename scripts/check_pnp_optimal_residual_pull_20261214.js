'use strict';
// Johl Brown / DASHI, agent-assisted. Original-ID joint residual reopening and scoped neutral/gain closure.
const J=require('./check_pnp_joint_boundary_population_20261214.js'),G=require('./check_pnp_bidi_partition_synthesis_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results,matched=require('./receipts/pnp_minimum_population_matched_20261214.json').results;
function source(n,C,pay){
 const post=Array.from({length:n},()=>[]),masks=[],byMask=new Map();pay(n+C.length);
 for(let j=0;j<C.length;j++){let a=C[j];if(a.length!==3||new Set(a).size!==3)throw Error("triple");let m=0n;for(let r of a){pay();if(!Number.isInteger(r)||r<0||r>=n)throw Error("row");post[r].push(j);m|=1n<<BigInt(r)}masks.push(m);if(!byMask.has(m))byMask.set(m,j)}
 return {post,masks,byMask,full:(1n<<BigInt(n))-1n}
}
function nearStep(n,C,P,S,pay){
 let {post,masks,byMask,full}=S,owner=new Int32Array(n).fill(-1),occupied=0n;pay(n);
 for(let j of P){pay();if(occupied&masks[j])throw Error("packing");occupied|=masks[j];for(let r of C[j]){pay();owner[r]=j}}
 let holes=[];for(let r=0;r<n;r++){pay();if(owner[r]<0)holes.push(r)}if(holes.length!==3)throw Error("three holes required");
 let H=full^occupied,neutral=[],pulls=0,coverTests=0;
 function blockers(j){let a=new Set();for(let r of C[j]){pay();if(owner[r]>=0)a.add(owner[r])}return [...a]}
 function fill(M,t){
  pay();coverTests++;if(t===0)return M===0n?[]:null;
  if(t===1){let j=byMask.get(M);return j===undefined?null:[j]}
  let r=(M&-M).toString(2).length-1;for(let j of post[r]){pay();if((masks[j]&M)!==masks[j])continue;let k=byMask.get(M^masks[j]);if(k!==undefined)return [j,k]}return null
 }
 // Every gain covers this particular original hole. The blockers of that
 // column must be absent; at most two removed owners are allowed.
 for(let j of post[holes[0]]){pay();let a=blockers(j);if(a.length>2)continue;let free=H;for(let x of a){pay();free|=masks[x]}
  let f=fill(free^masks[j],a.length);pulls++;if(f)return {gain:P.filter(x=>!a.includes(x)).concat(j,f),removed:a,added:[j,...f],holes,neutral,pulls,coverTests};
  if(a.length===1)for(let x of P){pay();if(x===a[0])continue;let b=fill((free|masks[x])^masks[j],2);pulls++;if(b)return {gain:P.filter(y=>y!==a[0]&&y!==x).concat(j,b),removed:[a[0],x],added:[j,...b],holes,neutral,pulls,coverTests}}
 }
 let ids=new Set();for(let r of holes)for(let j of post[r]){pay();ids.add(j)}
 for(let j of ids){pay();let a=blockers(j);if(a.length===1)neutral.push({removed:a[0],added:j})}
 return {gain:null,holes,neutral,pulls,coverTests}
}
function campaign(){
 let seed=369218,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={fixtures:0,subsets:0,gains:0,refusals:0,neutralChecks:0};
 for(let t=0;t<600;t++){
  let n=3*(2+rnd(3)),k=n/3,C=Array.from({length:k-1},(_,i)=>[3*i,3*i+1,3*i+2]),P=C.map((_,j)=>j);
  for(let i=0;i<3+rnd(8);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}
  if(t%3===0)C.push([n-3,n-2,n-1]);let S=source(n,C,()=>{}),z=nearStep(n,C,P,S,()=>{}),yes=false,expected=[];
  for(let mask=0;mask<2**C.length;mask++){T.subsets++;let ids=C.flatMap((_,j)=>mask>>j&1?[j]:[]),rs=new Set(ids.flatMap(j=>C[j]));if(rs.size!==3*ids.length)continue;
   if(ids.length===k&&P.filter(j=>!ids.includes(j)).length<=2)yes=true;
   if(ids.length===k-1&&P.filter(j=>!ids.includes(j)).length===1){let a=P.find(j=>!ids.includes(j)),b=ids.find(j=>!P.includes(j));if(C[b].some(r=>r>=n-3))expected.push(a+":"+b)}
  }
  if(Boolean(z.gain)!==yes)throw Error("gain oracle");
  if(z.gain){if(z.gain.length!==k||new Set(z.gain.flatMap(j=>C[j])).size!==n)throw Error("gain replay");T.gains++}
  else{let actual=z.neutral.map(x=>x.removed+":"+x.added);if(actual.sort().join()!==expected.sort().join())throw Error("neutral oracle");T.refusals++;T.neutralChecks+=actual.length}
  T.fixtures++
 }return T
}
function productive(n,C,pools,details,cap=25000000){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},T={inputWindows:0,probeQueries:0,probeUnknown:0,profiles:0,positiveProfiles:0,seedPackings:0,states:0,neutralEdges:0,duplicateStates:0,pulls:0,coverTests:0,peakQueue:0},receipts=[],queue=[],seen=new Set(),pool=pools.flat();
 function admit(P,origin){pay(P.length);let p=P.slice().sort((a,b)=>a-b),key=p.join(",");if(seen.has(key)){T.duplicateStates++;return}seen.add(key);queue.push({P:p,origin});T.peakQueue=Math.max(T.peakQueue,queue.length)}
 try{
  let S=source(n,C,pay);
  for(let w of details){if(w.rank!==n/3-1)continue;T.inputWindows++;let U=[...new Set(pool[w.i].concat(pool[w.j]))],B=w.B,V=w.V,rs=B.filter((r,i)=>w.marginal[i]!=="0"),probes=[];pay(U.length+B.length+V.length);
   for(let i=0;i<rs.length;i++)for(let j=i+1;j<rs.length;j++)for(let k=j+1;k<rs.length;k++){pay();probes.push([rs[i],rs[j],rs[k]])}
   T.profiles+=probes.length;admit(w.chosen,{i:w.i,j:w.j,missing:w.missing,kind:"representative"});
   let z=J.jointBoundary(n,C,U,V,B,Math.min(1000000,cap-work),"minimum",probes);pay(z.work);T.probeQueries++;
   if(z.status==="UNKNOWN"){T.probeUnknown++;continue}
   if(z.rank!==w.rank||z.count!==w.count||z.probes.reduce((a,b)=>a+BigInt(b),0n)!==BigInt(z.count))throw Error("joint full residual partition");
   let hist=[];for(let i=0;i<probes.length;i++){pay();if(z.probes[i]==="0")continue;T.positiveProfiles++;hist.push({holes:probes[i],count:z.probes[i],chosen:z.probeWitnesses[i]});admit(z.probeWitnesses[i],{i:w.i,j:w.j,missing:probes[i],kind:"joint-profile"})}
   receipts.push({i:w.i,j:w.j,count:z.count,profiles:hist,work:z.work})
  }
  T.seedPackings=queue.length;
  for(let head=0;head<queue.length;head++){pay();let {P,origin}=queue[head],z=nearStep(n,C,P,S,pay);T.states++;T.pulls+=z.pulls;T.coverTests+=z.coverTests;
   if(z.gain){pay(n);let rows=new Uint8Array(n);for(let j of z.gain)for(let r of C[j]){pay();rows[r]++}if(z.gain.length!==n/3||!rows.every(x=>x===1))throw Error("actual gain");return {status:"WITNESS",work,metrics:T,receipts,chosen:z.gain,origin,predecessor:P,removed:z.removed,added:z.added}}
   for(let e of z.neutral){pay();T.neutralEdges++;admit(P.filter(j=>j!==e.removed).concat(e.added),{parent:head,...e})}
  }
  return {status:"SCOPED_REFUSED",work,metrics:T,receipts,states:queue.length,scope:"No <=2-owner gain from one-swap neutral closure of supplied profile representatives; not every optimal selection if profile multiplicity >1."}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,metrics:T,receipts};throw e}
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let a=retained.find(x=>x.seed===o.seed),b=matched.find(x=>x.seed===o.seed);results.push({seed:o.seed,...productive(n,C,a.pools,b.details)})}return {}});return results}
module.exports={source,nearStep,campaign,productive,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),actual:actual()}));
