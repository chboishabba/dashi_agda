'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Classical deletion-based assumption/core minimization, original signed mixedSession reproof. A failed/capped deletion never removes an assumption. No C1 totality or native clock.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js'),D=require('./check_pnp_bidi_collective_demand_closure_20261214.js');
function minimize(n,C,seed,solver,allowance=100000,opt={}){
 let start=solver.work,m=C.length,all=C.map((_,j)=>j),P=seed.plus.slice(),Q=seed.minus.slice(),steps=[],T={queries:0,success:0,witness:0,unknown:0,positiveRemoved:0,negativeRemoved:0},ck=(v,s)=>{if(!v)throw Error(s)},tested=new Set(),cap=Math.min(allowance,solver.left);
 function probe(side,group){
  let rem=cap-(solver.work-start),reserve=2*m+P.length+Q.length+group.length+5;if(rem<reserve+200)return false;
  solver.pay(reserve);let drop=new Set(group),p=side==="plus"?P.filter(j=>!drop.has(j)):P.slice(),q=side==="minus"?Q.filter(j=>!drop.has(j)):Q.slice(),key=p.join(",")+"|"+q.join(",");
  if(tested.has(key))return false;tested.add(key);let omit=new Set(q),B=all.filter(j=>!omit.has(j));
  let z=solver.solve(p,B,Math.min(opt.probeCap??10000,cap-(solver.work-start)));T.queries++;
  if(z.status==="CORE"){ck(z.plus.every(j=>p.includes(j))&&z.minus.every(j=>q.includes(j)),"subset proof");T.success++;T.positiveRemoved+=P.length-z.plus.length;T.negativeRemoved+=Q.length-z.minus.length;P=z.plus;Q=z.minus;steps.push({side,group,plus:P.slice(),minus:Q.slice(),work:z.work});return true}
  if(z.status==="WITNESS"){T.witness++;let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(x=>x===1)&&p.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>!omit.has(j)),"deletion witness")}else T.unknown++;
  return false
 }
 // Broad to narrow. One successful replay may discharge many extra
 // assumptions by its own proof, not just the proposed block.
 for(let side of opt.order??["plus","minus"]){
  let a=side==="plus"?P:Q;
  for(let size=Math.max(1,Math.ceil(a.length/2));size>=1;size=Math.floor(size/2)){
   let snapshot=(side==="plus"?P:Q).slice();
   if(size===1&&opt.single===false)break;
   for(let at=0;at<snapshot.length;at+=size){
    let group=snapshot.slice(at,at+size).filter(j=>(side==="plus"?P:Q).includes(j));if(!group.length)continue;
    if(cap-(solver.work-start)<2*m+P.length+Q.length+group.length+205)break;
    probe(side,group);
   }
   if(cap-(solver.work-start)<2*m+P.length+Q.length+205||size===1)break;
  }
 }
 return {plus:P,minus:Q,work:solver.work-start,...T,steps};
}

function campaign(K){
 let seed=369621,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,seeds:0,strict:0,positiveRemoved:0,negativeRemoved:0,queries:0,globalChecks:0,replays:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<5+rnd(10);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[],all=C.map((_,j)=>j);
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  let ses=S.mixedSession(n,C,1e7);for(let i=0;i<4;i++){let B=all.filter(()=>rnd(4)!==0),P=[],rs=new Set();for(let j of B)if(rnd(5)===0&&C[j].every(r=>!rs.has(r))){P.push(j);C[j].forEach(r=>rs.add(r))}let z=ses.solve(P,B,1e6);if(z.status!=="CORE")continue;T.seeds++;
   let r=K.minimize(n,C,z,ses,100000),p=z.plus,q=z.minus;
   for(let step of r.steps){ck(step.plus.every(j=>p.includes(j))&&step.minus.every(j=>q.includes(j)),"monotone proof scope");let v=S.mixedSession(n,C,1e6).solve(step.plus,all.filter(j=>!step.minus.includes(j)),1e6);ck(v.status==="CORE","independent exact reproof");p=step.plus;q=step.minus;T.replays++}
   for(let y of Y){ck(!r.plus.every(j=>y.includes(j))||r.minus.some(j=>y.includes(j)),"global core");T.globalChecks++}
   ck(r.work<=100000&&r.plus.every(j=>z.plus.includes(j))&&r.minus.every(j=>z.minus.includes(j)),"cap/subset");T.strict+=Number(r.plus.length+r.minus.length<z.plus.length+z.minus.length);for(let k of ["positiveRemoved","negativeRemoved","queries"])T[k]+=r[k];
  }T.sources++;
 }return T;
}

function actualReplay(sources,ret,prior,prev,K,limit=25000000,queryCap=500000){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){let input=prev.find(x=>x.seed===seed),seeds=input.seeds,all=C.map((_,j)=>j),ses=S.mixedSession(n,C,limit),reduced=[],stats={queries:0,success:0,witness:0,unknown:0,positiveRemoved:0,negativeRemoved:0,strict:0,processed:0,unprocessed:0},proof=[];
  // Use an equal per-seed cap and keep all unmodified seeds if cutoff.
  let quota=Math.floor((limit-ses.work)/seeds.length);
  for(let i=0;i<seeds.length;i++){let z=seeds[i];if(ses.left<2000){stats.unprocessed++;reduced.push(z);continue}let q=K.minimize(n,C,z,ses,Math.min(quota,ses.left),{probeCap:10000});stats.processed++;for(let k of ["queries","success","witness","unknown","positiveRemoved","negativeRemoved"])stats[k]+=q[k];stats.strict+=Number(q.plus.length+q.minus.length<z.plus.length+z.minus.length);reduced.push({plus:q.plus,minus:q.minus});proof.push({i,...q})}
  // A second independent exact branch query checks each final reduced
  // core; keep original seed if its final replay is capped.
  let verifier=S.mixedSession(n,C,limit),verified=[],replayUnknown=0;
  for(let i=0;i<reduced.length;i++){let z=reduced[i],r=verifier.solve(z.plus,all.filter(j=>!z.minus.includes(j)),Math.min(100000,verifier.left));if(r.status==="UNKNOWN"){replayUnknown++;verified.push(seeds[i])}else{ck(r.status==="CORE","final reproof");verified.push(z)}}
  let dedup=new Map();for(let z of verified){let k=z.plus.slice().sort((a,b)=>a-b).join(",")+"|"+z.minus.slice().sort((a,b)=>a-b).join(",");dedup.set(k,z)}let compressed=[...dedup.values()];
  const width=a=>({count:a.length,positive:a.reduce((s,z)=>s+z.plus.length,0),negative:a.reduce((s,z)=>s+z.minus.length,0),mean:a.reduce((s,z)=>s+z.plus.length+z.minus.length,0)/a.length,min:Math.min(...a.map(z=>z.plus.length+z.minus.length))});
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],states=[],index=0;
  for(let a of prior.find(x=>x.seed===seed).attempts){let P=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.push({index,pins:P.slice(),bank:[...B]});for(let x of h.actions){if(x.kind==="release")P=P.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let arm={queries:0,core:0,witness:0,unknown:0,closureWork:0,seedUnits:0,seedCompatibility:0,compatibility:0,unit:0,removed:0,closureCore:0,details:[]},qses=S.mixedSession(n,C,limit),src=D.demandSource(n,C,compressed,qses.pay);
  for(let st of states){let z=D.compose(src,qses,st.pins,st.bank,Math.min(queryCap,qses.left));arm.queries++;arm[z.status.toLowerCase()]++;let q=z.closure;if(q){for(let k of ["seedUnits","seedCompatibility","compatibility","unit"])arm[k]+=q[k];arm.closureWork+=q.work;arm.removed+=q.released??0;arm.closureCore+=Number(q.status==="CORE")}
   if(z.status==="CORE"){ck(z.plus.every(j=>st.pins.includes(j))&&z.minus.every(j=>!st.bank.includes(j)),"scope");if(q?.status==="CORE")ck(D.independent(n,C,compressed,z.plus,all.filter(j=>!z.minus.includes(j))).status==="CORE","independent closure core")}
   if(z.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&st.pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>st.bank.includes(j)),"witness")}
   arm.details.push({index:st.index,...z})
  }arm.stats=qses.stats();results.push({seed,quota,stats,work:ses.work,replayWork:verifier.work,replayUnknown,raw:width(seeds),reduced:width(verified),compressed:width(compressed),cores:compressed,proof,arm})
 }return results
}
function actual(){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,prev=require('./receipts/pnp_bidi_signed_domain_semijoin_actual_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,prev,{minimize})}
module.exports={minimize,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({minimize})));
