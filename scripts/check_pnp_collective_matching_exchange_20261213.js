'use strict';
function exchangeCampaign(D,S,L){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let stats={sources:0,probes:0,inhabited:0,matchings:0,solved:0,strict:0,stalls:0,inhabitedStalls:0,moves:0,work:0,capChecks:0,plateauRecovered:0,plateauRemaining:0,plateauExtraWork:0,neutralMoves:0,plateauCaps:0},adverse=null;
 for(let t=0;t<1000;t++){
  let k=t<256?2:3+rnd(2),T=[];
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(4)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),sat=false;
  function rec(a,B,C){if(a===k){sat=true;return}for(let j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);
  stats.sources++;stats.inhabited+=sat;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   stats.probes++;let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;stats.matchings++;
   let work=0,w=D.exchange(k,T,A,p,q,z.chosen,(n=1)=>work+=n,4);
   if(w.debt>w.initialDebt||w.moves>w.initialDebt||w.initialDebt-w.debt<w.moves)throw Error("strict debt");
   if(!w.debt&&!sat)throw Error("false witness");
   stats.solved+=!w.debt;stats.strict+=w.debt<w.initialDebt;stats.stalls+=!!w.debt;stats.inhabitedStalls+=!!w.debt&&sat;stats.moves+=w.moves;stats.work+=work;
   if(w.debt&&sat){
    if(!adverse)adverse={k,T,p,q,initial:z.chosen,initialDebt:w.initialDebt,endDebt:w.debt};
    let nw=0,v=D.exchange(k,T,A,p,q,z.chosen,(n=1)=>nw+=n,4,64);
    if(v.debt>w.debt||v.moves>v.initialDebt||v.neutralMoves>v.moves)throw Error("neutral macro debt");
    stats.plateauRecovered+=!v.debt;stats.plateauRemaining+=!!v.debt;stats.plateauExtraWork+=nw-work;stats.neutralMoves+=v.neutralMoves;
    const cut=Symbol();let used=0,refused=false;try{D.exchange(k,T,A,p,q,z.chosen,(n=1)=>{if(used+n>nw-1)throw cut;used+=n},4,64)}catch(e){if(e!==cut)throw e;refused=true}
    if(!refused||used>nw-1)throw Error("plateau cap");stats.plateauCaps++;
   }
   const stop=Symbol();let used=0,refused=false;try{D.exchange(k,T,A,p,q,z.chosen,(n=1)=>{if(used+n>work-1)throw stop;used+=n},4)}catch(e){if(e!==stop)throw e;refused=true}
   if(!refused||used>work-1)throw Error("cap");stats.capChecks++;
  }
 }
 let dense=[],gseed=3691214;const grnd=n=>{gseed=(Math.imul(gseed,1664525)+1013904223)>>>0;return(gseed>>>8)%n};for(const a of S.fixtureSources()){
  let digest=2166136261;for(let c of a.F)for(let l of [...c,0])digest=Math.imul(digest^l,16777619)>>>0;
  const row={k:a.k,t:a.t,digest};for(const [key,opt] of [["baseline",{rootAfter:128}],["delayed",{rootAfter:128,rootExchange:{cap:200000,length:4}}],["earlyOnly",{rootAfter:1}],["early",{rootAfter:1,rootExchange:{cap:200000,length:4}}],["plateau",{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64}}]]){
   const z=S.originalWitness(a.n,a.F,80000000,L,{...opt,maxRows:0,period:1,probes:1,retain:0});
   if(z.status!=="WITNESS"||!a.F.every(c=>c.some(l=>z.witness[Math.abs(l)-1]===Number(l>0))))throw Error("original replay");
   row[key]={work:z.work,nodes:z.nodes,root:z.rootWitness,moves:z.exchangeMoves,exchange:z.exchangeWitness,exchangeWork:z.exchangeWork};
  }
   row.gauges=[];for(let g=0;g<2;g++){let perm=Array.from({length:a.n},(_,i)=>i+1);for(let i=a.n-1;i>0;i--){let j=grnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}let F=a.F.map(c=>c.map(l=>Math.sign(l)*perm[Math.abs(l)-1]));let q=S.originalWitness(a.n,F,8e7,L,{rootAfter:1,rootExchange:{cap:200000,length:4},maxRows:0,period:1,probes:1,retain:0});if(q.status!=="WITNESS"||q.nodes!==1||!F.every(c=>c.some(l=>q.witness[Math.abs(l)-1]===Number(l>0))))throw Error("relabelled original replay");row.gauges.push({work:q.work,nodes:q.nodes,exchange:q.exchangeWitness})}dense.push(row);
 }
 if(!adverse)throw Error("missing adverse");
 return {stats,adverse,dense}
}
module.exports={exchangeCampaign};
if(require.main===module)console.log(JSON.stringify(exchangeCampaign(require('./check_pnp_joint_matching_dual_20261212.js'),require('./check_pnp_owner_partition_repair_20261210.js'),require('./check_pnp_ndim_boundary_fabric_20261210.js')),null,2));
