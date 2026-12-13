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

function defectCampaign(D,S,L){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const stats={sources:0,pair:0,oldWins:0,newWins:0,combinedWins:0,newStalls:0,oldWork:0,newWork:0,combinedWork:0,capChecks:0,fixedPairChecks:0,fixedPairWins:0,barrierChecks:0};
 for(let t=0;t<1000;t++){
  let k=t<256?2:3+rnd(2),T=[];for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(4)===0)T.push([a,b,c]);
  const A=T.map((_,i)=>i);let sat=false;
  function rec(a,B,C){if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);
  stats.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;
   let wo=0,wn=0,u=D.exchange(k,T,A,p,q,z.chosen,(n=1)=>wo+=n,4,64),v=D.defectExchange(k,T,A,p,q,z.chosen,(n=1)=>wn+=n);
   const replay=w=>{if(w.debt>w.initialDebt||w.moves>w.initialDebt)throw Error("debt");if(!w.debt){const c=Array.from({length:3},()=>Array(k).fill(0));for(let j of w.chosen)for(let a=0;a<3;a++)c[a][T[j][a]]++;if(!sat||c.some(a=>a.some(x=>x!==1)))throw Error("original source witness")}};
   replay(u);replay(v);stats.pair++;stats.oldWins+=!u.debt;stats.newWins+=!v.debt;stats.combinedWins+=!u.debt||!v.debt;stats.newStalls+=!!v.debt&&sat;stats.oldWork+=wo;stats.newWork+=wn;stats.combinedWork+=wn+(v.debt?wo:0);
   const stop=Symbol();let used=0,refused=false;try{D.defectExchange(k,T,A,p,q,z.chosen,(n=1)=>{if(used+n>wn-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}
   if(!refused||used>wn-1)throw Error("defect cap");stats.capChecks++;
   // Independently restrict every left slot to its CURRENT paired right
   // owner, then compare the complete recolouring consumer to enumeration.
   let pair=new Map(z.chosen.map(j=>[T[j][p],T[j][q]])),r=3-p-q,
       B=A.filter(j=>T[j][q]===pair.get(T[j][p])),possible=false;
   function fixed(a,mask){if(a===k){possible=true;return}for(let j of B)if(T[j][p]===a&&!(mask>>T[j][r]&1))fixed(a+1,mask|1<<T[j][r])}fixed(0,0);
   let v0=D.defectExchange(k,T,B,p,q,z.chosen,()=>{});
   if((v0.debt===0)!==possible)throw Error("fixed-pair completeness");stats.fixedPairChecks++;stats.fixedPairWins+=possible;
   if(!possible){
    const h=v0.fixedPairBarrier;if(!h||h.slots.length<=h.colours.length||new Set(h.slots).size!==h.slots.length||new Set(h.colours).size!==h.colours.length)throw Error("Hall cardinality");
    for(const [a,b] of h.pairs){if(pair.get(a)!==b||B.some(j=>T[j][p]===a&&!h.colours.includes(T[j][r])))throw Error("independent Hall replay")}
    stats.barrierChecks++;
   }
  }
 }
 let rings=[],chains=[];
 for(const k of [8,16,32,64,128]){
  for(const mode of ["ring","chain"]){
   let T=[],initial=[];for(let a=0;a<k;a++){initial.push(T.length);
    if(mode==="ring"){T.push([a,a,a===k-1?0:a]);T.push([a,(a+1)%k,a])}
    else{T.push([a,a,Math.max(0,a-1)]);if(a>0)T.push([a,a,a])}
   }
   const A=T.map((_,i)=>i);let wo=0,wn=0,u=D.exchange(k,T,A,0,1,initial,(n=1)=>wo+=n,4,64),v=D.defectExchange(k,T,A,0,1,initial,(n=1)=>wn+=n);
   if(u.debt!==1||v.debt!==0||v.maxLength!==(mode==="ring"?k:k-1)||v.moves!==1)throw Error("growing defect family");
   (mode==="ring"?rings:chains).push({k,old:u.debt,defect:v.debt,oldWork:wo,newWork:wn,length:v.maxLength,recolour:v.recolourMoves});
  }
 }
 const dense=[];
 for(const a of S.fixtureSources()){
  let digest=2166136261;for(const c of a.F)for(const l of [...c,0])digest=Math.imul(digest^l,16777619)>>>0;
  const row={k:a.k,t:a.t,digest};for(const [name,defect] of [["baseline",false],["defect",true]]){
   let z=S.originalWitness(a.n,a.F,80000000,L,{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64,defect},maxRows:0,period:1,probes:1,retain:0});
   if(z.status!=="WITNESS"||z.nodes!==1||!a.F.every(c=>c.some(l=>z.witness[Math.abs(l)-1]===Number(l>0))))throw Error("original dense replay");
   row[name]={work:z.work,exchangeWork:z.exchangeWork,defectWork:z.defectWork,defectMoves:z.defectMoves,maxLength:z.defectMaxLength};
  }dense.push(row);
 }
 return {stats,rings,chains,dense}
}

function hallCampaign(D,S,L){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const stats={sources:0,stalls:0,inhabitedStalls:0,recovered:0,remaining:0,barriers:0,dualChecks:0,capChecks:0,crossings:0,work:0},fresh={sources:0,stalls:0,inhabitedStalls:0,recovered:0,remaining:0,barriers:0,dualChecks:0,capChecks:0,crossings:0,work:0};
 let adverse=null;
 for(let t=0;t<1300;t++){
  const k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[],m=t<1000?4:5;
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(m)===0)T.push([a,b,c]);
  const st=t<1000?stats:fresh,A=T.map((_,i)=>i);let sat=false;
  function rec(a,B,C){if(sat)return;if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);st.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   const z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;
   const base=D.defectExchange(k,T,A,p,q,z.chosen,()=>{});if(!base.debt)continue;
   let w=0,v=D.hallCrossingExchange(k,T,A,p,q,z.chosen,(n=1)=>w+=n);st.stalls++;st.inhabitedStalls+=sat;st.work+=w;st.crossings+=v.crossingProbes;
   if(!v.debt){
    let count=Array.from({length:3},()=>Array(k).fill(0));for(const j of v.chosen)for(let a=0;a<3;a++)count[a][T[j][a]]++;
    if(!sat||count.some(a=>a.some(x=>x!==1)))throw Error("original Hall witness");st.recovered++;
   }else if(sat){st.remaining++;if(!adverse)adverse={k,T,p,q,initial:z.chosen}}
   if(v.cutStatus==="BARRIER"){
    if(sat)throw Error("false Hall barrier");st.barriers++;
    const h=v.cutCertificate,r=3-p-q;
    const target=h.cuts.reduce((s,c)=>s+c.Y.length,0),value=h.u.reduce((s,c)=>s+c,0)+h.v.reduce((s,c)=>s+c,0);
    if(target!==h.target||value!==h.value||value<=target)throw Error("Hall dual total");
    for(const c of h.cuts)if(new Set(c.X).size!==c.X.length||new Set(c.Y).size!==c.Y.length||c.X.length<=c.Y.length)throw Error("cut shape");
    for(const j of A){let a=T[j],cost=h.cuts.filter(c=>c.X.includes(a[p])&&c.Y.includes(a[r])).length;if(cost<h.u[a[p]]+h.v[a[q]])throw Error("Hall dual source");st.dualChecks++}
   }
   const cut=Symbol();let used=0,refused=false;try{D.hallCrossingExchange(k,T,A,p,q,z.chosen,(n=1)=>{if(used+n>w-1)throw cut;used+=n})}catch(e){if(e!==cut)throw e;refused=true}
   if(!refused||used>w-1)throw Error("Hall cap");st.capChecks++;
  }
 }
 const dense=[];for(const a of S.fixtureSources()){
  const row={k:a.k,t:a.t};for(const [name,hall] of [["defect",false],["hall",true]]){
   const z=S.originalWitness(a.n,a.F,8e7,L,{rootAfter:1,maxRows:0,period:1,probes:1,retain:0,rootExchange:{cap:200000,length:4,plateau:64,defect:true,hall}});
   if(z.status!=="WITNESS"||z.nodes!==1||!a.F.every(c=>c.some(l=>z.witness[Math.abs(l)-1]===Number(l>0))))throw Error("original dense");
   row[name]={work:z.work,nodes:z.nodes,cuts:z.hallCuts,crossings:z.hallCrossings};
  }dense.push(row);
 }
 return {stats,fresh,adverse,dense};
}
function sparseHallCampaign(D){
 let seed=3692027,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let stats={sources:0,probes:0,stalls:0,recovered:0,remaining:0,capRefusals:0,maxWork:0},adverse=null;
 for(let t=0;t<120;t++){
  let k=[8,12,16,24][t%4],T=[],seen=new Set(),add=x=>{let s=x.join();if(!seen.has(s)){seen.add(s);T.push(x)}};
  let P=[0,1,2].map(()=>Array.from({length:k},(_,i)=>i));for(let a of P)for(let i=k-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}
  for(let i=0;i<k;i++)add(P.map(a=>a[i]));while(T.length<3*k)add([rnd(k),rnd(k),rnd(k)]);
  for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
  const A=T.map((_,i)=>i);stats.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)throw Error("constructed source is inhabited");
   stats.probes++;let base=D.defectExchange(k,T,A,p,q,z.chosen,()=>{});if(!base.debt)continue;stats.stalls++;
   let work=0,stop=Symbol();try{
    let v=D.hallCrossingExchange(k,T,A,p,q,z.chosen,(n=1)=>{if(work+n>500000)throw stop;work+=n});
    if(v.cutStatus==="BARRIER")throw Error("false dual");
    if(!v.debt){let c=Array.from({length:3},()=>Array(k).fill(0));for(const j of v.chosen)for(let a=0;a<3;a++)c[a][T[j][a]]++;if(c.some(a=>a.some(x=>x!==1)))throw Error("bad cover");stats.recovered++}
    else{stats.remaining++;if(!adverse)adverse={k,T,p,q,initial:z.chosen,reason:v.cutStatus}}
   }catch(e){if(e!==stop)throw e;stats.capRefusals++;if(!adverse)adverse={k,T,p,q,initial:z.chosen,reason:"cap"}}
   stats.maxWork=Math.max(stats.maxWork,work);
  }
 }
 return {stats,adverse}
}
function pairHallCampaign(D){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},stats={sources:0,projections:0,allCutChecks:0,fixedPairAgreements:0,fallbacks:0,barriers:0,unknown:0,witnesses:0,work:0,tamper:0,capChecks:0};
 for(let t=0;t<1300;t++){
  let k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[];
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(t<1000?4:5)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),sat=false;
  function rec(a,B,C){if(sat)return;if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);stats.sources++;
  for(let [p,q] of [[0,1],[0,2],[1,2]]){
   let w=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!w)continue;stats.projections++;
   let r=3-p-q,slots=Array(k).fill(0),pairs=new Map(w.chosen.map(j=>[T[j][p],T[j][q]]));
   for(const a of T)if(pairs.get(a[p])===a[q])slots[a[p]]|=1<<a[r];
   let possible=false;function choose(i,mask){if(i===k){possible=true;return}for(let c=0;c<k;c++)if((slots[i]>>c&1)&&!(mask>>c&1))choose(i+1,mask|1<<c)}choose(0,0);
   let holds=true;for(let Y=0;Y<1<<k;Y++){let size=0;for(let c=0;c<k;c++)size+=Y>>c&1;let n=slots.filter(s=>(s&Y)===s).length;if(n>size)holds=false;stats.allCutChecks++}
   if(holds!==possible)throw Error("whole support cut completeness");stats.fixedPairAgreements++;
   let old=D.hallCrossingExchange(k,T,A,p,q,w.chosen,()=>{});if(!old.debt||old.cutStatus==="BARRIER")continue;
   let work=0,z=D.pairHallExchange(k,T,A,p,q,old.chosen,(n=1)=>work+=n);stats.fallbacks++;stats.work+=work;
   if(z.cutStatus==="BARRIER"){
    if(sat||!D.replayPairHall(k,T,A,z.pairCertificate))throw Error("pair certificate");
    if(D.replayPairHall(k,T,A,{...z.pairCertificate,target:z.pairCertificate.target+1}))throw Error("tamper");
    stats.tamper++;stats.barriers++
   }else if(!z.debt){if(!sat)throw Error("false witness");stats.witnesses++}else stats.unknown++;
   let cap=Symbol(),spent=0,refused=false;try{D.pairHallExchange(k,T,A,p,q,old.chosen,(n=1)=>{if(spent+n>work-1)throw cap;spent+=n})}catch(e){if(e!==cap)throw e;refused=true}
   if(!refused||spent>work-1)throw Error("cap");stats.capChecks++;
  }
 }
 // Fractional convex mixture of two perfect pair matchings: no integral
 // full cover. Every cut has average inside count at most its capacity.
 let T=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]],A=[0,1,2,3],parity=[];
 // Exact modular incidence receipt: add the owner-1 equation of
 // each original partition. All column coefficients are even, RHS 3.
 const covector=[0,1,0,1,0,1],columnSums=T.map(t=>t.reduce((a,b)=>a+b,0)),target=covector.reduce((a,b)=>a+b,0);
 if(columnSums.some(x=>x%2)||target%2!==1)throw Error('original modular contradiction');
 for(let p=0;p<3;p++)for(let c=0;c<2;c++)if(T.filter(t=>t[p]===c).length!==2)throw Error('fractional half cover');
 for(const [p,q] of [[0,1],[0,2],[1,2]]){
  const r=3-p-q,M=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(T[i][p]!==T[j][p]&&T[i][q]!==T[j][q])M.push([i,j]);
  if(M.length!==2||M.some(m=>T[m[0]][r]!==T[m[1]][r]))throw Error("parity integral");
  for(let Y=0;Y<4;Y++){
   let count=M.map(m=>m.filter(j=>Y>>T[j][r]&1).length),size=(Y&1)+(Y>>1&1);
   if(count[0]+count[1]>2*size)throw Error("fractional cut");
  }
  const w=D.weighted(2,T,A,p,q,[0,0],()=>{}),z=D.pairHallExchange(2,T,A,p,q,w.chosen,()=>{});
  if(z.cutStatus==="BARRIER"||!z.debt)throw Error("fractional obstruction");
  parity.push({p,q,matchingCount:M.length,status:z.cutStatus,cuts:z.cutCount})
 }
 return {stats,parity,modularReceipt:{covector,columnSums,target}}
}
module.exports={exchangeCampaign,defectCampaign,hallCampaign,sparseHallCampaign,pairHallCampaign};
if(require.main===module)console.log(JSON.stringify((process.argv.includes('--pair-hall')?pairHallCampaign:process.argv.includes('--hall')?hallCampaign:process.argv.includes('--defect')?defectCampaign:exchangeCampaign)(require('./check_pnp_joint_matching_dual_20261212.js'),require('./check_pnp_owner_partition_repair_20261210.js'),require('./check_pnp_ndim_boundary_fabric_20261210.js')),null,2));
