'use strict';
// Johl Brown / DASHI. Original row-labelled demand windows, no planted labels.
const {jointBoundary:joint}=require('./check_pnp_joint_boundary_population_20261214.js');const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results;
function windows(n,C,pools,cap=25000000){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},metrics={pairs:0,windows:0,refused:0,unknown:0,positive:0,coreSteps:0,setup:0,joinWork:0,peak:0,maxBoundary:0,maxExterior:0,nonemptyForward:0,nonemptyBoth:0},records=[];
 let seed=36907,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 try{
 const pool=pools.flatMap((p,E)=>p.map(Z=>({Z,E}))),pairs=[];
 for(let i=0;i<pool.length;i++){let a=new Set(pool[i].Z);pay(a.size);for(let j=i+1;j<pool.length;j++){let dist=0;for(let id of pool[j].Z){pay();dist+=Number(!a.has(id))}pairs.push({i,j,dist,E:pool[i].E+pool[j].E});pay()}}
 pairs.sort((a,b)=>b.dist-a.dist||a.E-b.E||a.i-b.i||a.j-b.j);
 const post=Array.from({length:n},()=>[]);pay(n+C.length);for(let j=0;j<C.length;j++)for(let r of C[j]){pay();post[r].push(j)}
 function prepare(U){
  let idx=new Map(U.map((j,i)=>[j,i])),m=U.length,adj=Array.from({length:m+1},()=>[]),initial=new Set();pay(m+n);
  for(let r=0;r<n;r++){let a=[];for(let j of post[r]){pay();if(idx.has(j))a.push(idx.get(j))}if(a.length===0||a.length>2)initial.add(r);else {let [x,y=m]=a;adj[x].push([y,r]);adj[y].push([x,r]);pay(2)}}
  return {adj,initial,m}
 }
 function core(P,B){
  let {adj,m}=P,val=new Int8Array(m+1).fill(-1),par=new Int32Array(m+1).fill(-1),edge=new Int32Array(m+1).fill(-1);pay(3*(m+1));
  for(let i=0;i<=m;i++){pay();if(val[i]>=0)continue;val[i]=0;let Q=[i];for(let k=0;k<Q.length;k++){let x=Q[k];pay();for(let [y,r] of adj[x]){pay();if(B.has(r))continue;if(val[y]<0){val[y]=val[x]^1;par[y]=x;edge[y]=r;Q.push(y)}else if(val[y]===val[x]){let R=new Set([r]);for(let z of [x,y])while(par[z]>=0){pay();R.add(edge[z]);z=par[z]}return [...R]}}}}
  return null
 }
 // Source-only row demand: extend boundary by entire actual columns, then join all columns contained in it.
 for(let pair of pairs.slice(0,100)){
  let U=[...new Set(pool[pair.i].Z.concat(pool[pair.j].Z))],us=new Set(U),P=prepare(U);metrics.pairs++;
  for(let trial=0;trial<5;trial++){
   let B=new Set(P.initial),used=new Set(),maxB=24+4*trial;
   let donor=pool[rnd(pool.length)].Z,ds=new Set(donor),steps=0;
   while(B.size<=maxB){
    let R=core(P,B);if(!R)break;
    let cand=new Set();for(let r of R)for(let j of post[r]){pay();if(!us.has(j))cand.add(j)}
    let best=-Infinity,pick=-1,ties=0;
    for(let j of cand){pay();let a=C[j],add=a.filter(r=>!B.has(r)).length;if(B.size+add>maxB||used.has(j))continue;
     let score=5*a.filter(r=>R.includes(r)).length-2*add+Number(ds.has(j))*2;
     if(score>best){best=score;pick=j;ties=1}else if(score===best&&rnd(++ties)===0)pick=j
    }
    if(pick<0)break;for(let r of C[pick]){pay();B.add(r)}used.add(pick);metrics.coreSteps++;steps++;
   }
   if(core(P,B))continue;
   // Expand the same source boundary with additional donor columns whose rows overlap.
   while(B.size+3<=maxB){
    let best=-Infinity,pick=-1,ties=0;
    for(let j of donor){pay();if(us.has(j)||used.has(j))continue;let add=C[j].filter(r=>!B.has(r)).length;if(add===0||B.size+add>maxB)continue;let score=3-add;if(score>best){best=score;pick=j;ties=1}else if(score===best&&rnd(++ties)===0)pick=j}
    if(pick<0)break;for(let r of C[pick]){pay();B.add(r)}used.add(pick)
   }
   let V=[];for(let j=0;j<C.length;j++){pay();if(!us.has(j)&&C[j].every(r=>B.has(r)))V.push(j)}
   if(!V.length)continue;
   let allowance=Math.min(350000,cap-work);if(allowance<n+U.length+V.length+B.size)throw stop;
   let z=joint(n,C,U,V,[...B],allowance);pay(z.work);metrics.joinWork+=z.work;metrics.windows++;metrics.peak=Math.max(metrics.peak,z.peak);metrics.maxBoundary=Math.max(metrics.maxBoundary,B.size);metrics.maxExterior=Math.max(metrics.maxExterior,V.length);metrics.nonemptyForward+=Number(z.forwardProfiles>0);metrics.nonemptyBoth+=Number(z.forwardProfiles>0&&z.backwardProfiles>0);metrics.positive+=Number(z.status==="WITNESS");metrics.refused+=Number(z.status==="REFUSED");metrics.unknown+=Number(z.status==="UNKNOWN");
   records.push({i:pair.i,j:pair.j,trial,dist:pair.dist,defect:pair.E,coreSteps:steps,B:[...B],V,...z});
   if(z.status==="WITNESS")return {work,metrics,records,chosen:z.chosen,U,V,B:[...B]}
  }
 }
 return {work,metrics,records,chosen:null};
 }catch(e){if(e===stop)return {work,metrics,records,chosen:null,stopped:true};throw e}
}
function actual(){const results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let p=retained.find(x=>x.seed===o.seed);results.push({seed:o.seed,...windows(n,C,p.pools)})}return {}});return results}
module.exports={windows,actual};if(require.main===module)console.log(JSON.stringify(actual()));
