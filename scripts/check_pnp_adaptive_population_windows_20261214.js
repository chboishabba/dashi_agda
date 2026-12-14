'use strict';
// Johl Brown / DASHI. Forward exact inhabited carrier demand and backward original-row expansion.
const {jointBoundary:joint}=require('./check_pnp_joint_boundary_population_20261214.js');const {forwardDemand:demand}=require('./check_pnp_forward_population_demand_20261214.js');const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');const retained=require('./receipts/pnp_defect_carrier_portfolio_20261214.json').results;const base=require('./receipts/pnp_joint_boundary_windows_20261214.json').results;
function adaptive(n,C,pools,old,cap=25000000,mode='separate'){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},T={windows:0,completed:0,unknown:0,forwardCalls:0,forwardLive:0,coreSteps:0,consumerSteps:0,jointCalls:0,jointWork:0,jointLive:0,refused:0,peak:0,maxBoundary:0,maxExterior:0},records=[];
 let seed=369201,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 try{
 const pool=pools.flat(),post=Array.from({length:n},()=>[]);pay(n+C.length);for(let j=0;j<C.length;j++)for(let r of C[j]){pay();post[r].push(j)}
 for(const w of old){
  if(cap-work<10000)break;
  const U=[...new Set(pool[w.i].concat(pool[w.j]))],us=new Set(U),B=new Set(w.B);pay(U.length+B.size);T.windows++;
  let steps=0,live=false,last=null,history=[];
  function pick(R,donor,limit){
   let candidates=new Set();for(let r of R)for(let j of post[r]){pay();if(!us.has(j))candidates.add(j)}
   let best=-Infinity,id=-1,ties=0,rs=new Set(R);for(let j of candidates){pay();let a=C[j],add=a.filter(r=>!B.has(r)).length;if(!add||B.size+add>limit)continue;let score=5*a.filter(r=>rs.has(r)).length-2*add+Number(donor.has(j))*2;if(score>best){best=score;id=j;ties=1}else if(score===best&&rnd(++ties)===0)id=j}
   return id
  }
  let donor=new Set(pool[rnd(pool.length)]),limit=Math.min(64,B.size+24);
  for(let k=0;k<14;k++){
   if(cap-work<10000)throw stop;
   let a=demand(n,C,U,[...B],Math.min(100000,cap-work));pay(a.work);T.forwardCalls++;
   if(a.status==="UNKNOWN"){last="UNKNOWN";break}
   if(a.status==="REFUSED"){
     let j=pick(a.core,donor,limit);if(j<0){last="NO_EXPANSION";break}for(let r of C[j]){pay();B.add(r)}T.coreSteps++;steps++;history.push({type:"core",core:a.core,added:j});continue
   }
   if(!live){live=true;T.forwardLive++}
   let V=[];for(let j=0;j<C.length;j++){pay();if(!us.has(j)&&C[j].every(r=>B.has(r)))V.push(j)}
   let z=joint(n,C,U,V,[...B],Math.min(350000,cap-work),mode);pay(z.work);T.jointCalls++;T.jointWork+=z.work;T.peak=Math.max(T.peak,z.peak);T.maxBoundary=Math.max(T.maxBoundary,B.size);T.maxExterior=Math.max(T.maxExterior,V.length);
   if(z.status==="UNKNOWN"){last="UNKNOWN";break}
   T.jointLive+=Number(mode==='fused'||z.forwardProfiles>0);
   if(z.status==="WITNESS"){records.push({i:w.i,j:w.j,B:[...B],V,steps,history,result:z});return {work,metrics:T,records,chosen:z.chosen,U,V,B:[...B]}}
   T.refused++;
   // One actual forward predecessor supplies a concrete backward missing-row demand.
   // Prefer a missing row not supported by any currently admitted exterior column.
   let covered=new Set(V.flatMap(j=>C[j])),R=a.missing.filter(r=>!covered.has(r));pay(V.length*3+a.missing.length);if(!R.length)R=a.missing;
   if(!R.length){throw Error("forward full cover must join")}
   let j=pick(R,donor,limit);if(j<0){last="NO_EXPANSION";break}for(let r of C[j]){pay();B.add(r)}steps++;T.consumerSteps++;history.push({type:"missing",added:j,missing:R});last="REFUSED";
  }
  T.completed+=Number(last!=="UNKNOWN");T.unknown+=Number(last==="UNKNOWN");
  records.push({i:w.i,j:w.j,initial:w.B.length,boundary:B.size,live,steps,last,history})
 }
 return {work,metrics:T,records,chosen:null}
 }catch(e){if(e===stop)return {work,metrics:T,records,chosen:null,stopped:true};throw e}
}
function actual(){const results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let a=retained.find(x=>x.seed===o.seed),b=base.find(x=>x.seed===o.seed);results.push({seed:o.seed,...adaptive(n,C,a.pools,b.records)})}return {}});return results}
module.exports={adaptive,actual};if(require.main===module)console.log(JSON.stringify(actual()));
