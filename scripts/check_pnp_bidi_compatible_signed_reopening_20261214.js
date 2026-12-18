'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Reuse source-global signed original cores and original collective demand closure. Exact disjoint signed-requirement transversal (monotone activation), lexicographic exterior admission objective, original mixedSession receiver. Classical branching/set cover ideas; no uniform C1 or machine clock claim.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js'),D=require('./check_pnp_bidi_collective_demand_closure_20261214.js');
function requirements(src){
 let {m,W,all,conflict}=src,cores=[],seen=new Set(),hit=Array(m).fill(0n),bit=j=>1n<<BigInt(j);
 function add(z,pay=()=>{}){
  let p=0n,q=0n;for(let j of z.plus){pay(W);if(!Number.isInteger(j)||j<0||j>=m)throw Error("positive");p|=bit(j)}for(let j of z.minus){pay(W);if(!Number.isInteger(j)||j<0||j>=m)throw Error("negative");q|=bit(j)}
  if(p&q)throw Error("tautology");let key=p+":"+q;pay(W);if(seen.has(key))return false;let i=cores.length,h=bit(i);pay(z.minus.length*(1+Math.ceil((i+1)/32)));seen.add(key);cores.push({p,q,i});for(let j of z.minus)hit[j]|=h;return true;
 }
 return {src,cores,hit,add};
}

function plan(R,pins,base,allowed,cap=50000,options={}){
 let {src,cores}=R,{m,W,all,conflict}=src,work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),idx=a=>a.toString(2).length-1,best=null,rootLower=0,nodes=0,branches=0,pruned=0,backjumps=0,memoHits=0,rootActive=0;
 let P=0n,B=0n,A=0n;
 function mask(a){let x=0n;for(let j of a){pay(W);ck(Number.isInteger(j)&&j>=0&&j<m&&!(x&bit(j)),"original IDs");x|=bit(j)}return x}
 function ids(a){let z=[];for(;a;a&=a-1n){pay(W);z.push(idx(a&-a))}return z}
 function pop(a){if(!options.indexed){let n=0;for(;a;a&=a-1n){pay(W);n++}return n}return fastPop(a,W)}
 function fastPop(a,width){pay(width);let n=0;while(a){let t=Number(a&0xffffffffn)>>>0;t-=(t>>>1)&0x55555555;t=(t&0x33333333)+((t>>>2)&0x33333333);n+=Math.imul((t+(t>>>4))&0x0f0f0f0f,0x01010101)>>>24;a>>=32n}return n}
 function out(status,e={}){return {status,work,nodes,branches,pruned,backjumps,memoHits,rootActive,rootLower,...e}}
 function lost(d,X,L){
  let p=d.p,q=0n;for(let a=d.q&~(L|X);a;a&=a-1n){pay(W);let j=idx(a&-a),h=conflict[j]&X;if(h)p|=h&-h;else{ck(!(A&bit(j)),"loss origin");q|=bit(j)}}
  return {p,q};
 }
 let memo=new Map();
 try{
  P=mask(pins);B=mask(base);A=mask(allowed);ck(!(P&~B)&&!(B&~A),"bank inclusion");let L=A&~P;
  for(let j of pins){pay(W);ck(!(P&conflict[j]),"disjoint pins");L&=~conflict[j]}
  function go(X,L,count,ext){
   pay(W);nodes++;
   if(best&&(ext>best.exterior||ext===best.exterior&&count>=best.count)){pruned++;return null}
   if(memo.has(X)){memoHits++;return memo.get(X)}
   let active=[],empty=null,activeMask=0n,triggers=new Map();
   for(let d of cores){pay(W);if(d.q&X)continue;let missing=d.p&~X;if(missing){if(options.indexed&&!(missing&(missing-1n))){let j=idx(missing);triggers.set(j,(triggers.get(j)??0)+1)}continue}let live=d.q&L;if(!live){empty=lost(d,X,L);break}active.push({d,live,size:pop(live)});if(options.indexed)activeMask|=bit(d.i)}
   if(empty){memo.set(X,empty);return empty}
   if(!count)rootActive=active.length;
   if(!active.length){let selection=ids(X&~P),exterior=selection.filter(j=>!(B&bit(j)));pay(selection.length);best={selection,admissions:exterior,exterior:ext,count};ck(exterior.length===ext&&selection.length===count,"objective");if(options.first)throw "FIRST";return null}
   // Pairwise disjoint outstanding domains require distinct selections.
   // Exterior-only domains separately lower-bound new bank admissions.
   active.sort((a,b)=>{pay();return a.size-b.size});let used=0n,ue=0n,lb=0,le=0;
   for(let a of active){pay(W);if(!(used&a.live)){used|=a.live;lb++}if(!(a.live&B)&&!(ue&a.live)){ue|=a.live;le++}}
   if(!count)rootLower=le;
   if(best&&(ext+le>best.exterior||ext+le===best.exterior&&count+lb>=best.count)){pruned++;return null}
   let a=active[0],r=lost(a.d,X,L),complete=true,choices=[];
   for(let v=a.live;v;v&=v-1n){pay(W);let j=idx(v&-v),hits=0,activations=0;if(options.indexed){hits=fastPop(R.hit[j]&activeMask,1+Math.ceil(cores.length/32));activations=triggers.get(j)??0}else{for(let h of active){pay(W);hits+=Number(Boolean(h.live&bit(j)))}for(let d of cores){pay(W);if((d.p&~X)===bit(j)&&!(d.q&(X|bit(j))))activations++}}choices.push({j,cost:Number(!(B&bit(j))),hits,activations})}
   choices.sort((a,b)=>{pay();return a.cost-b.cost||b.hits-a.hits||a.activations-b.activations||a.j-b.j});
   for(let {j,cost} of choices){pay(W);branches++;let b=bit(j),z=go(X|b,L&~(b|conflict[j]),count+1,ext+cost);
    if(!z){complete=false;continue}if(!(z.p&b)){backjumps++;if(!best)memo.set(X,z);return z}r.p|=z.p&~b;r.q|=z.q;
   }
   if(complete){ck(!(r.p&~X)&&!(r.q&A),"proof scope");memo.set(X,r);return r}
   return null;
  }
  let z=go(P,L,0,0);
  if(best)return out("PLAN",{...best,optimal:true});
  ck(z&&!(z.p&~P)&&!(z.q&A),"root core");return out("CORE",{plus:ids(z.p),minus:ids(z.q)});
 }catch(e){if(e===stop||e==="FIRST")return best?out("PLAN",{...best,optimal:false,cutoff:e===stop}):out("UNKNOWN");throw e}
}

function verifyPlan(n,C,cores,pins,base,allowed,z){
 if(z.status!=="PLAN")return z.status==="UNKNOWN"||z.status==="CORE";
 let X=new Set(pins.concat(z.selection)),B=new Set(base),A=new Set(allowed),count=Array(n).fill(0);
 if(X.size!==pins.length+z.selection.length||[...X].some(j=>!A.has(j)))return false;
 for(let j of X)for(let r of C[j])count[r]++;
 return count.every(v=>v<=1)&&cores.every(c=>!c.plus.every(j=>X.has(j))||c.minus.some(j=>X.has(j)))&&z.exterior===z.selection.filter(j=>!B.has(j)).length&&z.count===z.selection.length&&z.admissions.length===z.exterior&&z.admissions.every(j=>z.selection.includes(j)&&!B.has(j));
}

function acquire(R,solver,pins,base,allowed,limit=500000,options={}){
 let start=solver.work,cap=Math.min(limit,solver.left),trail=[],learned=0,plans=0,plannerWork=0,receiverWork=0,unknown=0,bestExterior=null,distinctBank=new Set(),source=R.src,current=base.slice(),mustGrow=false,admitted=0,stages=0,baseSet=new Set(base),allowedSet=new Set(allowed);
 const out=(status,e={})=>({status,work:solver.work-start,plans,learned,plannerWork,receiverWork,unknown,bestExterior,distinctBanks:distinctBank.size,admitted,stages,finalBank:current.length,trail,...e});
 // All current signed clauses are source-global. The actual pins and
 // allowed bank remain fixed; the smaller base can be reopened by the
 // jointly selected original postings, not arbitrary additions.
 while(cap-(solver.work-start)>1000){
  let room=cap-(solver.work-start),p=plan(R,pins,options.monotone?current:base,allowed,Math.min(options.planCap??30000,Math.floor(room/3)),{first:options.first??false,indexed:options.indexed??false});solver.pay(p.work);plannerWork+=p.work;
  if(p.status==="CORE")return out("CORE",{plus:p.plus,minus:p.minus,plannerCore:true});
  if(p.status!=="PLAN"){unknown++;break}
  plans++;bestExterior=bestExterior===null?p.exterior:Math.min(bestExterior,p.exterior);let P=options.monotone?pins:pins.concat(p.selection),B=[...new Set((options.monotone?current:base).concat(p.admissions))].sort((a,b)=>a-b);
  if(options.monotone){if(mustGrow&&!p.admissions.length)throw Error('monotone bank must grow');if(B.length!==current.length+p.admissions.length)throw Error('admission identity');current=B;admitted=B.length-base.length;stages++;if(stages>allowed.length-base.length+1)throw Error('monotone stage bound')}
  let key=B.join(",");distinctBank.add(key);let rem=cap-(solver.work-start);if(rem<1000)break;
  let reserve=(source.W+1+Math.ceil((R.cores.length+1)/32))*(source.m+1);if(rem<=reserve+1000)break;let z=solver.solve(P,B,Math.min(rem-reserve,options.receiverCap??40000));receiverWork+=z.work;trail.push({p,...z,selected:P.length,bank:B.length});
  if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen});
  if(z.status!=="CORE"){unknown++;break}
  if(!R.add(z,solver.pay))throw Error("planner violated an existing source requirement");learned++;
  if(options.monotone){if(z.minus.every(j=>!allowedSet.has(j)))return out('CORE',{plus:z.plus,minus:z.minus,bankCore:true});mustGrow=true}
 }
 let rest=cap-(solver.work-start);if(rest>1000&&options.fallback!==false){let z=solver.solve(pins,allowed,rest);receiverWork+=z.work;if(z.status==="CORE"){return out("CORE",{plus:z.plus,minus:z.minus,fallback:true})}if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen,fallback:true})}
 return out("UNKNOWN");
}

function campaign(K){
 let seed=369633,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,seedCores:0,plans:0,cores:0,unknown:0,positiveCost:0,globalChecks:0,capChecks:0,acquisitionQueries:0,acquisitionWitness:0,acquisitionCore:0,acquisitionLearned:0,monotoneQueries:0,monotoneWitness:0,monotoneCore:0,monotoneLearned:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[],pack=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v<=1))pack.push(y);if(a.every(v=>v===1))Y.push(y)}
  let cores=[];for(let j=0;j<4;j++){let B=C.map((_,j)=>j).filter(()=>rnd(3)!==0),z=S.mixedSession(n,C,1e6).solve([],B);if(z.status==="CORE"){cores.push(z);T.seedCores++}}
  let src=D.demandSource(n,C,[]),R=K.requirements(src);for(let z of cores)R.add(z);
  for(let i=0;i<3;i++){let A=C.map((_,j)=>j).filter(()=>rnd(5)!==0),B=A.filter(()=>rnd(3)!==0),P=pack[rnd(pack.length)].filter(j=>B.includes(j)),ys=Y.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>A.includes(j)));let candidates=pack.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>A.includes(j))&&cores.every(c=>!c.plus.every(j=>y.includes(j))||c.minus.some(j=>y.includes(j)))),cost=candidates.map(y=>[y.filter(j=>!B.includes(j)).length,y.length-P.length]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])[0];
   let z=K.plan(R,P,B,A,1e6);T.queries++;ck(z.status!=="UNKNOWN"&&K.verifyPlan(n,C,cores,P,B,A,z),"plan");
   if(z.status==="PLAN"){T.plans++;T.positiveCost+=Number(z.exterior>0);ck(z.optimal&&cost&&cost[0]===z.exterior&&cost[1]===z.count,"exact joint minimum")}
   else {T.cores++;ck(!cost&&!ys.length&&z.plus.every(j=>P.includes(j))&&z.minus.every(j=>!A.includes(j)),"planner refusal");for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"source global")}}
   let f=K.plan(R,P,B,A,1e6,{indexed:true});ck(f.status===z.status&&K.verifyPlan(n,C,cores,P,B,A,f)&&(f.status!=="PLAN"||f.optimal&&f.exterior===z.exterior&&f.count===z.count),"indexed exact objective");
   let q=K.plan(R,P,B,A,z.work-1);ck(q.status==="UNKNOWN"||q.status==="PLAN"&&!q.optimal,"short cap");T.capChecks++;
   let r0=K.requirements(src);for(let z of cores)r0.add(z);let ses=S.mixedSession(n,C,1e7),r=K.acquire(r0,ses,P,B,A,1e6,{planCap:20000,receiverCap:30000});T.acquisitionQueries++;T.acquisitionLearned+=r.learned;ck(r.status!=="UNKNOWN"&&(r.status==="WITNESS")===!!ys.length,"acquisition oracle");
   if(r.status==="WITNESS"){T.acquisitionWitness++;ck(Y.some(y=>y.length===r.chosen.length&&y.every(j=>r.chosen.includes(j))),"original witness")}else{T.acquisitionCore++;for(let y of Y)ck(!r.plus.every(j=>y.includes(j))||r.minus.some(j=>y.includes(j)),"acquisition global core")}
   let rm=K.requirements(src);for(let z of cores)rm.add(z);let sm=S.mixedSession(n,C,1e7),rm0=K.acquire(rm,sm,P,B,A,1e6,{indexed:true,first:true,monotone:true,planCap:20000,receiverCap:30000});T.monotoneQueries++;T.monotoneLearned+=rm0.learned;ck(rm0.status!=='UNKNOWN'&&(rm0.status==='WITNESS')===!!ys.length,'monotone oracle');if(rm0.status==='WITNESS'){T.monotoneWitness++;ck(ys.some(y=>y.length===rm0.chosen.length&&y.every(j=>rm0.chosen.includes(j))),'monotone witness')}else{T.monotoneCore++;for(let y of Y)ck(!rm0.plus.every(j=>y.includes(j))||rm0.minus.some(j=>y.includes(j)),'monotone global core')}for(let i=1;i<rm0.trail.length;i++)ck(rm0.trail[i].bank>rm0.trail[i-1].bank,'strict bank growth');
  }T.sources++;
 }return T;
}
function actualReplay(sources,ret,prior,refresh,weld,K,limit=25000000,queryCap=500000,modes=["indexed_monotone_minimum","indexed_monotone_first"]){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)},same=(a,b)=>a.length===b.length&&a.every(x=>b.includes(x));
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"fingerprint");
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),p=prior.find(x=>x.seed===seed),initial=[...new Set(carriers.flat())],states=new Map(),index=0;
  for(let a of p.attempts){let pins=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.set(index,{pins:pins.slice(),bank:[...B],i:a.i,oldWork:h.work});for(let x of h.actions){if(x.kind==="release")pins=pins.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let points=new Map(),best=new Map();for(let schedule of refresh)for(let d of schedule.results.find(x=>x.seed===seed).details)if(d.lift?.point?.chosen){let Y=d.lift.point.chosen;points.set(schedule.opt.name+":"+d.index,Y);if(!best.has(d.index)||Y.length<best.get(d.index).length)best.set(d.index,Y)}
  let cores=[],seedWork=0,seen=new Set();for(let q of weld.find(x=>x.seed===seed).unionResults){let st=states.get(q.index),Y=points.get(q.schedule+":"+q.index),bank=[...new Set(carriers[st.i].concat(Y))].sort((a,b)=>a-b),ses=S.mixedSession(n,C,100000),z=ses.solve(st.pins,bank,ses.left);seedWork+=ses.work;ck(z.status==="CORE"&&same(z.plus,q.plus)&&same(z.minus,q.minus),"rederive seed");let key=z.plus.slice().sort((a,b)=>a-b).join(",")+"|"+z.minus.slice().sort((a,b)=>a-b).join(",");if(!seen.has(key)){seen.add(key);cores.push(z)}}
  let arms=[];
  for(let mode of modes){
   let ses=S.mixedSession(n,C,limit),src=D.demandSource(n,C,[],ses.pay),R=K.requirements(src);for(let z of cores)R.add(z,ses.pay);
   let T={mode,queries:0,core:0,witness:0,unknown:0,unrun:0,plans:0,optimalPlans:0,learned:0,plannerWork:0,receiverWork:0,plannerCore:0,fallbackCore:0,positiveAdmissions:0,maxAdmissions:0,maxSelected:0,distinctBanks:0,admitted:0,maxAdmitted:0,bankCore:0,stages:0,details:[]};
   for(let [i,st] of states){if(ses.left<10000){T.unrun++;continue}
    let base=[...new Set(carriers[st.i].concat(best.get(i)))].sort((a,b)=>a-b);ck(base.every(j=>st.bank.includes(j)),"root bank allowed");
    let z=K.acquire(R,ses,st.pins,base,st.bank,Math.min(queryCap,ses.left),{first:mode.endsWith("first"),indexed:mode.startsWith("indexed"),monotone:mode.includes("monotone"),planCap:30000,receiverCap:40000});
    T.queries++;T[z.status.toLowerCase()]++;T.plans+=z.plans;T.learned+=z.learned;T.plannerWork+=z.plannerWork;T.receiverWork+=z.receiverWork;T.plannerCore+=Number(!!z.plannerCore);T.fallbackCore+=Number(!!z.fallback&&z.status==="CORE");T.distinctBanks+=z.distinctBanks;T.admitted+=z.admitted;T.maxAdmitted=Math.max(T.maxAdmitted,z.admitted);T.bankCore+=Number(!!z.bankCore);T.stages+=z.stages;if(mode.includes('monotone'))for(let k=1;k<z.trail.length;k++)ck(z.trail[k].bank>z.trail[k-1].bank,'monotone actual bank');
    for(let q of z.trail){T.optimalPlans+=Number(q.p.optimal);T.positiveAdmissions+=Number(q.p.exterior>0);T.maxAdmissions=Math.max(T.maxAdmissions,q.p.exterior);T.maxSelected=Math.max(T.maxSelected,q.p.count)}
    if(z.status==="CORE")ck(z.plus.every(j=>st.pins.includes(j))&&z.minus.every(j=>!st.bank.includes(j)),"original core scope");
    if(z.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&st.pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>st.bank.includes(j)),"independent witness")}
    let {trail,...summary}=z;T.details.push({index:i,pins:st.pins.length,base:base.length,bank:st.bank.length,...summary,trail:trail.map(q=>({p:q.p,status:q.status,work:q.work,selected:q.selected,bank:q.bank,...(q.status==="CORE"?{plus:q.plus,minus:q.minus}:q.status==="WITNESS"?{chosen:q.chosen}:{})}))});
   }
   T.stats=ses.stats();T.finalRequirements=R.cores.length;arms.push(T);
  }results.push({seed,fingerprint:hash,seedWork,uniqueSeeds:cores.length,arms})
 }return results;
}
function actual(limit=25000000,queryCap=500000){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,refresh=require('./receipts/pnp_bidi_binary_parity_refresh_20261214.json').results,weld=require('./receipts/pnp_bidi_rooted_parity_packing_weld_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,refresh,weld,{requirements,plan,verifyPlan,acquire},limit,queryCap)}
module.exports={requirements,plan,verifyPlan,acquire,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({requirements,plan,verifyPlan,acquire})));
