'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Reuse source-global signed original cores and original collective demand closure. Exact disjoint signed-requirement transversal (monotone activation), lexicographic exterior admission objective, original mixedSession receiver. Classical branching/set cover ideas; no uniform C1 or machine clock claim.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js'),D=require('./check_pnp_bidi_collective_demand_closure_20261214.js');
function requirements(src){
 let {m,W,all,conflict}=src,cores=[],seen=new Set(),bit=j=>1n<<BigInt(j);
 function add(z,pay=()=>{}){
  let p=0n,q=0n;for(let j of z.plus){pay(W);if(!Number.isInteger(j)||j<0||j>=m)throw Error("positive");p|=bit(j)}for(let j of z.minus){pay(W);if(!Number.isInteger(j)||j<0||j>=m)throw Error("negative");q|=bit(j)}
  if(p&q)throw Error("tautology");let key=p+":"+q;pay(W);if(seen.has(key))return false;seen.add(key);cores.push({p,q});return true;
 }
 return {src,cores,add};
}

function plan(R,pins,base,allowed,cap=50000,options={}){
 let {src,cores}=R,{m,W,all,conflict}=src,work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),idx=a=>a.toString(2).length-1,best=null,rootLower=0,nodes=0,branches=0,pruned=0,backjumps=0,memoHits=0,rootActive=0;
 let P=0n,B=0n,A=0n;
 function mask(a){let x=0n;for(let j of a){pay(W);ck(Number.isInteger(j)&&j>=0&&j<m&&!(x&bit(j)),"original IDs");x|=bit(j)}return x}
 function ids(a){let z=[];for(;a;a&=a-1n){pay(W);z.push(idx(a&-a))}return z}
 function pop(a){let n=0;for(;a;a&=a-1n){pay(W);n++}return n}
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
   let active=[],empty=null;
   for(let d of cores){pay(W);if((d.p&X)!==d.p||d.q&X)continue;let live=d.q&L;if(!live){empty=lost(d,X,L);break}active.push({d,live,size:pop(live)})}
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
   for(let v=a.live;v;v&=v-1n){pay(W);let j=idx(v&-v),hits=0,activations=0;for(let h of active){pay(W);hits+=Number(Boolean(h.live&bit(j)))}for(let d of cores){pay(W);if((d.p&~X)===bit(j)&&!(d.q&(X|bit(j))))activations++}choices.push({j,cost:Number(!(B&bit(j))),hits,activations})}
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
 let start=solver.work,cap=Math.min(limit,solver.left),trail=[],learned=0,plans=0,plannerWork=0,receiverWork=0,unknown=0,bestExterior=null,distinctBank=new Set(),source=R.src;
 const out=(status,e={})=>({status,work:solver.work-start,plans,learned,plannerWork,receiverWork,unknown,bestExterior,distinctBanks:distinctBank.size,trail,...e});
 // All current signed clauses are source-global. The actual pins and
 // allowed bank remain fixed; the smaller base can be reopened by the
 // jointly selected original postings, not arbitrary additions.
 while(cap-(solver.work-start)>1000){
  let room=cap-(solver.work-start),p=plan(R,pins,base,allowed,Math.min(options.planCap??30000,Math.floor(room/3)),{first:options.first??false});solver.pay(p.work);plannerWork+=p.work;
  if(p.status==="CORE")return out("CORE",{plus:p.plus,minus:p.minus,plannerCore:true});
  if(p.status!=="PLAN"){unknown++;break}
  plans++;bestExterior=bestExterior===null?p.exterior:Math.min(bestExterior,p.exterior);let P=pins.concat(p.selection),B=[...new Set(base.concat(p.admissions))].sort((a,b)=>a-b);
  let key=B.join(",");distinctBank.add(key);let rem=cap-(solver.work-start);if(rem<1000)break;
  let z=solver.solve(P,B,Math.min(rem,options.receiverCap??40000));receiverWork+=z.work;trail.push({p,...z,selected:P.length,bank:B.length});
  if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen});
  if(z.status!=="CORE"){unknown++;break}
  if(!R.add(z,solver.pay))throw Error("planner violated an existing source requirement");learned++;
 }
 let rest=cap-(solver.work-start);if(rest>1000&&options.fallback!==false){let z=solver.solve(pins,allowed,rest);receiverWork+=z.work;if(z.status==="CORE"){try{R.add(z,()=>{})}catch(e){throw e}return out("CORE",{plus:z.plus,minus:z.minus,fallback:true})}if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen,fallback:true})}
 return out("UNKNOWN");
}

function campaign(K){
 let seed=369633,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,seedCores:0,plans:0,cores:0,unknown:0,positiveCost:0,globalChecks:0,capChecks:0,acquisitionQueries:0,acquisitionWitness:0,acquisitionCore:0,acquisitionLearned:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[],pack=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v<=1))pack.push(y);if(a.every(v=>v===1))Y.push(y)}
  let cores=[];for(let j=0;j<4;j++){let B=C.map((_,j)=>j).filter(()=>rnd(3)!==0),z=S.mixedSession(n,C,1e6).solve([],B);if(z.status==="CORE"){cores.push(z);T.seedCores++}}
  let src=D.demandSource(n,C,[]),R=K.requirements(src);for(let z of cores)R.add(z);
  for(let i=0;i<3;i++){let A=C.map((_,j)=>j).filter(()=>rnd(5)!==0),B=A.filter(()=>rnd(3)!==0),P=pack[rnd(pack.length)].filter(j=>B.includes(j)),ys=Y.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>A.includes(j)));let candidates=pack.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>A.includes(j))&&cores.every(c=>!c.plus.every(j=>y.includes(j))||c.minus.some(j=>y.includes(j)))),cost=candidates.map(y=>[y.filter(j=>!B.includes(j)).length,y.length-P.length]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])[0];
   let z=K.plan(R,P,B,A,1e6);T.queries++;ck(z.status!=="UNKNOWN"&&K.verifyPlan(n,C,cores,P,B,A,z),"plan");
   if(z.status==="PLAN"){T.plans++;T.positiveCost+=Number(z.exterior>0);ck(z.optimal&&cost&&cost[0]===z.exterior&&cost[1]===z.count,"exact joint minimum")}
   else {T.cores++;ck(!cost&&!ys.length&&z.plus.every(j=>P.includes(j))&&z.minus.every(j=>!A.includes(j)),"planner refusal");for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"source global")}}
   let q=K.plan(R,P,B,A,z.work-1);ck(q.status==="UNKNOWN"||q.status==="PLAN"&&!q.optimal,"short cap");T.capChecks++;
   let r0=K.requirements(src);for(let z of cores)r0.add(z);let ses=S.mixedSession(n,C,1e7),r=K.acquire(r0,ses,P,B,A,1e6,{planCap:20000,receiverCap:30000});T.acquisitionQueries++;T.acquisitionLearned+=r.learned;ck(r.status!=="UNKNOWN"&&(r.status==="WITNESS")===!!ys.length,"acquisition oracle");
   if(r.status==="WITNESS"){T.acquisitionWitness++;ck(Y.some(y=>y.length===r.chosen.length&&y.every(j=>r.chosen.includes(j))),"original witness")}else{T.acquisitionCore++;for(let y of Y)ck(!r.plus.every(j=>y.includes(j))||r.minus.some(j=>y.includes(j)),"acquisition global core")}
  }T.sources++;
 }return T;
}
module.exports={requirements,plan,verifyPlan,acquire,campaign};if(require.main===module)console.log(JSON.stringify(campaign({requirements,plan,verifyPlan,acquire})));
