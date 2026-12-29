'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Reuse check_pnp_frontier_resolution.py (named original resolution DAG), original exact-one and mixed signed-core owners. Classical watched-clause propagation and first-UIP resolution; assumptions are decisions, never global axioms. Source-specific learned clauses; no uniform C1 or machine clock claim.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js');
function originalCNF(n,C,pay=()=>{}){
 let m=C.length,post=Array.from({length:n},()=>[]),F=[];pay(n+m);
 for(let j=0;j<m;j++){pay();if(C[j].length!==3||new Set(C[j]).size!==3)throw Error("triple");for(let r of C[j]){pay();if(!Number.isInteger(r)||r<0||r>=n)throw Error("row");post[r].push(j+1)}}
 for(let a of post){pay(a.length+1);F.push(a);for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){pay(3);F.push([-a[j],-a[i]])}}
 return {F,post};
}

function coreClause(z){return z.plus.map(j=>-j-1).concat(z.minus.map(j=>j+1))}

function session(n,C,cores=[],limit=25000000){
 let m=C.length,work=0,cap=limit,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(v,s)=>{if(!v)throw Error(s)},norm=a=>[...new Set(a)].sort((a,b)=>a-b),key=a=>norm(a).join(","),W=Array.from({length:2*m},()=>[]),D=[],proof=[],index=new Map(),units=[],empty=-1;
 let T={queries:0,decisions:0,assumptions:0,propagations:0,watchScans:0,conflicts:0,learned:0,resolutions:0,coreHits:0,seedPropagations:0,learnedPropagations:0,restarts:0,backjumps:0,coreQueries:0,witnesses:0,unknown:0},original=originalCNF(n,C,pay),F=original.F,seedEnd=F.length;
 const ix=l=>2*(Math.abs(l)-1)+Number(l<0);
 function add(a,kind){
  pay(1+a.length);a=norm(a);let id=D.length,k=a.join(",");D.push({a,w:[0,Math.min(1,a.length-1)],kind});if(!index.has(k))index.set(k,id);
  if(a.length===0)empty=id;else if(a.length===1)units.push(id);else{W[ix(a[0])].push(id);W[ix(a[1])].push(id)}return id;
 }
 for(let c of F)add(c,"original");for(let z of cores){let a=coreClause(z);ck(a.every(l=>Math.abs(l)<=m&&l!==0)&&!a.some(l=>a.includes(-l)),"source signed clause");add(a,"seed")}seedEnd=D.length;
 let val,lev,reason,trail,ends,head,phase,activity,inc=1;
 activity=new Float64Array(m+1);phase=new Int8Array(m+1).fill(-1);pay(2*m+2);
 for(let a of original.post)for(let l of a){pay();activity[l]+=1}
 function value(l){return val[Math.abs(l)]*(l>0?1:-1)}
 function enqueue(l,r){
  pay();let v=Math.abs(l),s=l>0?1:-1;if(val[v])return val[v]===s;
  val[v]=s;lev[v]=ends.length;reason[v]=r;trail.push(l);phase[v]=s;
  if(r>=0){T.propagations++;if(D[r].kind==="seed")T.seedPropagations++;if(D[r].kind==="learned")T.learnedPropagations++}return true;
 }
 function propagate(){
  while(head<trail.length){let l=-trail[head++],list=W[ix(l)];for(let i=0;i<list.length;){
   pay();T.watchScans++;let id=list[i],q=D[id],a=q.a,w=q.w,p=a[w[0]]===l?0:1;ck(a[w[p]]===l,"watch identity");let other=a[w[1-p]];
   if(value(other)===1){i++;continue}
   let j=0;for(;j<a.length;j++){pay();if(j!==w[0]&&j!==w[1]&&value(a[j])>=0)break}
   if(j<a.length){w[p]=j;list[i]=list[list.length-1];list.pop();W[ix(a[j])].push(id);continue}
   if(value(other)===-1){if(q.kind==="seed")T.coreHits++;return id}
   ck(enqueue(other,id),"watch unit");i++;
  }}return -1;
 }
 function backtrack(l){
  if(ends.length<=l)return;let t=ends[l];for(let i=trail.length-1;i>=t;i--){pay();let v=Math.abs(trail[i]);val[v]=0;lev[v]=0;reason[v]=-1}trail.length=t;ends.length=l;head=Math.min(head,t);
 }
 function resolve(a,b,p){pay(1+a.length+b.length);ck(a.includes(p)&&b.includes(-p),"resolution pivot");let c=new Set(a.filter(l=>l!==p));for(let l of b)if(l!==-p)c.add(l);let z=[...c];ck(!z.some(l=>c.has(-l)),"non-tautological trail resolution");return z}
 function learn(conflict,root=false){
  let c=D[conflict].a.slice(),steps=[],level=ends.length,at=trail.length-1;
  let count=()=>{pay(c.length);return c.reduce((s,l)=>s+Number(lev[Math.abs(l)]===level),0)};
  while(root?c.length>0:count()>1){
   let l=0;for(;at>=0;at--){pay();let t=trail[at];if((root||lev[Math.abs(t)]===level)&&c.includes(-t)){l=t;at--;break}}
   ck(l!==0&&reason[Math.abs(l)]>=0,"reason before first UIP");let r=reason[Math.abs(l)];c=resolve(c,D[r].a,-l);steps.push([r,-l]);T.resolutions++;
  }
  pay(c.length+steps.length);ck(c.every(l=>value(l)===-1),"learned falsified");let asserting=root?0:c.find(l=>lev[Math.abs(l)]===level);if(!root)ck(asserting,"asserting literal");
  let jump=0;for(let l of c){pay();let v=Math.abs(l);activity[v]+=inc;if(l!==asserting)jump=Math.max(jump,lev[v])}
  inc*=1.03;if(inc>1e100){pay(m);for(let i=1;i<=m;i++)activity[i]*=1e-100;inc*=1e-100}
  let existing=index.get(key(c)),id;
  if(existing!==undefined)id=existing;else{id=add(c,"learned");proof.push({id,conflict,steps,clause:D[id].a.slice()});T.learned++}
  // Learned clauses are inserted with watches on the two greatest levels,
  // so after the backjump their asserting literal is a valid watch.
  if(existing===undefined&&c.length>1){let q=D[id];for(let p=0;p<2;p++){let L=W[ix(q.a[q.w[p]])];let k=L.lastIndexOf(id);ck(k>=0,"watch removal");L.splice(k,1)}let rank=q.a.map((l,i)=>({i,l})).sort((a,b)=>lev[Math.abs(b.l)]-lev[Math.abs(a.l)]);q.w=[rank[0].i,rank[1].i];for(let p of q.w)W[ix(q.a[p])].push(id)}
  return {id,asserting,jump};
 }
 function solve(pins,bank,allowance=500000,preferred=[]){
  let before=work,start={...T};cap=Math.min(limit,work+allowance);
  let out=(status,e={})=>({status,work:work-before,...Object.fromEntries(Object.keys(T).map(k=>[k,T[k]-start[k]])),...e});
  try{
   T.queries++;pay(5*(m+1)+bank.length+pins.length+preferred.length);let B=new Set(bank),P=new Set(pins),pref=new Set(preferred);ck(P.size===pins.length&&B.size===bank.length&&pins.every(j=>B.has(j))&&bank.every(j=>Number.isInteger(j)&&j>=0&&j<m),"assumptions");
   val=new Int8Array(m+1);lev=new Int32Array(m+1);reason=new Int32Array(m+1).fill(-1);trail=[];ends=[];head=0;
   for(let j=0;j<m;j++){pay();if(pref.has(j))phase[j+1]=1;else if(preferred.length)phase[j+1]=-1}
   let A=pins.map(j=>j+1);for(let j=0;j<m;j++){pay();if(!B.has(j))A.push(-j-1)}
   if(empty>=0){T.coreQueries++;return out("CORE",{plus:[],minus:[],global:true})}
   for(let id of units){pay();if(!enqueue(D[id].a[0],id)){let z=learn(id,true);T.coreQueries++;return out("CORE",{plus:[],minus:[],global:true,proofId:z.id})}}
   let since=0,nextRestart=128;
   for(;;){
    let bad=propagate();
    if(bad>=0){T.conflicts++;since++;if(!ends.length){let z=learn(bad,true);T.coreQueries++;return out("CORE",{plus:[],minus:[],global:true,proofId:z.id})}
     let z=learn(bad);if(z.jump+1<ends.length)T.backjumps++;backtrack(z.jump);ck(enqueue(z.asserting,z.id),"assert after backjump");
     if(since>=nextRestart){backtrack(0);since=0;nextRestart=Math.ceil(nextRestart*1.4);T.restarts++;for(let id of units){pay();ck(enqueue(D[id].a[0],id),"root units")}}
     continue;
    }
    if(ends.length<A.length){
     let l=A[ends.length];pay();let v=value(l);if(v===-1){
      // The current prefix is already refuted by propagation through
      // global clauses. Resolve its falsified literal to the earlier
      // assumption decisions, retaining the failed literal itself.
      let r=reason[Math.abs(l)],c=r>=0?D[r].a.slice():[-l],steps=[],keep=l;
      ck(r>=0,"failed assumption has reason");for(let i=trail.length-1;i>=0;i--){pay();let t=trail[i],p=-t,j=reason[Math.abs(t)];if(p!==keep&&j>=0&&c.includes(p)){c=resolve(c,D[j].a,p);steps.push([j,p]);T.resolutions++}}
      let allowed=new Set(A.slice(0,ends.length+1).map(x=>-x));ck(c.every(x=>allowed.has(x)),"assumption core scope");
      let id=index.get(key(c));if(id===undefined){id=add(c,"learned");proof.push({id,conflict:r,steps,clause:D[id].a.slice()});T.learned++}
      let plus=c.filter(x=>x<0).map(x=>-x-1),minus=c.filter(x=>x>0).map(x=>x-1);
      T.coreQueries++;return out("CORE",{plus,minus,proofId:id});
     }
     ends.push(trail.length);T.assumptions++;if(v===0)ck(enqueue(l,-1),"assumption");
     continue;
    }
    let best=0,score=-Infinity;
    // Choose an original unpaid row with the smallest live posting
    // domain; rank its columns by global learned interaction activity.
    let size=Infinity;
    for(let row of original.post){pay();let live=[],paid=false;for(let j of row){pay();if(val[j]===1){paid=true;break}if(val[j]===0)live.push(j)}
     if(paid)continue;ck(live.length>=2,"propagation fixed point");if(live.length>size)continue;
     if(live.length<size){size=live.length;best=0;score=-Infinity}
     for(let j of live){pay();let a=activity[j]+(phase[j]===1?inc*.1:0);if(a>score){score=a;best=j}}
    }
    if(!best){
     let chosen=[];for(let j=1;j<=m;j++){pay();if(val[j]===1)chosen.push(j-1)}
     let count=Array(n).fill(0);pay(n+chosen.length);for(let j of chosen)for(let r of C[j]){pay();count[r]++}
     ck(count.every(v=>v===1)&&pins.every(j=>chosen.includes(j))&&chosen.every(j=>B.has(j)),"original witness");T.witnesses++;return out("WITNESS",{chosen});
    }
    ends.push(trail.length);T.decisions++;ck(enqueue(best,-1),"forward row edge");
   }
  }catch(e){if(e===stop){T.unknown++;return out("UNKNOWN")}throw e}finally{cap=limit}
 }
 function verifyProof(){
  // Independently replay named resolution chains; original and seed
  // clauses have separate provenance. No assumption is a proof axiom.
  let V=D.slice(0,seedEnd).map(q=>q.a.slice());
  for(let p of proof){if(p.id!==V.length||p.conflict<0||p.conflict>=V.length)return false;let c=new Set(V[p.conflict]);for(let [r,l] of p.steps){if(!V[r]||!c.has(l)||!V[r].includes(-l))return false;c.delete(l);for(let a of V[r])if(a!==-l)c.add(a)}if(c.size!==p.clause.length||p.clause.some(l=>!c.has(l)))return false;V.push(p.clause)}
  return V.length===D.length;
 }
 return {solve,verifyProof,stats:()=>({...T,work,clauses:D.length,proofRecords:proof.length}),get work(){return work},get left(){return limit-work},stop,proof};
}

function campaign(K){
 let seed=369914,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,witness:0,core:0,global:0,unknown:0,seedCores:0,learned:0,resolutions:0,proofs:0,globalChecks:0,capChecks:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  let cores=[];for(let q=0;q<2;q++){let B=C.map((_,j)=>j).filter(()=>rnd(3)!==0),z=S.mixedSession(n,C,1e6).solve([],B);if(z.status==="CORE"){cores.push(z);T.seedCores++}}
  let s=K.session(n,C,cores,5e6);
  for(let q=0;q<4;q++){let B=C.map((_,j)=>j).filter(()=>rnd(5)!==0),P=B.filter(()=>rnd(8)===0),yes=Y.some(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j))),z=s.solve(P,B,1e6);T.queries++;ck(z.status!=="UNKNOWN","small cap");
   if(z.status==="WITNESS"){T.witness++;ck(yes,"witness")}else{T.core++;T.global+=Number(!!z.global);ck(!yes&&z.plus.every(j=>P.includes(j))&&z.minus.every(j=>!B.includes(j)),"conditioned core");for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"source global")}}
   if(q===0){let a=K.session(n,C,cores,5e6);ck(a.solve(P,B,z.work-1).status==="UNKNOWN","first query cap");T.capChecks++}
  }
  ck(s.verifyProof(),"resolution replay");T.proofs++;T.learned+=s.stats().learned;T.resolutions+=s.stats().resolutions;T.sources++;
 }return T;
}
function actualReplay(sources,ret,prior,refresh,weld,K,limit=25000000,queryCap=500000){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)},same=(a,b)=>a.length===b.length&&a.every(x=>b.includes(x));
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"source fingerprint");
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),p=prior.find(x=>x.seed===seed),initial=[...new Set(carriers.flat())],states=new Map(),index=0;
  for(let a of p.attempts){let pins=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.set(index,{pins:pins.slice(),bank:[...B],i:a.i,oldWork:h.work});for(let x of h.actions){if(x.kind==="release")pins=pins.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let point=new Map(),bySchedule=new Map();for(let schedule of refresh){let q=schedule.results.find(x=>x.seed===seed);for(let d of q.details){let Y=d.lift?.point?.chosen;if(!Y)continue;bySchedule.set(schedule.opt.name+":"+d.index,Y);if(!point.has(d.index)||Y.length<point.get(d.index).length)point.set(d.index,Y)}}
  let cores=[],seedWork=0,seen=new Set(),old=weld.find(x=>x.seed===seed);for(let q of old.unionResults){let st=states.get(q.index),Y=bySchedule.get(q.schedule+":"+q.index),bank=[...new Set(carriers[st.i].concat(Y))].sort((a,b)=>a-b);
   ck(bank.length===q.bank&&q.status==="CORE","seed scope");let ses=S.mixedSession(n,C,100000),z=ses.solve(st.pins,bank,ses.left);seedWork+=ses.work;ck(z.status==="CORE"&&same(z.plus,q.plus)&&same(z.minus,q.minus),"rederive source seed");
   let key=K.coreClause(z).sort((a,b)=>a-b).join(",");if(!seen.has(key)){seen.add(key);cores.push(z)}
  }
  let arms=[];
  for(let seeded of [false,true]){
   let ses=K.session(n,C,seeded?cores:[],limit),T={seeded,queries:0,core:0,witness:0,unknown:0,unrun:0,oldWork:0,details:[],proofVerified:false};
   for(let [i,st] of states){
    if(ses.left<10000){T.unrun++;continue}
    let z=ses.solve(st.pins,st.bank,Math.min(queryCap,ses.left),point.get(i)??carriers[st.i]);T.queries++;T[z.status.toLowerCase()]++;T.oldWork+=st.oldWork;
    if(z.status==="CORE")ck(z.plus.every(j=>st.pins.includes(j))&&z.minus.every(j=>!st.bank.includes(j)),"conditioned result scope");
    if(z.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&st.pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>st.bank.includes(j)),"independent actual witness")}
    T.details.push({index:i,pins:st.pins.length,bank:st.bank.length,...z});
   }
   ck(ses.verifyProof(),"actual independent resolution replay");T.proofVerified=true;T.stats=ses.stats();arms.push(T);
  }
  results.push({seed,fingerprint:hash,seedReceipts:old.unionResults.length,uniqueSeeds:cores.length,seedWork,arms});
 }return results;
}
function actual(limit=25000000,queryCap=500000){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,refresh=require('./receipts/pnp_bidi_binary_parity_refresh_20261214.json').results,weld=require('./receipts/pnp_bidi_rooted_parity_packing_weld_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,refresh,weld,{session,coreClause},limit,queryCap)}
module.exports={originalCNF,coreClause,session,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({session})));
