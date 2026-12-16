'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Reuse signed original mixedSession, exact-one closure and source-global frontier-resolution semantics. Original-domain conflict intersection (arc consistency / failed-literal inference), with sufficient signed provenance; no universal C1 or clock claim.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js');
function demandSource(n,C,cores=[],pay=()=>{}){
 let m=C.length,W=1+Math.ceil(m/32),bit=j=>1n<<BigInt(j),all=bit(m)-1n,post=Array(n).fill(0n),masks=[],conflict=[],D=[];pay(n+m);
 for(let j=0;j<m;j++){let a=0n;pay();if(C[j].length!==3||new Set(C[j]).size!==3)throw Error("triple");for(let r of C[j]){pay(W);if(!Number.isInteger(r)||r<0||r>=n)throw Error("row");a|=bit(r);post[r]|=bit(j)}masks.push(a)}
 for(let j=0;j<m;j++){pay(W);conflict[j]=C[j].reduce((s,r)=>s|post[r],0n)&~bit(j)}
 for(let r=0;r<n;r++){pay();D.push({p:0n,q:post[r],row:r})}
 for(let z of cores){let p=0n,q=0n;for(let j of z.plus){pay(W);if(!Number.isInteger(j)||j<0||j>=m)throw Error("core ID");p|=bit(j)}for(let j of z.minus){pay(W);if(!Number.isInteger(j)||j<0||j>=m)throw Error("core ID");q|=bit(j)}if(p&q)throw Error("tautological core");D.push({p,q})}
 return {n,C,m,W,all,post,masks,conflict,D};
}

function closure(S,pins,bank,cap=500000,options={}){
 let {n,C,m,W,all,conflict,D}=S,work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),idx=v=>v.toString(2).length-1,v=new Int8Array(m).fill(-1),why=Array(m).fill(0n),X=0n,L=all,B=0n,P=0n,dead=null;
 let scans=0,passes=0,unit=0,compatibility=0,seedUnits=0,seedCompatibility=0,activeSeeds=0,peakBad=0;
 const out=(status,e={})=>({status,work,scans,passes,unit,compatibility,seedUnits,seedCompatibility,activeSeeds,peakBad,...e});
 function bits(a){let q=[];for(;a;a&=a-1n){pay(W);q.push(idx(a&-a))}return q}
 function reasons(mask){let h=0n;for(;mask;mask&=mask-1n){pay(W);let j=idx(mask&-mask);ck(v[j]!==-1,"reason assignment");h|=why[j]}return h}
 function force(j,b,h,kind){
  pay(W);if(v[j]>=0){if(v[j]!==b)dead=why[j]|h;return false}
  v[j]=b;why[j]=h;if(b===0){L&=~bit(j);return true}X|=bit(j);
  for(let q=conflict[j]&L;q;q&=q-1n){pay(W);let i=idx(q&-q);if(v[i]===1){dead=why[i]|h;break}if(v[i]===-1){v[i]=0;why[i]=h;L&=~bit(i)}}
  return true;
 }
 function core(h){return out("CORE",{plus:bits(h&P),minus:bits(h&~B)})}
 try{
  pay(2*m+pins.length+bank.length);for(let j of bank){pay(W);ck(Number.isInteger(j)&&j>=0&&j<m&&!(B&bit(j)),"bank");B|=bit(j)}
  for(let j of pins){pay(W);ck((B&bit(j))&&!(P&bit(j)),"pins");P|=bit(j)}
  for(let j of bits(all&~B))force(j,0,bit(j),"assumption");
  for(let j of pins){force(j,1,bit(j),"assumption");if(dead!==null)return core(dead)}
  let change=true;
  while(change){
   change=false;passes++;let active=0;
   for(let i=0;i<D.length;i++){
    pay(W);let d=D[i];scans++;if((d.p&X)!==d.p||(d.q&X))continue;if(i>=n)active++;
    let domain=d.q&L;
    if(!domain)return core(reasons(d.p)|reasons(d.q));
    if(!(domain&(domain-1n))){let j=idx(domain),h=reasons(d.p)|reasons(d.q&~domain);if(force(j,1,h,"unit")){change=true;unit++;if(i>=n)seedUnits++}if(dead!==null)return core(dead);continue}
    if(options.compatibility===false)continue;
    // Backward domain D is a necessary disjunction of original edges.
    // Any original j conflicting with every live member is impossible.
    let bad=L&~X;
    for(let q=domain;q&&bad;q&=q-1n){pay(W);bad&=conflict[idx(q&-q)]}
    if(!bad)continue;
    let base=reasons(d.p),count=0;
    for(let q=bad;q;q&=q-1n){pay(W);let j=idx(q&-q),compatible=d.q&~conflict[j];ck(!(compatible&L),"domain compatibility");let h=base|reasons(compatible);if(force(j,0,h,"compatibility")){change=true;compatibility++;count++;if(i>=n)seedCompatibility++}}
    peakBad=Math.max(peakBad,count);
   }
   activeSeeds=Math.max(activeSeeds,active);
  }
  let chosen=bits(X),support=bits(L);
  if(chosen.length*3===n){let a=Array(n).fill(0);pay(n+chosen.length);for(let j of chosen)for(let r of C[j]){pay();a[r]++}ck(a.every(v=>v===1),"original witness");return out("WITNESS",{chosen})}
  return out("OPEN",{pins:chosen,support,reasonMasks:why.map(String),released:bank.length-support.length,selected:chosen.length-pins.length});
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}

function independent(n,C,cores,pins,bank,compat=true){
 // Independent plain-set fixed point; no bitset or producer reasons.
 let m=C.length,v=Array.from({length:m},(_,j)=>bank.includes(j)?-1:0),post=Array.from({length:n},()=>[]),D=[];
 for(let j=0;j<m;j++)for(let r of C[j])post[r].push(j);
 for(let r of post)D.push({plus:[],minus:r});for(let c of cores)D.push(c);
 function conflict(i,j){return i!==j&&C[i].some(r=>C[j].includes(r))}
 for(let j of pins){if(v[j]===0)return {status:"CORE"};v[j]=1}
 let change=true;while(change){change=false;
  for(let j=0;j<m;j++)if(v[j]===1)for(let h=0;h<m;h++)if(conflict(j,h)){if(v[h]===1)return {status:"CORE"};if(v[h]===-1){v[h]=0;change=true}}
  for(let d of D){if(!d.plus.every(j=>v[j]===1)||d.minus.some(j=>v[j]===1))continue;let live=d.minus.filter(j=>v[j]!==0);if(!live.length)return {status:"CORE"};if(live.length===1){v[live[0]]=1;change=true;continue}
   if(compat)for(let j=0;j<m;j++)if(v[j]===-1&&live.every(h=>conflict(j,h))){v[j]=0;change=true}
  }
 }
 let P=[],B=[];for(let j=0;j<m;j++){if(v[j]===1)P.push(j);if(v[j]!==0)B.push(j)}
 return {status:P.length*3===n?"WITNESS":"OPEN",pins:P,support:B};
}

function compose(S,solver,pins,bank,cap=500000,options={}){
 let start=solver.work,limit=Math.min(cap,solver.left),z=closure(S,pins,bank,limit,options);solver.pay(z.work);
 let meta={...z};delete meta.reasonMasks;delete meta.pins;delete meta.support;
 if(z.status!=="OPEN")return {...z,work:solver.work-start,closure:meta};
 let reserve=3*S.m+1;if(solver.work-start+reserve>=limit)return {status:"UNKNOWN",work:solver.work-start,closure:meta};
 let r=solver.solve(z.pins,z.support,limit-(solver.work-start)-reserve);
 if(r.status!=="CORE")return {...r,work:solver.work-start,closure:meta};
 // Substitute each contracted literal's original sufficient provenance.
 solver.pay(S.m+r.plus.length+r.minus.length+1);let h=0n;for(let j of r.plus.concat(r.minus))h|=BigInt(z.reasonMasks[j]);let plus=[],minus=[],P=new Set(pins),B=new Set(bank);
 for(let j=0;j<S.m;j++)if(h&(1n<<BigInt(j))){if(P.has(j))plus.push(j);else if(!B.has(j))minus.push(j);else throw Error("transported core scope")}
 return {...r,plus,minus,work:solver.work-start,closure:meta};
}

function campaign(K){
 let seed=369955,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,witness:0,core:0,open:0,unknown:0,seedCores:0,compatibility:0,seedCompatibility:0,strictClosure:0,globalChecks:0,capChecks:0,composed:0,composedCore:0,composedWitness:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<500;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(10);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  let cores=[];for(let i=0;i<3;i++){let B=C.map((_,j)=>j).filter(()=>rnd(3)!==0),q=S.mixedSession(n,C,1e6).solve([],B);if(q.status==="CORE"){cores.push(q);T.seedCores++}}
  let src=K.demandSource(n,C,cores),ses=S.mixedSession(n,C,1e7);
  for(let i=0;i<4;i++){let B=C.map((_,j)=>j).filter(()=>rnd(6)!==0),P=B.filter(()=>rnd(8)===0),z=K.closure(src,P,B),q=K.independent(n,C,cores,P,B),base=K.closure(src,P,B,5e5,{compatibility:false}),ys=Y.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));T.queries++;ck(z.status!=="UNKNOWN"&&z.status===q.status,"independent closure");if(z.status==="OPEN")ck(z.pins.join()===q.pins.join()&&z.support.join()===q.support.join(),"closure equality");
   T[z.status.toLowerCase()]++;T.compatibility+=z.compatibility;T.seedCompatibility+=z.seedCompatibility;T.strictClosure+=Number(z.status!==base.status||z.status==="OPEN"&&z.support.length<base.support.length);
   if(z.status==="WITNESS")ck(ys.length,"witness");if(z.status==="CORE"){ck(!ys.length&&K.independent(n,C,cores,z.plus,C.map((_,j)=>j).filter(j=>!z.minus.includes(j))).status==="CORE","reduced signed core");for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"global core")}}
   if(z.status==="OPEN")for(let y of ys)ck(z.pins.every(j=>y.includes(j))&&y.every(j=>z.support.includes(j)),"lost original completion");
   let r=K.compose(src,ses,P,B,1e6);ck(r.status!=="UNKNOWN"&&(r.status==="WITNESS")===!!ys.length,"composed oracle");T.composed++;if(r.status==="CORE"){T.composedCore++;for(let y of Y)ck(!r.plus.every(j=>y.includes(j))||r.minus.some(j=>y.includes(j)),"composed global core")}else T.composedWitness++;
   ck(K.closure(src,P,B,z.work-1).status==="UNKNOWN","cap");T.capChecks++;
  }T.sources++;
 }return T;
}
function actualReplay(sources,ret,prior,refresh,weld,K,limit=25000000,queryCap=500000){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)},same=(a,b)=>a.length===b.length&&a.every(x=>b.includes(x));
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"fingerprint");
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),p=prior.find(x=>x.seed===seed),initial=[...new Set(carriers.flat())],states=new Map(),index=0;
  for(let a of p.attempts){let pins=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.set(index,{pins:pins.slice(),bank:[...B],i:a.i,oldWork:h.work});for(let x of h.actions){if(x.kind==="release")pins=pins.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let points=new Map();for(let schedule of refresh)for(let d of schedule.results.find(x=>x.seed===seed).details)if(d.lift?.point?.chosen)points.set(schedule.opt.name+":"+d.index,d.lift.point.chosen);
  let cores=[],seedWork=0,seen=new Set();for(let q of weld.find(x=>x.seed===seed).unionResults){let st=states.get(q.index),Y=points.get(q.schedule+":"+q.index),bank=[...new Set(carriers[st.i].concat(Y))].sort((a,b)=>a-b),ses=S.mixedSession(n,C,100000),z=ses.solve(st.pins,bank,ses.left);seedWork+=ses.work;ck(z.status==="CORE"&&same(z.plus,q.plus)&&same(z.minus,q.minus),"rederive seed");let key=z.plus.slice().sort((a,b)=>a-b).join(",")+"|"+z.minus.slice().sort((a,b)=>a-b).join(",");if(!seen.has(key)){seen.add(key);cores.push(z)}}
  let arms=[];
  for(let mode of ["original","rows","seeded"]){
   let ses=S.mixedSession(n,C,limit),source=mode==="original"?null:K.demandSource(n,C,mode==="seeded"?cores:[],ses.pay),T={mode,queries:0,core:0,witness:0,unknown:0,unrun:0,closureWork:0,compatibility:0,seedCompatibility:0,unit:0,seedUnits:0,activeSeeds:0,closureCore:0,closureWitness:0,closureUnknown:0,details:[]};
   for(let [i,st] of states){if(ses.left<10000){T.unrun++;continue}
    let z=mode==="original"?ses.solve(st.pins,st.bank,Math.min(queryCap,ses.left)):K.compose(source,ses,st.pins,st.bank,Math.min(queryCap,ses.left));
    T.queries++;T[z.status.toLowerCase()]++;
    if(z.closure){let q=z.closure;T.closureWork+=q.work;T.compatibility+=q.compatibility;T.seedCompatibility+=q.seedCompatibility;T.unit+=q.unit;T.seedUnits+=q.seedUnits;T.activeSeeds+=q.activeSeeds;T.closureCore+=Number(q.status==="CORE");T.closureWitness+=Number(q.status==="WITNESS");T.closureUnknown+=Number(q.status==="UNKNOWN")}
    if(z.status==="CORE"){ck(z.plus.every(j=>st.pins.includes(j))&&z.minus.every(j=>!st.bank.includes(j)),"core scope");if(z.closure?.status==="CORE")ck(K.independent(n,C,mode==="seeded"?cores:[],z.plus,C.map((_,j)=>j).filter(j=>!z.minus.includes(j))).status==="CORE","independent closure core")}
    if(z.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&st.pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>st.bank.includes(j)),"original witness")}
    T.details.push({index:i,pins:st.pins.length,bank:st.bank.length,...z});
   }
   T.stats=ses.stats();arms.push(T);
  }results.push({seed,fingerprint:hash,seedWork,uniqueSeeds:cores.length,arms})
 }return results;
}
function actual(limit=25000000,queryCap=500000){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,refresh=require('./receipts/pnp_bidi_binary_parity_refresh_20261214.json').results,weld=require('./receipts/pnp_bidi_rooted_parity_packing_weld_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,refresh,weld,{demandSource,closure,independent,compose},limit,queryCap)}
module.exports={demandSource,closure,independent,compose,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({demandSource,closure,independent,compose})));
