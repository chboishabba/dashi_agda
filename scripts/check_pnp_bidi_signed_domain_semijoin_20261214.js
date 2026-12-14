'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Reuse original signed core, domain closure, source-global resolution and separator row strata. Conditional domain semijoin and subsumption; named source-relative proof replay. No uniform C1 or native bit clock.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js'),D=require('./check_pnp_bidi_collective_demand_closure_20261214.js');
function compress(src,seeds,limit=5000000,opt={}){
 const {n,m,W,post,conflict,all}=src,bit=j=>1n<<BigInt(j),idx=b=>b.toString(2).length-1;let work=0,stop=Symbol(),pay=(v=1)=>{if(v>limit-work)throw stop;work+=v},steps=[],roots=[],dedup=new Map(),T={rounds:0,subsumed:0,blocked:0,semijoins:0,removed:0,pairs:0,strict:0},ck=(v,s)=>{if(!v)throw Error(s)};
 function mask(a){let v=0n;for(let j of a){pay(W);ck(Number.isInteger(j)&&j>=0&&j<m&&!(v&bit(j)),"ID");v|=bit(j)}return v}
 function ids(v){let a=[];for(;v;v&=v-1n){pay(W);a.push(idx(v&-v))}return a}
 function add(p,q,rule){pay(W);let id=steps.length;steps.push({p,q,...rule});return id}
 function put(p,q,rule){let key=p+":"+q;pay(W);if(dedup.has(key))return dedup.get(key);let id=add(p,q,rule);dedup.set(key,id);return id}
 function bad(p){let a=0n;for(let v=p;v;v&=v-1n){pay(W);a|=conflict[idx(v&-v)]}return a}
 function domain(q,b){return q&~b}
 function shrink(id,other,b){
  let a=steps[id],d=steps[other];pay(W);if((d.p&~a.p)||d.q&a.p)return id;
  let u=domain(d.q,b),no=all;
  for(let v=u;v&&no;v&=v-1n){pay(W);no&=conflict[idx(v&-v)]}
  let q=a.q&~no;if(q===a.q)return id;
  T.semijoins++;T.removed+=ids(a.q^q).length;return put(a.p,q,{rule:"semijoin",a:id,b:other});
 }
 let active=[];
 try{
  for(let r=0;r<n;r++)roots.push(add(0n,post[r],{rule:"row",r}));
  for(let i=0;i<seeds.length;i++){let p=mask(seeds[i].plus),q=mask(seeds[i].minus);ck(!(p&q),"tautology");let id=add(p,q,{rule:"seed",i});active.push(id);dedup.set(p+":"+q,id)}
  for(let pass=0;pass<(opt.rounds??3);pass++){T.rounds++;let changed=false,next=[];
   for(let start of active){let id=start,a=steps[id],b=bad(a.p);if(b&a.p)continue;
    let q=domain(a.q,b);if(q!==a.q){T.blocked++;T.removed+=ids(a.q^q).length;id=put(a.p,q,{rule:"blocked",a:id});changed=true}
    for(let j of roots.concat(opt.cross===false?[]:active)){pay(W);if(id===j)continue;T.pairs++;let k=shrink(id,j,b);if(k!==id){id=k;changed=true}if(!steps[id].q)break}
    if(id!==start)T.strict++;next.push(id);
   }
   // Retain the strongest antichain; rows remain implicit and are also
   // valid subsumers. No inference is made by discarding a clause.
   let sorted=[...new Set(next)].map(i=>({i,w:ids(steps[i].p|steps[i].q).length})).sort((a,b)=>a.w-b.w||a.i-b.i),keep=[];
   for(let {i} of sorted){let a=steps[i],sub=false;for(let j of roots.concat(keep)){pay(W);let b=steps[j];if(!(b.p&~a.p)&&!(b.q&~a.q)){sub=true;break}}if(sub){T.subsumed++;changed=true}else keep.push(i)}
   active=keep;if(!changed)break;
  }
  return out("COMPLETE");
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
 function out(status){return {status,work,...T,active,steps:steps.map(a=>({...a,p:String(a.p),q:String(a.q)})),cores:active.map(i=>({plus:plain(steps[i].p),minus:plain(steps[i].q)}))}}
 function plain(v){let a=[];for(;v;v&=v-1n)a.push(idx(v&-v));return a}
}

function verify(src,seeds,z){
 let D=[],bit=j=>1n<<BigInt(j),mask=a=>a.reduce((v,j)=>v|bit(j),0n),conf=(j,k)=>j!==k&&src.C[j].some(r=>src.C[k].includes(r)),ids=v=>Array.from({length:src.m},(_,i)=>i).filter(i=>v&bit(i));
 for(let a of z.steps){let p=BigInt(a.p),q=BigInt(a.q);if(p<0n||q<0n||(p|q)&~src.all||p&q)return false;
  if(a.rule==="row"){if(p||q!==src.post[a.r])return false}
  else if(a.rule==="seed"){let s=seeds[a.i];if(!s||p!==mask(s.plus)||q!==mask(s.minus))return false}
  else {let u=D[a.a];if(!u||p!==u.p)return false;let P=ids(p),Q=ids(u.q),live=j=>!P.some(h=>conf(j,h));
   if(a.rule==="blocked"){if(q!==mask(Q.filter(live)))return false}
   else if(a.rule==="semijoin"){let b=D[a.b];if(!b||b.p&~p||b.q&p)return false;let U=ids(b.q).filter(live);if(q!==mask(Q.filter(j=>U.some(h=>!conf(j,h)))))return false}
   else return false;
  }D.push({p,q});
 }
 return z.active.length===z.cores.length&&z.active.every((i,k)=>D[i]&&D[i].p===mask(z.cores[k].plus)&&D[i].q===mask(z.cores[k].minus));
}

function campaign(K){
 let seed=369823,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,seeds:0,outputs:0,globalChecks:0,semijoins:0,blocked:0,subsumed:0,removed:0,strict:0,proofs:0,cap:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  let ses=S.mixedSession(n,C,1e7),seeds=[];for(let i=0;i<12;i++){let B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),P=[],rs=new Set();for(let j of B)if(rnd(5)===0&&C[j].every(r=>!rs.has(r))){P.push(j);C[j].forEach(r=>rs.add(r))}let z=ses.solve(P,B,1e6);if(z.status==="CORE")seeds.push(z)}
  let src=D.demandSource(n,C,[]),z=K.compress(src,seeds);ck(z.status==="COMPLETE"&&K.verify(src,seeds,z),"compression proof");
  for(let c of z.steps){let p=BigInt(c.p),q=BigInt(c.q);for(let y of Y){let X=y.reduce((a,j)=>a|(1n<<BigInt(j)),0n);ck((p&X)!==p||!!(q&X),"global clause");T.globalChecks++}}
  let q=K.compress(src,seeds,Math.max(0,z.work-1));ck(q.status==="UNKNOWN"&&K.verify(src,seeds,q),"cutoff proof");T.cap++;T.sources++;T.seeds+=seeds.length;T.outputs+=z.cores.length;T.proofs+=z.steps.length;for(let k of ["semijoins","blocked","subsumed","removed","strict"])T[k]+=z[k];
 }return T;
}
function actualReplay(sources,ret,prior,weld,mono,K,limit=25000000,queryCap=500000){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){
  let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"fingerprint");
  let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],states=[],index=0,all=C.map((_,j)=>j);
  for(let a of prior.find(x=>x.seed===seed).attempts){let P=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.push({index,pins:P.slice(),bank:[...B]});for(let x of h.actions){if(x.kind==="release")P=P.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let input=weld.find(x=>x.seed===seed).unionResults.concat(mono.find(x=>x.seed===seed).arms.find(x=>x.mode==="indexed_monotone_first").details.flatMap(x=>x.trail.filter(z=>z.status==="CORE")));
  let seeds=[],seen=new Set(),reproof=0,unverified=0,duplicates=0,reproved=0,solver=S.mixedSession(n,C,limit);
  for(let z of input){let key=z.plus.slice().sort((a,b)=>a-b).join(",")+"|"+z.minus.slice().sort((a,b)=>a-b).join(",");if(seen.has(key)){duplicates++;continue}seen.add(key);
   let q=solver.solve(z.plus,all.filter(j=>!z.minus.includes(j)),Math.min(100000,solver.left));reproof+=q.work;if(q.status==="UNKNOWN"){unverified++;continue}ck(q.status==="CORE","seed contradiction");reproved++;seeds.push({plus:q.plus,minus:q.minus})}
  let src=D.demandSource(n,C,[]),z=K.compress(src,seeds,10000000,{rounds:3});ck(K.verify(src,seeds,z),"independent proof");
  const widths=a=>({count:a.length,positive:a.reduce((s,c)=>s+c.plus.length,0),negative:a.reduce((s,c)=>s+c.minus.length,0),mean:a.reduce((s,c)=>s+c.plus.length+c.minus.length,0)/Math.max(1,a.length),min:Math.min(...a.map(c=>c.plus.length+c.minus.length))});
  let arms=[];
  for(let mode of ["raw","compressed"]){
   let ses=S.mixedSession(n,C,limit),bank=mode==="raw"?seeds:z.cores,ds=D.demandSource(n,C,bank,ses.pay),T={mode,queries:0,core:0,witness:0,unknown:0,closureWork:0,seedUnits:0,seedCompatibility:0,compatibility:0,unit:0,removed:0,closureCore:0,details:[]};
   for(let st of states){let q=D.compose(ds,ses,st.pins,st.bank,Math.min(queryCap,ses.left));T.queries++;T[q.status.toLowerCase()]++;let cl=q.closure;if(cl){T.closureWork+=cl.work;T.seedUnits+=cl.seedUnits;T.seedCompatibility+=cl.seedCompatibility;T.compatibility+=cl.compatibility;T.unit+=cl.unit;T.removed+=cl.released??0;T.closureCore+=Number(cl.status==="CORE")}
    if(q.status==="CORE"){ck(q.plus.every(j=>st.pins.includes(j))&&q.minus.every(j=>!st.bank.includes(j)),"core scope");if(cl?.status==="CORE")ck(D.independent(n,C,bank,q.plus,all.filter(j=>!q.minus.includes(j))).status==="CORE","core replay")}
    if(q.status==="WITNESS"){let a=Array(n).fill(0);for(let j of q.chosen)for(let r of C[j])a[r]++;ck(a.every(x=>x===1)&&st.pins.every(j=>q.chosen.includes(j))&&q.chosen.every(j=>st.bank.includes(j)),"witness")}
    T.details.push({index:st.index,...q});
   }T.stats=ses.stats();arms.push(T)
  }
  let {steps,cores,active,...stats}=z;results.push({seed,fingerprint:hash,input:input.length,reproved,duplicates,unverified,reproof,raw:widths(seeds),compressed:widths(cores),compression:stats,proof:{steps,active,cores},seeds,arms})
 }return results
}
function actual(){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,weld=require('./receipts/pnp_bidi_rooted_parity_packing_weld_20261214.json').results,mono=require('./receipts/pnp_bidi_monotone_signed_reopening_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,weld,mono,{compress,verify})}
module.exports={compress,verify,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({compress,verify})));
