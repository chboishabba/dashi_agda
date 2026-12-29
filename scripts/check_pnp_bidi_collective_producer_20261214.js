'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Collective source-global positive
// demand branching and exact original conflict discharge. Classical DPLL /
// exact cover branching; DASHI extension reuses the committed proof DAG.
// Fixed work clock returns UNKNOWN, never a negative certificate on timeout.
const K=require("./check_pnp_bidi_proof_directed_acquisition_20261214.js");
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),idx=x=>x.toString(2).length-1;
function ids(x){let a=[];for(;x;x&=x-1n)a.push(idx(x&-x));return a}
function pop(x,lim=Infinity){let n=0;for(;x&&n<lim;x&=x-1n)n++;return n}
function setup(G,P,st,maxExtra=96){
 let {X,A}=G.carrier(st),M=new Map(),T={inventory:P.unique.length,projectionChecks:0,projectedIncidences:0,subsumptionChecks:0};
 for(let z of P.unique){T.projectionChecks++;if(z.e&X)continue;let d=z.e&A,w=pop(d,7);if(w>6)continue;let old=M.get(d);if(!old||pop(z.e)<pop(old.e))M.set(d,{...z,d,w})}
 let rows=G.post.filter(e=>!(e&X)).map(e=>e&A),extra=[];
 for(let z of [...M.values()].sort((a,b)=>a.w-b.w||pop(a.e)-pop(b.e))){
  if(extra.length>=maxExtra)break;let dominated=false;
  for(let d of rows){T.subsumptionChecks++;if(!(d&~z.d)){dominated=true;break}}
  if(!dominated)for(let e of extra){T.subsumptionChecks++;if(!(e.d&~z.d)){dominated=true;break}}
  if(!dominated){extra.push(z);T.projectedIncidences+=z.w}
 }
 return {extra,T}
}
function producer(G,P,st,cap=6000000,opt={}){
 const {X,A,U,V}=G.carrier(st),init=setup(G,P,st,opt.maxExtra??96),extra=init.extra;
 const proof=[],D=new Map(),seen=new Map(),memo=new Map(),T={...init.T,extra:extra.length,work:0,nodes:0,rowScans:0,collectiveScans:0,collectivePivots:0,branches:0,proofNodes:0,proofPivots:0,memoHits:0,backjumps:0,learnedScans:0,proofBytes:0,depth:0},stop=Symbol();
 function pay(n=1){if(n>cap-T.work)throw stop;T.work+=n}
 const lookup=r=>D.has(r)?D.get(r):P.D.get(r);
 function learn(base,branches,e){
  pay(1+branches.length);let r=seen.get(e);if(r!==undefined)return {e,ref:r};
  r="new:"+proof.length;ck(K.discharge(G,lookup(base),branches,lookup)===e,"producer exact discharge");
  D.set(r,e);seen.set(e,r);proof.push({ref:r,base,branches});T.proofNodes++;T.proofPivots+=branches.length;return {e,ref:r}
 }
 function go(q,a,x,depth){
  pay();T.nodes++;T.depth=Math.max(T.depth,depth);if(!q)return {chosen:[]};
  let v=x|a,key=String(v),old=memo.get(key);if(old){T.memoHits++;return old}
  let best=0n,sz=Infinity,base=null,collective=false;
  for(let rows=q;rows;rows&=rows-1n){pay();T.rowScans++;let r=idx(rows&-rows),e=G.post[r],d=e&a;if(!d)return {e,ref:"row:"+r};let k=pop(d,sz);if(k<sz){best=d;sz=k;base="row:"+r;if(k===1)break}}
  if(sz>1)for(let z of extra){pay();T.collectiveScans++;if(z.e&x)continue;let d=z.e&a;if(!d)return {e:z.e,ref:z.ref};let k=pop(d,sz);if(k<sz){sz=k;best=d;base=z.ref;collective=true;if(k===1)break}}
  if(collective)T.collectivePivots++;
  let E=lookup(base)&~best,branches=[],order=[];
  for(let j of ids(best)){pay();let score=pop(G.conf[j]&a);order.push({j,score})}
  order.sort((a,b)=>a.score-b.score||a.j-b.j);
  if(opt.reverse)order.reverse();
  for(let {j} of order){pay();T.branches++;let z=go(q&~G.mask[j],a&~G.conf[j],x|bit(j),depth+1);
   if(z.chosen)return {chosen:[j,...z.chosen]};
   ck(!(z.e&(x|bit(j)|(a&~G.conf[j]))),"child scope");
   if(!(z.e&v)){T.backjumps++;if(memo.size<(opt.memoLimit??150000))memo.set(key,z);return z}
   branches.push({j,ref:z.ref});E|=z.e&~G.conf[j]
  }
  let z=learn(base,branches,E);ck(!(z.e&v),"parent scope");if(memo.size<(opt.memoLimit??150000))memo.set(key,z);return z
 }
 function extract(r){let set=new Set(),todo=[r];while(todo.length){let v=todo.pop();if(!v.startsWith("new:")||set.has(v))continue;set.add(v);let a=proof[Number(v.slice(4))];todo.push(a.base,...a.branches.map(b=>b.ref))}return proof.filter(a=>set.has(a.ref))}
 let out;
 try{let z=go(U,A,X,0);if(z.chosen){let chosen=st.pins.concat(z.chosen),u=0n;for(let j of chosen){ck(!(u&G.mask[j])&&st.bank.includes(j),"witness");u|=G.mask[j]}ck(u===bit(G.n)-1n,"full witness");out={status:"WITNESS",chosen}}
 else {ck(!(z.e&V),"root scope");out={status:"CORE",ref:z.ref,proof:extract(z.ref),...K.payment(G,st,z.e)}}}
 catch(e){if(e!==stop)throw e;out={status:"UNKNOWN"}}
 T.proofBytes=JSON.stringify(proof).length;T.retainedProofBytes=JSON.stringify(out.proof??[]).length;T.memoEntries=memo.size;return {...out,T}
}
// Independently replay the new generalized proof in original set incidence.
// Prior P must have been reconstructed from validated original row DAGs.
function verify(G,P,st,z){
 if(z.status==="UNKNOWN")return true;
 if(z.status==="WITNESS"){let rows=Array(G.n).fill(0);if(new Set(z.chosen).size!==z.chosen.length||!st.pins.every(j=>z.chosen.includes(j)))return false;for(let j of z.chosen){if(!st.bank.includes(j)||!G.C[j])return false;for(let r of G.C[j])rows[r]++}return rows.every(n=>n===1)}
 let D=new Map(),T={references:0,incidenceChecks:0,clauseElements:0};
 function lookup(r){T.references++;if(D.has(r))return D.get(r);let e=P.D.get(r);ck(typeof e==="bigint","missing proof ref");return new Set(ids(e))}
 for(let a of z.proof){ck(!D.has(a.ref)&&!P.D.has(a.ref),"duplicate proof");let base=lookup(a.base),e=new Set(base),seen=new Set();for(let b of a.branches){let h=lookup(b.ref),j=b.j;ck(base.has(j)&&e.has(j)&&!seen.has(j)&&!h.has(j),"independent pivot");seen.add(j);e.delete(j);for(let k of h){T.incidenceChecks++;if(!G.C[k].some(r=>G.C[j].includes(r)))e.add(k)}}T.clauseElements+=e.size;D.set(a.ref,e)}
 let e=lookup(z.ref),{V}=G.carrier(st);ck(e.size===z.exterior.length&&new Set(z.exterior).size===e.size&&z.exterior.every(j=>e.has(j))&&[...e].every(j=>!(V&bit(j))),"independent original refusal");
 return T
}
function actual(cap=6000000){
 const G=require("./check_pnp_bidi_partition_synthesis_20261214.js"),ret=require("./receipts/pnp_collective_retained_escape_20261214.json").results,prior=require("./receipts/pnp_bidi_signed_original_core_20261214.json").results,ledger=require("./receipts/pnp_bidi_positive_boundary_remote_replay_20261214.json").results,open=require("./receipts/pnp_bidi_proof_directed_remote_replay_20261214.json").remote,sources=[];
 G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});
 return sources.map(({n,C,seed})=>{let row=ledger.find(x=>x.seed===seed),states=K.statesFor(seed,ret,prior),g=K.geometry(n,C),p=K.compile(g,row.packs.map(a=>({path:a.path,pack:require("./"+a.path.replace(/^scripts\//,""))})),states),target=open.find(a=>a.seed===seed),results=[];
  // Largest bank first within identical pins; any completed global proof
  // becomes a checked reusable demand for subsequent states.
  let ordered=states.filter(s=>target.remaining.includes(s.index)).sort((a,b)=>b.bank.length-a.bank.length||a.index-b.index);
  for(let st of ordered){let z=producer(g,p,st,cap);let check=verify(g,p,st,z);ck(check,"independent check");results.push({index:st.index,...z,check});
   if(z.status==="CORE"){let rename=r=>r.startsWith("new:")?"query:"+st.index+":"+r:r;
    for(let a of z.proof){let e=K.discharge(g,p.D.get(rename(a.base)),a.branches.map(b=>({j:b.j,ref:rename(b.ref)})),r=>p.D.get(r));p.D.set(rename(a.ref),e)}
    let ref=rename(z.ref),e=p.D.get(ref);ck(typeof e==="bigint","retain root");p.unique.push({e,ref})}
  }return {seed,results}})
}
module.exports={setup,producer,verify,actual};if(require.main===module)console.log(JSON.stringify(actual(Number(process.argv[2]??6000000))));
