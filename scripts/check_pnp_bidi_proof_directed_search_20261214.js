'use strict';
// Johl Brown / DASHI; ChatGPT-assisted. Original proof-directed search.
// Generalized positive discharge lifts the refusal of a safely contracted
// bank back to the initial bank. Never infer refusal from a cutoff.
const K=require("./check_pnp_bidi_proof_directed_acquisition_20261214.js");
const S=require("./check_pnp_bidi_positive_boundary_memo_20261214.js");
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j);
function ids(x){let a=[];for(;x;x&=x-1n)a.push((x&-x).toString(2).length-1);return a}
function localClosure(G,P,proof){
 let D=new Map();let lookup=r=>D.has(r)?D.get(r):P.D.get(r);
 for(let a of proof){ck(!D.has(a.ref),"local identity");D.set(a.ref,K.discharge(G,lookup(a.base),a.branches,lookup))}
 return {D,lookup}
}
function ancestors(proof,branches){
 let M=new Map(proof.map(a=>[a.ref,a])),seen=new Set(),stack=branches.map(b=>b.ref);
 while(stack.length){let r=stack.pop(),a=M.get(r);if(!a||seen.has(r))continue;seen.add(r);stack.push(a.base,...a.branches.map(b=>b.ref))}
 return proof.filter(a=>seen.has(a.ref))
}
// Independent set replay for the generalized positive proof, without trusting
// stored bit masks or the producer's conflict masks.
function verifyLift(G,P,st,record){
 let D=new Map(),lookup=r=>{if(D.has(r))return D.get(r);let e=P.D.get(r);ck(typeof e==="bigint","missing original proof reference");return new Set(ids(e))};
 function step(base,branches){
  let e=new Set(base),seen=new Set();
  for(let b of branches){let j=b.j,h=lookup(b.ref);ck(base.has(j)&&e.has(j)&&!seen.has(j)&&!h.has(j),"independent pivot");seen.add(j);e.delete(j);
   for(let k of h)if(!G.C[k].some(r=>G.C[j].includes(r)))e.add(k)}
  return e
 }
 for(let a of record.local){ck(!D.has(a.ref),"local duplicate");D.set(a.ref,step(lookup(a.base),a.branches))}
 ck(S.verifyCompact(G.n,G.C,record.searchPack,[{index:st.index,pins:st.pins,bank:record.contractedBank}]),"independent search pack");
 let e=step(new Set(record.searchPack.roots[0].exterior),record.lift);
 let {V}=G.carrier(st);ck([...e].every(j=>!(V&bit(j))),"lifted original refusal");
 ck(e.size===record.exterior.length&&record.exterior.every(j=>e.has(j)),"lifted mask");
 return true
}
function run(n,C,row,packs,states,old,cap=500000){
 let G=K.geometry(n,C),P=K.compile(G,packs,states),ses=S.session(n,C,25000000,{compact:true,global:true,rowMemo:true,backjumpMemo:true,memo:false}),results=[];
 for(let r of old.results){
  let st=states.find(s=>s.index===r.index);ck(st,"query");
  if(r.status==="CORE"){
   if(r.fixedPinsImpossible){results.push({index:r.index,status:"FIXED_PINS_IMPOSSIBLE",mode:"prior",plus:r.plus});continue}
   let next=r.nextBank;ck(next.length>st.bank.length&&st.bank.every(j=>next.includes(j)),"monotone payment");
   let z=ses.solve(st.pins,next,cap);
   let a={index:r.index,mode:"monotone",status:z.status,admissions:r.compatibleAdmissions,work:z.work};
   if(z.status==="CORE"){ck(S.verifyCore(n,C,st.pins,next,z,ses.proof),"reopened original core");let root={...z,index:st.index};a.searchPack=S.compactRoots(S.exportRoots(ses.proof,[root]));ck(S.verifyCompact(n,C,a.searchPack,[{...st,bank:next}]),"reopened pack");a.nextPayment=K.payment(G,{...st,bank:next},G.columns(z.exterior))}
   if(z.status==="WITNESS")a.chosen=z.chosen;
   results.push(a);continue
  }
  const joint=K.joint(G,P,st,1000000),{V,X}=G.carrier(st),ex=new Map(joint.excluded),local=localClosure(G,P,joint.proof);
  ck(joint.status==="UNKNOWN","unexpected joint result");
  for(let [j,ref] of ex){let e=local.lookup(ref);ck(typeof e==="bigint"&&!(e&X)&&!(e&V&~G.conf[j])&&!(e&bit(j)),"certified excluded payment")}
  const bank=st.bank.filter(j=>!ex.has(j)),z=ses.solve(st.pins,bank,cap),a={index:r.index,mode:"contracted",status:z.status,work:z.work,jointWork:joint.T.work,excluded:ex.size};
  if(z.status==="CORE"){
   let E=G.columns(z.exterior),lift=ids(E&V).map(j=>{ck(ex.has(j),"unexplained original payment");return {j,ref:ex.get(j)}});
   let e=K.discharge(G,E,lift,local.lookup),p=K.payment(G,st,e);Object.assign(a,p,{contractedBank:bank,lift,local:ancestors(joint.proof,lift),searchPack:S.compactRoots(S.exportRoots(ses.proof,[{...z,index:st.index}]))});
   ck(verifyLift(G,P,st,a),"independent lifted root");
  }
  if(z.status==="WITNESS"){a.chosen=z.chosen;ck(z.chosen.every(j=>st.bank.includes(j))&&st.pins.every(j=>z.chosen.includes(j)),"original witness")}
  results.push(a)
 }
 ck(ses.verify(),"session proof replay");
 return {seed:row.seed,results,stats:ses.stats()}
}
function actual(){
 const G=require("./check_pnp_bidi_partition_synthesis_20261214.js"),ret=require("./receipts/pnp_collective_retained_escape_20261214.json").results,prior=require("./receipts/pnp_bidi_signed_original_core_20261214.json").results,ledger=require("./receipts/pnp_bidi_positive_boundary_remote_replay_20261214.json").results,old=require("./receipts/pnp_bidi_proof_directed_acquisition_20261214.json").results,sources=[];
 G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});
 return sources.map(({n,C,seed})=>{let row=ledger.find(x=>x.seed===seed);return run(n,C,row,row.packs.map(p=>({path:p.path,pack:require("./"+p.path.replace(/^scripts\//,""))})),K.statesFor(seed,ret,prior),old.find(x=>x.seed===seed))})
}
module.exports={run,actual,verifyLift};if(require.main===module)console.log(JSON.stringify(actual()));
