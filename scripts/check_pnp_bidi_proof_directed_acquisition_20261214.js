'use strict';
// Johl Brown / DASHI; ChatGPT-assisted. Reuses the committed positive row-branch
// calculus and original signed transport. Generalized positive-clause discharge
// is classical propositional resolution with original incidence conflicts.
// This is a finite proof-reuse receiver, not a uniform polynomial C1 producer.
const ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j);
function ids(x){let a=[];for(;x;x&=x-1n)a.push((x&-x).toString(2).length-1);return a}
function pop(x){let k=0;for(;x;x&=x-1n)k++;return k}
function geometry(n,C){
 let m=C.length,post=Array(n).fill(0n),all=bit(m)-1n,full=bit(n)-1n;
 let mask=C.map((a,j)=>{ck(a.length===3&&new Set(a).size===3,"triple");return a.reduce((v,r)=>{ck(Number.isInteger(r)&&r>=0&&r<n,"row");post[r]|=bit(j);return v|bit(r)},0n)});
 let conf=C.map(a=>a.reduce((v,r)=>v|post[r],0n));
 function columns(a){let x=0n;for(let j of a){ck(Number.isInteger(j)&&j>=0&&j<m&&!(x&bit(j)),"column IDs");x|=bit(j)}return x}
 function carrier(st){let X=columns(st.pins),B=columns(st.bank),F=0n,U=full;ck(!(X&~B),"pins in bank");for(let j of st.pins){ck((mask[j]&U)===mask[j],"disjoint pins");U^=mask[j];F|=conf[j]}return {X,B,F,U,A:B&~F,V:X|(B&~F)}}
 return {n,m,C,post,mask,conf,all,columns,carrier};
}
function discharge(G,base,branches,lookup){
 let E=base,seen=0n;for(let b of branches){let j=b.j,h=bit(j),d=lookup(b.ref);
 ck(Number.isInteger(j)&&j>=0&&j<G.m&&typeof d==="bigint"&&(base&h)&&(E&h)&&!(seen&h)&&!(d&h),"positive discharge");
 seen|=h;E=(E&~h)|(d&~G.conf[j]);}return E
}
function compile(G,packs,states=[]){
 let D=new Map(),unique=new Map(),roots=0,nodes=0,st=new Map(states.map(s=>[s.index,s]));
 function add(e,ref){D.set(ref,e);if(!unique.has(e))unique.set(e,{e,ref})}
 for(let r=0;r<G.n;r++)add(G.post[r],"row:"+r);
 for(let {path,pack} of packs){
  ck(pack.format==="row-branch-positive-v1","format");
  for(let i=0;i<pack.nodes.length;i++){
   let a=pack.nodes[i];ck(Array.isArray(a)&&a.length%2===1&&Number.isInteger(a[0])&&a[0]>=0&&a[0]<G.n,"row proof");
   let branches=[];for(let k=1;k<a.length;k+=2){ck(Number.isInteger(a[k+1])&&a[k+1]>=0&&a[k+1]<i,"ancestor reference");branches.push({j:a[k],ref:path+":"+a[k+1]})}
   add(discharge(G,G.post[a[0]],branches,r=>D.get(r)),path+":"+i);nodes++;
  }
  for(let z of pack.roots){
   let E=D.get(path+":"+z.proofId);ck(E===G.columns(z.exterior),"root clause");
   if(states.length){let s=st.get(z.index);ck(s,"root state");let {X,B,V}=G.carrier(s),p=G.columns(z.plus),q=G.columns(z.minus);
    ck(!(p&~X)&&!(q&B)&&!(E&V),"old root scope");for(let j of ids(E))ck((q&bit(j))||((G.conf[j]&~bit(j))&p),"old signed transport")}
   roots++;
  }
 }
 return {D,unique:[...unique.values()],roots,nodes};
}
// For every candidate original column, transpose the state incidence. A proof
// covers the union of the states in which one of its original payments is live.
function batch(G,K,states){
 let sig=Array(G.m).fill(0n),V=states.map(s=>G.carrier(s).V),all=bit(states.length)-1n,ans=Array(states.length).fill(null),T={signatureIncidences:0,clauseIncidences:0,blockedPairs:0};
 V.forEach((v,i)=>{for(let j of ids(v)){sig[j]|=bit(i);T.signatureIncidences++}});
 for(let z of K.unique){let covered=0n;for(let j of ids(z.e)){T.clauseIncidences++;covered|=sig[j];if(covered===all)break}let missing=all&~covered;if(!missing)continue;let w=pop(z.e);
  for(let i of ids(missing)){T.blockedPairs++;if(!ans[i]||w<ans[i].width)ans[i]={ref:z.ref,width:w}}
 }return {ans,T};
}
function joint(G,K,st,cap=1000000){
 const {X,V,A}=G.carrier(st),local=new Map(),proof=[],excluded=new Map(),T={projectionChecks:0,conflictIntersections:0,killWrites:0,domainChecks:0,discharges:0,rounds:0,work:0};
 const stop=Symbol();function pay(k=1){if(T.work+k>cap)throw stop;T.work+=k}
 const lookup=r=>local.has(r)?local.get(r):K.D.get(r);
 function insert(M,d,e,ref){let z=M.get(d);if(!z||pop(e)<pop(z.e))M.set(d,{d,e,ref})}
 function out(ref){return {status:ref===null?"UNKNOWN":"CORE",ref,proof,T,excluded:[...excluded]}}
 try{
  let M=new Map();for(let z of K.unique){pay();T.projectionChecks++;if(z.e&X)continue;let d=z.e&A;if(!d)return out(z.ref);insert(M,d,z.e,z.ref)}
  while(true){T.rounds++;let kill=Array(G.m).fill(null),killMask=0n;
   for(let z of M.values()){
    let h=G.all;for(let j of ids(z.d)){pay();T.conflictIntersections++;h&=G.conf[j]&~bit(j);if(!h)break}
    for(let j of ids(h&A)){pay();T.killWrites++;if(kill[j]===null){kill[j]=z.ref;killMask|=bit(j)}}
   }
   for(let j of ids(killMask))if(!excluded.has(j))excluded.set(j,kill[j]);if(!killMask)return out(null);let next=new Map(),changed=false;
   for(let z of M.values()){
    pay();T.domainChecks++;let branches=ids(z.d&killMask).map(j=>({j,ref:kill[j]}));
    if(!branches.length){insert(next,z.d,z.e,z.ref);continue}
    changed=true;pay(branches.length);let e=discharge(G,z.e,branches,lookup),ref="local:"+proof.length;
    let d=e&A,removed=G.columns(branches.map(b=>b.j));ck(!(e&X)&&d===(z.d&~removed),"strict projected discharge");
    local.set(ref,e);proof.push({ref,base:z.ref,branches});T.discharges+=branches.length;
    if(!d)return out(ref);insert(next,d,e,ref)
   }
   if(!changed)return out(null);M=next;
  }
 }catch(e){if(e===stop)return out(null);throw e}
}
function verifyJoint(G,K,z){
 let D=new Map();const lookup=r=>D.has(r)?D.get(r):K.D.get(r);
 for(let a of z.proof){ck(a.ref==="local:"+D.size,"local order");D.set(a.ref,discharge(G,lookup(a.base),a.branches,lookup))}
 return z.ref===null?null:lookup(z.ref)
}
function payment(G,st,e){
 let {X,B,F,V}=G.carrier(st);ck(typeof e==="bigint"&&!(e&V),"blocked original demand");
 let p=0n,q=0n;for(let j of ids(e)){let h=G.conf[j]&X;if(h)p|=h&-h;else{ck(!(B&bit(j)),"omitted original payment");q|=bit(j)}}
 let compatible=e&~F;ck(!(compatible&B),"strict bank growth");
 return {exterior:ids(e),plus:ids(p),minus:ids(q),compatibleAdmissions:ids(compatible),fixedPinsImpossible:compatible===0n,nextBank:ids(B|compatible)};
}
function statesFor(seed,ret,prior){
 let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],states=[],index=0;
 for(let a of prior.find(x=>x.seed===seed).attempts){let P=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.push({index,pins:P.slice(),bank:[...B]});for(let x of h.actions){if(x.kind==="release")P=P.filter(j=>j!==x.j);else B.add(x.j)}index++}}
 return states
}
function runSource(n,C,row,packs,states,cap){
 let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===row.fingerprint,"source fingerprint");
 let G=geometry(n,C),K=compile(G,packs,states),remaining=row.remaining.map(i=>{let s=states.find(x=>x.index===i);ck(s,"remaining index");return s}),b=batch(G,K,remaining),results=[];
 for(let i=0;i<remaining.length;i++){let st=remaining[i],z=b.ans[i],a=z?{status:"CORE",ref:z.ref,proof:[],T:{work:0}}:joint(G,K,st,cap);
  let e=verifyJoint(G,K,a);if(a.status==="CORE"){ck(typeof e==="bigint","proved root");let p=payment(G,st,e);results.push({index:st.index,mode:z?"ancestor":"joint",...a,...p})}
  else results.push({index:st.index,mode:"joint",status:"UNKNOWN",T:a.T})
 }
 return {seed:row.seed,fingerprint:hash,nodes:K.nodes,roots:K.roots,unique:K.unique.length,batch:b.T,results}
}
function actual(cap=1000000){
 const G=require("./check_pnp_bidi_partition_synthesis_20261214.js"),ret=require("./receipts/pnp_collective_retained_escape_20261214.json").results,prior=require("./receipts/pnp_bidi_signed_original_core_20261214.json").results,ledger=require("./receipts/pnp_bidi_positive_boundary_remote_replay_20261214.json").results,sources=[];
 G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});
 return sources.map(({n,C,seed})=>{let row=ledger.find(x=>x.seed===seed);return runSource(n,C,row,row.packs.map(p=>({path:p.path,pack:require("./"+p.path.replace(/^scripts\//,""))})),statesFor(seed,ret,prior),cap)})
}
module.exports={discharge,geometry,compile,batch,joint,verifyJoint,payment,statesFor,runSource,actual};
if(require.main===module)console.log(JSON.stringify(actual(Number(process.argv[2]??1000000))));
