// Section107: mixed low-circuit donor closure on actual canonical tape ownership.
// Exact finite controls, not a universal hitting/time claim.
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m)};
function close(tape,M,N,T,b,E){
 const G=new Map(),accepted=new Set();
 for(let x of E){let r=tape.run(M,x,N,T);if(!r.accept)continue;accepted.add(x);
  let a=tape.encode(r,T,b),key=JSON.stringify(a);if(!G.has(key))G.set(key,{a,words:[]});G.get(key).words.push(x)}
 let out=new Set(),rows=[];
 for(let {a,words} of G.values()){
  let P=tape.prepare(a,N,T,b);ck(P,"actual alpha");
  let owned=seq(P.bounds.length).map(()=>[]);
  for(let {u,v,j} of P.segments)for(let p=u[2];p<v[2];p++)owned[j].push(p);
  for(let p=a.end[2];p<N;p++)owned.at(-1).push(p);
  ck(owned.flat().sort((a,b)=>a-b).every((p,i)=>p===i)&&owned.flat().length===N,"partition");
  let projections=owned.map(I=>new Set(words.map(x=>I.reduce((z,i)=>z|(x&(1<<i)),0))));
  let product=projections.reduce((z,S)=>z*BigInt(S.size),1n),W=[0];
  for(let S of projections)W=W.flatMap(x=>[...S].map(y=>x|y));
  ck(BigInt(W.length)===product,"product");
  for(let x of W){ck(!out.has(x),"disjoint canonical keys");
   let r=tape.run(M,x,N,T);ck(r.accept&&JSON.stringify(tape.encode(r,T,b))===JSON.stringify(a)&&tape.verify(M,x,N,T,b,a),"original replay");out.add(x)}
  rows.push({owned,words,product});
 }
 return {out,rows,accepted};
}
function trie(N,low){
 // Length-specific finite control, not a uniform fixed-state family.
 let base=1<<N;return {read:()=>true,step(q,v,x){
   if(q>=base)return [x===2&&low.has(q-base)?-1:-2,v,0];
   if(x===2)return [-2,v,0];
   let p=Math.floor(Math.log2(q||1)),k=q||1;
   if(q===0){p=0;k=1}
   let j=k-(1<<p),next=(1<<(p+1))+j+(x<<p);
   return [next,v,0]
 }}
}
function mapWords(N,labels,k){return seq(2**k).map(a=>labels.reduce((x,l,i)=>x|((a>>l&1)<<i),0))}
function campaign(tape,enumerator){
 let cohorts=0,donorReplays=0,mixedReplays=0,mixedOnly=0,high=0,mixedHigh=0,coverChecks=0,coverNontrivial=0,correctControls=0,strict=0,controlRows=[];
 const all={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,v,1]};
 const copy={read:()=>true,step:(q,v,x)=>x===2?[-1,v,0]:[0,x,1]};
 const parity={read:()=>true,step:(q,v,x)=>x===2?[q?-2:-1,v,0]:[q^x,v,q?1:-1]};
 for(let n of [2,3])for(let s of [0,1,2]){
  let N=2**n,T=24,E=new Set(enumerator.tables(n,s).D.keys()),F=[...E];
  // Overlapping ensembles indexed by low family members, all share
  // zero and one; no new circuit membership assumed.
  let sets=F.map(x=>new Set([0,(1<<N)-1,x]));
  const M0=trie(N,E);
  for(let x=0;x<2**N;x++)ck(tape.run(M0,x,N,T).accept===E.has(x),"correct trie");
  for(let [name,M] of [["all",all],["copy",copy],["parity",parity],["exact-length-trie",M0]])for(let b of [2,3,4,6]){
   let joint=close(tape,M,N,T,b,E),separate=new Set();
   for(let A of sets){let z=close(tape,M,N,T,b,A);donorReplays+=z.out.size;for(let x of z.out)separate.add(x)}
   ck([...separate].every(x=>joint.out.has(x)),"monotone union");
   let extra=[...joint.out].filter(x=>!separate.has(x)),h=[...joint.out].filter(x=>!E.has(x)),eh=extra.filter(x=>!E.has(x));
   cohorts++;mixedReplays+=joint.out.size;mixedOnly+=extra.length;high+=h.length;mixedHigh+=eh.length;strict+=+(extra.length>0);
   if(name==="exact-length-trie"){ck(joint.out.size===E.size&&!h.length,"correct closure");correctControls++}
   if(n===3&&s===1&&b===2)controlRows.push({name,low:E.size,joint:joint.out.size,separate:separate.size,high:h.length,mixedHigh:eh.length});
   // Projection cover: each low-circuit label bit may occur in many
   // actual owners. Test finite Shearer product inequality per alpha.
   if(s>=1)for(let a=0;a<n;a++)for(let c=a+1;c<n;c++){
    let labels=seq(N).map(i=>((i>>a)&1)+2*((i>>c)&1)),P=mapWords(N,labels,4);
    ck(P.every(x=>E.has(x)),"B2 label embedding");
    let z=close(tape,M,N,T,b,new Set(P));
    for(let r of z.rows){let d=Math.min(...seq(4).map(j=>r.owned.filter(I=>I.some(i=>labels[i]===j)).length));
     ck(d>=1&&r.product>=BigInt(r.words.length)**BigInt(d),"Shearer cover");coverChecks++;coverNontrivial+=+(d>1&&r.words.length>1)}
   }
  }
 }
 ck(strict>0&&mixedHigh>0&&coverNontrivial>0,"mixed/cover controls");
 return {cohorts,donorReplays,mixedReplays,mixedOnly,high,mixedHigh,coverChecks,coverNontrivial,correctControls,strict,controlRows};
}
module.exports={campaign,close};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_mcsp_antichecker_reference_20261129.js")),null,2));
