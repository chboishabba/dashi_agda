// Section65: actual tape-block hyperfabric, canonical Viola transcript and BIDI replay.
function campaign(kernelOnly){
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const A=-1,R=-2,blank=2;
const groups=(T,b)=>seq(Math.floor(T/b)).map(i=>seq(b).map(j=>i*b+j));
const canonical=(counts,T,b)=>groups(T,b).map(g=>g.reduce((a,c)=>counts[c]<counts[a]?c:a));
const block=(cuts,h)=>cuts.filter(c=>h>c).length;
function transition(M,q,v,x,p,N){let reads=M.read(q),symbol=reads?(p<N?(typeof x==="function"?x(p):x>>p&1):2):2;ck([0,1,2].includes(symbol),"input symbol");let [r,w,d]=M.step(q,v,symbol);ck(Number.isInteger(r)&&[0,1,2].includes(w)&&[-1,0,1].includes(d),"invalid transition");return [r,w,d,p+ +(reads&&p<N)]}
function run(M,x,N,T){
 let v=Array(T+1).fill(blank),counts=Array(T).fill(0),rows=[[0,0,0,0]],q=0,h=0,p=0,t=0;
 while(t<T&&q>=0){let [r,w,d,p1]=transition(M,q,v[h],x,p,N);v[h]=w;let j=Math.max(0,h+d);ck(j<=T,"space");if(j!==h)counts[Math.min(h,j)]++;h=j;q=r;p=p1;rows.push([++t,h,p,q])}
 return {rows,counts,accept:q===A};
}
function encode(run,T,b,override){let cuts=override??canonical(run.counts,T,b),rows=run.rows;let cross=rows.slice(1).filter((z,i)=>block(cuts,z[1])!==block(cuts,rows[i][1]));return {cuts,cross,end:rows.at(-1)}}
function prepare(alpha,N,T,b){
 let {cuts,cross,end}=alpha;if(!Array.isArray(cuts)||!Array.isArray(cross)||!Array.isArray(end))return null;
 let gs=groups(T,b);if(cuts.length!==gs.length||!cuts.every((c,i)=>gs[i].includes(c)))return null;
 if(cross.length>Math.floor(T/b))return null;
 const valid=z=>Array.isArray(z)&&z.length===4&&z.every(Number.isInteger)&&z[0]>=0&&z[0]<=T&&z[1]>=0&&z[1]<=T&&z[2]>=0&&z[2]<=N&&z[3]>=R;
 if(![...cross,end].every(valid))return null;
 if(!(end[3]<0||end[0]===T))return null;
 let marks=[[0,0,0,0],...cross,end],segments=[],bounds=[-1,...cuts,T],boundaryCounts=new Map(cuts.map(c=>[c,0]));
 for(let i=0;i<marks.length-1;i++){
  let u=marks[i],v=marks[i+1],last=i===marks.length-2,j=block(cuts,u[1]),k=block(cuts,v[1]);
  if(u[0]>v[0]||u[2]>v[2]||(!last&&(u[0]===v[0]||Math.abs(j-k)!==1||v[1]!== (k>j?bounds[j+1]+1:bounds[j])))||(last&&j!==k))return null;
  if(!last){let c=cuts[Math.min(j,k)];boundaryCounts.set(c,boundaryCounts.get(c)+1)}
  segments.push({u,v,last,j});
 }
 return {segments,bounds,boundaryCounts,gs};
}
function local(M,x,N,T,alpha,P,j){
 let lo=P.bounds[j]+1,hi=P.bounds[j+1],tape=Array(hi-lo+1).fill(blank),counts=new Map(),events=[],reads=[];
 for(let {u,v,last,j:k} of P.segments){if(k!==j)continue;
  let [t,h,p,q]=u;
  while(t<v[0]){
   if(q<0||h<lo||h>hi)return null;
   const old=p;let [r,w,d,p1]=transition(M,q,tape[h-lo],x,p,N);tape[h-lo]=w;
   if(p1>v[2])return null;
   if(p1>old)reads.push(old);
   let z=Math.max(0,h+d);if(z>T)return null;
   if(z!==h){let c=Math.min(z,h);counts.set(c,(counts.get(c)||0)+1)}
   events.push(t);t++;h=z;p=p1;q=r;
   if(h<lo||h>hi){if(last||t!==v[0])return null}
  }
  if(!eq([t,h,p,q],v))return null;
  if(last?(h<lo||h>hi):(h>=lo&&h<=hi))return null;
 }
 // Every internal boundary belongs to exactly one block. Chosen boundary
 // count is fixed by alpha, not inferred from a different input's run.
 for(let i=0;i<P.gs.length;i++)for(let c of P.gs[i]){
  if(c<lo||c>=hi)continue;
  const k=alpha.cuts[i],n=counts.get(c)||0,m=P.boundaryCounts.get(k);
  if(n<m||(n===m&&c<k))return null;
 }
 return {events,reads,counts};
}
function verify(M,x,N,T,b,alpha){
 let P=prepare(alpha,N,T,b);if(!P)return null;let parts=seq(P.bounds.length-1).map(j=>local(M,x,N,T,alpha,P,j));
 if(parts.some(p=>!p))return null;
 let E=parts.flatMap(p=>p.events).sort((a,b)=>a-b),I=parts.flatMap(p=>p.reads).sort((a,b)=>a-b);
 ck(eq(E,seq(alpha.end[0]))&&eq(I,seq(alpha.end[2])),"same-run single ownership");
 return {accept:alpha.end[3]===A,events:E.length,reads:I.length,parts};
}
function fixtures(N){
 const m=N/2;
 let F=[
 {name:"parity scan",read:q=>true,step:(q,v,x)=>x===2?[q===0?A:R,v,0]:[q^x,x,1]},
 {name:"reverse equality",read:q=>true,step:(q,v,x)=>q<m?[q+1,x,q===m-1?0:1]:x!==v?[R,v,0]:[q===N-1?A:q+1,v,-1]},
 {name:"two-phase delayed input",read:q=>q%2===0,step:(q,v,x)=>q===2*N?[A,v,0]:q%2===0?[q+1,x,1]:[q+1,v,-1]},
 {name:"early exit",read:q=>true,step:(q,v,x)=>x===2?[A,v,0]:x===1?[R,v,0]:[q,0,1]},
 {name:"constant accept, no input",read:q=>false,step:(q,v,x)=>[A,v,0]},
 {name:"nonreading timeout",read:q=>false,step:(q,v,x)=>[0,v,q===0?1:0]}
 ];
 let z=710129+N;let rng=k=>{z=(Math.imul(z,1664525)+1013904223)>>>0;return (z>>>8)%k};
 for(let k=0;k<8;k++){let Q=5,read=seq(Q).map(()=>!!rng(2)),D=seq(Q).map(()=>seq(3).map(()=>seq(3).map(()=>[rng(9)-2,rng(3),rng(3)-1]).map(([r,w,d])=>[r>=Q?A:r,w,d])));F.push({name:"finite table "+k,read:q=>read[q],step:(q,v,x)=>D[q][v][x]})}
 return F;
}
function small(N){let f=new Set([0,(1<<N)-1]);for(let i=0;(1<<i)<N;i++)f.add(seq(N).reduce((v,x)=>v|((x>>i&1)<<x),0));return f}
if(kernelOnly)return {run,encode,verify,prepare,local};
let S={machines:0,originalRuns:0,actualEvents:0,alphaCandidates:0,componentComparisons:0,positiveReplays:0,ownedEvents:0,ownedInputBits:0,productChecks:0,signedPartitionChecks:0,negativeControls:0,zeroIntervals:0,nontrivialCrossings:0,canonicalCuts:0,spliceChecks:0,acceptedOutsideSupport:0,strictSpliceFibres:0,capacityViolationFibres:0,accepted:0,rejected:0,rows:[]};
for(const N of [4,6,8]){let T=36,U=2**N,L=small(N);for(const M of fixtures(N)){let runs=seq(U).map(x=>run(M,x,N,T));S.machines++;S.originalRuns+=U;S.actualEvents+=runs.reduce((v,r)=>v+r.rows.length-1,0);
 for(const b of [3,6,9]){let map=new Map();for(const r of runs){let a=encode(r,T,b);map.set(JSON.stringify(a),a);ck(a.cross.length*b<=T,"average crossing capacity");S.canonicalCuts+=a.cuts.length}
 let as=[...map.values()],hits=Array(U).fill(0),accepted=Array(U).fill(0),signed=0,abs=0,allSigned=0;
 for(const alpha of as){S.alphaCandidates++;let P=prepare(alpha,N,T,b);ck(P,"actual alpha invalid");let factorSets=seq(P.bounds.length-1).map(()=>new Set()),coords=seq(P.bounds.length-1).map(()=>[]);
 for(const {u,v,j} of P.segments){if(u[2]===v[2])S.zeroIntervals++;for(let p=u[2];p<v[2];p++)coords[j].push(p)}
 if(alpha.cross.length)S.nontrivialCrossings++;
 let cnt=0,low=0,lowRows=[];
 for(let x=0;x<U;x++){
  let expected=eq(encode(runs[x],T,b),alpha),r=verify(M,x,N,T,b,alpha);ck(Boolean(r)===expected,"actual block replay mismatch");S.componentComparisons++;
  for(let j=0;j<coords.length;j++)if(local(M,x,N,T,alpha,P,j)){factorSets[j].add(coords[j].reduce((v,p,k)=>v|((x>>p&1)<<k),0))}
  if(r){hits[x]++;accepted[x]+=+r.accept;cnt++;low+=+L.has(x);if(L.has(x))lowRows.push(x);S.positiveReplays++;S.ownedEvents+=r.events;S.ownedInputBits+=r.reads}
 }
 let product=factorSets.reduce((v,z)=>v*z.size,1)*2**(N-alpha.end[2]);ck(product===cnt,"rectangle product");S.productChecks++;
 // On the exact low-support intersection, form the rectangular closure by
 // taking each block's projection independently. Include unread suffix as
 // an independent unconstrained factor of the original computation.
 if(lowRows.length){
   let owned=[...coords,seq(N-alpha.end[2]).map(k=>k+alpha.end[2])];
   let projections=owned.map(C=>new Set(lowRows.map(x=>C.reduce((v,p,k)=>v|((x>>p&1)<<k),0))));
   let closure=projections.reduce((v,z)=>v*z.size,1),count=0,high=0;
   for(let x=0;x<U;x++){
     if(!owned.every((C,j)=>projections[j].has(C.reduce((v,p,k)=>v|((x>>p&1)<<k),0))))continue;
     count++;ck(verify(M,x,N,T,b,alpha),"spliced actual input invalid");S.spliceChecks++;
     if(!L.has(x)){high++;if(alpha.end[3]===A)S.acceptedOutsideSupport++}
   }
   ck(count===closure&&high===closure-lowRows.length,"rectangular closure cardinality");
   if(closure>lowRows.length)S.strictSpliceFibres++;
   if(closure>L.size&&alpha.end[3]===A)S.capacityViolationFibres++;
 }
 let d=U*low-L.size*cnt;allSigned+=d;if(alpha.end[3]===A){signed+=d;abs+=Math.abs(d)}
 let bad={...alpha,end:[...alpha.end]};bad.end[3]=bad.end[3]===A?R:A;
 // If this label is another genuine alpha it can be valid for a different x,
 // but it must never verify for the original x.
 let witness=runs.findIndex(r=>eq(encode(r,T,b),alpha));ck(witness>=0&&!verify(M,witness,N,T,b,bad),"altered terminal accepted");S.negativeControls++;
 let bad2={...alpha,end:[...alpha.end]};bad2.end[2]=N+1;ck(!verify(M,witness,N,T,b,bad2),"bad cursor");S.negativeControls++;
 if(alpha.cross.length){let bad3={...alpha,cross:alpha.cross.map(z=>[...z])};bad3.cross[0][3]=bad3.cross[0][3]===A?R:A;ck(!verify(M,witness,N,T,b,bad3),"changed crossing state");S.negativeControls++}
 }
 for(let x=0;x<U;x++){ck(hits[x]===1&&accepted[x]===+runs[x].accept,"canonical disjoint sum");}
 let u=runs.filter(r=>r.accept).length,l=[...L].filter(x=>runs[x].accept).length;
 ck(allSigned===0&&signed===U*l-L.size*u&&Math.abs(signed)<=abs,"signed telescoping");S.signedPartitionChecks++;
 S.accepted+=u;S.rejected+=U-u;S.rows.push({N,b,machine:M.name,components:as.length,accepted:u,localSize:L.size,signedNumerator:signed,triangleNumerator:abs});
 }
}}
return {status:"PASS",scope:"bounded normalized one-way consume/no-read input, one semi-infinite work tape, finite fixtures; observed alpha inventory plus exact verifier; not asymptotic enumeration or universal lower bound",...S}
}
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
module.exports=campaign;
