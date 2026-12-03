// Selective expensive refreshes for exact B2 stream membership.
// Finite reference uses the existing complete function inventory.
// The asymptotic implementation enumerates codes, not a table inventory.
"use strict";
const ck=(v,m)=>{if(!v)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),bit=(x,i)=>x>>i&1;
function binom(n,k){if(k<0||k>n)return 0n;let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r}
function predictor(V,N,stats){
 const M=V.length,t=8*(Math.log2(N)+1)+1,h=(t+1)/2;
 ck(M>0&&Number.isInteger(t),"nonempty power two");
 let rare=[],counts=seq(N).map(j=>V.reduce((s,x)=>s+bit(x,j),0));
 for(let j=0;j<N;j++){
  let a=counts[j];if(4*a<=M)rare.push({j,b:1,r:a});
  else if(4*(M-a)<=M)rare.push({j,b:0,r:M-a})
 }
 const memo=new Map();
 function tail(r,k,need){
  if(need<=0)return BigInt(M)**BigInt(k);if(need>k)return 0n;
  let id=[r,k,need].join(":");if(memo.has(id))return memo.get(id);
  let z=0n;for(let a=need;a<=k;a++)z+=binom(k,a)*BigInt(r)**BigInt(a)*BigInt(M-r)**BigInt(k-a);
  memo.set(id,z);return z
 }
 let hits=rare.map(()=>0),sample=[];
 const objective=(hits,k)=>rare.reduce((s,z,i)=>s+tail(z.r,k,h-hits[i]),0n);
 let potential=objective(hits,t);
 ck(potential<BigInt(M)**BigInt(t),"initial bad event bound");
 for(let i=0;i<t;i++){
  let best=null,bestHits=null,bestX=null;
  for(let x of V){
   let y=hits.map((a,j)=>a+Number(bit(x,rare[j].j)===rare[j].b));
   let z=objective(y,t-i-1);stats.sampleProbes++;
   if(best===null||z<best){best=z;bestHits=y;bestX=x}
  }
  ck(best*BigInt(M)<=potential,"conditional expectation");
  potential=best;hits=bestHits;sample.push(bestX);stats.sampleSteps++;
 }
 ck(potential===0n,"no rare prediction");
 let word=seq(N).reduce((w,j)=>w|((sample.reduce((a,x)=>a+bit(x,j),0)>=h?1:0)<<j),0);
 for(let j=0;j<N;j++){let agree=V.filter(x=>bit(x,j)===bit(word,j)).length;ck(4*agree>M,"prediction not rare");stats.rareChecks++}
 return {sample,word}
}
function run(V,N,input,cache,stats,codeMap=null){
 let k=0,segments=[],current=V.slice(),start=0,changes=0,lastCount=current.length;
 const n=Math.log2(N);
 function predict(P,j){
  if(!P.codes)return bit(P.word,j); // synthetic finite negative control only
  let ones=0;
  for(let C of P.codes){
   let vals=[0,1,...seq(n).map(i=>bit(j,i))];
   for(let [op,a,b] of C.gates)vals.push(op>>(2*vals[a]+vals[b])&1);
   ones+=vals[C.out];stats.circuitEvals++;
  }
  return Number(2*ones>P.codes.length)
 }
 function filter(){
  // Reconstruct from compact phase receipts, not original input.
  return V.filter(x=>segments.every(z=>{
   for(let j=z.start;j<z.end;j++)if(bit(x,j)!==predict(z.P,j))return false;
   return z.miss===null||bit(x,z.end)===z.miss
  }))
 }
 function get(V){
  let key=V.join(',');if(!cache.has(key)){let P=predictor(V,N,stats);if(codeMap){let Q={codes:P.sample.map(x=>codeMap.get(x))};for(let j=0;j<N;j++)ck(predict(Q,j)===bit(P.word,j),'literal predictor circuit');P=Q}cache.set(key,P);stats.constructed++}
  return cache.get(key)
 }
 let P=get(current);stats.refreshes++;
 while(k<N){
  let b=bit(input,k);stats.predictions++;
  if(b===predict(P,k)){k++;continue}
  segments.push({start,end:k,P,miss:b});k++;
  let next=filter();ck(4*next.length<3*current.length||next.length===0,"strict fractional descent");
  ck(next.every(x=>current.includes(x)),"nested version space");changes++;stats.mistakes++;
  ck(4n**BigInt(changes)*BigInt(next.length)<=3n**BigInt(changes)*BigInt(V.length),"global descent");
  ck(next.every(x=>(x&((1<<k)-1))===(input&((1<<k)-1))),"prefix provenance");
  current=next;lastCount=current.length;
  if(!current.length){stats.earlyReject++;return {accept:false,changes,segments:segments.length}}
  if(k<N){P=get(current);stats.refreshes++;start=k}
 }
 if(start<N&&segments.at(-1)?.end!==N-1){segments.push({start,end:N,P,miss:null})}
 // Even if all predicted bits matched, final version space may be empty.
 let final=filter();stats.finalChecks++;
 ck(final.every(x=>x===input),"final original word");
 ck(final.length<=lastCount,"final narrowing");
 return {accept:final.length>0,changes,segments:segments.length}
}
function campaign(enumerator){
 let S={streams:0,accepted:0,rejected:0,predictions:0,mistakes:0,refreshes:0,constructed:0,sampleSteps:0,sampleProbes:0,rareChecks:0,earlyReject:0,finalChecks:0,finalReject:0,circuitEvals:0,rows:[]};
 for(let n of [1,2,3])for(let s of [0,1,2]){
  let N=2**n,codeMap=enumerator.tables(n,s).D,V=[...codeMap.keys()].sort((a,b)=>a-b),cache=new Map(),maxChanges=0,maxSegments=0,baseline=0,refresh=0;
  for(let x=0;x<2**N;x++){
   let p=S.refreshes+S.finalChecks,z=run(V,N,x,cache,S,codeMap);refresh+=S.refreshes+S.finalChecks-p;
   ck(z.accept===V.includes(x),"full B2 language");S.streams++;S.accepted+=+z.accept;S.rejected+=+!z.accept;maxChanges=Math.max(maxChanges,z.changes);maxSegments=Math.max(maxSegments,z.segments);
   baseline+=N;
  }
  S.rows.push({n,s,N,functions:V.length,maxChanges,maxSegments,refreshAndFinal:refresh,perBitUpper:baseline});
 }
 // Explicit final-check counterexample: {00,01,10} has majority 00;
 // {01,10,11} etc. use three-bit one-hot complement: majority 000 is absent.
 let v=[1,2,4],z=run(v,4,0,new Map([[v.join(','),{sample:v,word:0}]]),S); // N=4 input word 0000
 ck(!z.accept&&z.changes===0,"final consistency cannot be skipped");S.finalReject++;
 return S
}
module.exports={campaign,predictor,run};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mcsp_antichecker_reference_20261129.js")),null,2));
