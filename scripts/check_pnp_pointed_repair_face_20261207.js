"use strict";
// Johl Brown (JMD): pointed antipodal geometry; DASHI integration.
// Original repairCubeLedger is authoritative. Classical hypergeometric
// counting, Walsh characters and conditional expectation are prior art.
// This consumer does NOT acquire the endpoint or solve arbitrary SAT.
function pointedRepairFace(K){
 const ck=(b,m)=>{if(!b)throw Error(m)},bit=i=>1n<<BigInt(i);
 function choose(n,k,B){
  B.pay(1+n);
  if(k<0||k>n)return 0n;
  k=Math.min(k,n-k);let v=1n;
  for(let i=1;i<=k;i++){B.pay(1+n);v=v*BigInt(n-i+1)/BigInt(i)}
  return v;
 }
 function admit(n,F,x,y,masks,B){
  const L=K.repairCubeLedger(n,F,x,y,masks,B);
  ck(L.obstruction===null,"unsafe repair cube");
  const d=masks.length;
  B.pay(1+d+L.repair.reduce((s,r)=>s+1+r.axes.length,0));
  // Copy occurrence supports; no content deduplication and no mutable
  // externally supplied ledger. Consumer cannot change admitted axes.
  const supports=L.repair.map(r=>r.axes.slice());
  function face(trits,B){
   B.pay(1+d);ck(Array.isArray(trits)&&trits.length===d&&trits.every(t=>t===-1||t===0||t===1),"invalid ternary face");
   let m=trits.filter(t=>t===0).length;
   const rows=supports.map(R=>{
    let hit=false,neutral=[];
    for(let i of R){B.pay(1+d);if(trits[i]===1)hit=true;else if(trits[i]===0)neutral.push(i)}
    return {hit,neutral}
   });
   return {m,rows};
  }
  function evaluate(trits,k,B){
   let {m,rows}=face(trits,B);
   ck(k===null||Number.isSafeInteger(k)&&k>=0&&k<=m,"invalid completion cardinality");
   let den=k===null?(1n<<BigInt(m)):choose(m,k,B),num=0n,lo=0,hi=0;
   for(let {hit,neutral} of rows){
    let r=neutral.length;
    B.pay(1+m);
    let miss=hit?0n:k===null?(1n<<BigInt(m-r)):choose(m-r,k,B);
    num+=den-miss;
    lo+=Number(hit||(k!==null&&k>m-r));
    hi+=Number(hit||r>0&&(k===null||k>0));
   }
   // For fixed-cardinality slices lo/hi are sums of clausewise
   // bounds, not necessarily jointly attainable extrema.
   return {neutral:m,completions:den,numerator:num,denominator:den,lower:lo,upper:hi};
  }
  function walsh(trits,I,B){
   const {m,rows}=face(trits,B);B.pay(1+d+I.length*d);
   ck(Array.isArray(I)&&I.every((i,j)=>Number.isSafeInteger(i)&&i>=0&&i<d&&trits[i]===0&&(j===0||I[j-1]<i)),"invalid neutral Walsh subset");
   let den=1n<<BigInt(m),num=0n;
   for(let {hit,neutral} of rows){
    B.pay(1+m+I.length*(1+neutral.length));
    if(I.length===0)num+=hit?den:den-(1n<<BigInt(m-neutral.length));
    else if(!hit&&I.every(i=>neutral.includes(i)))num+=(I.length%2?1n:-1n)*(1n<<BigInt(m-neutral.length));
   }
   return {numerator:num,denominator:den};
  }
  function select(trits,k,B){
   let a=trits.slice(),before=evaluate(a,k,B),remaining=k;
   ck(k!==null,"fixed-cardinality synthesis required");
   for(let i=0;i<d;i++)if(a[i]===0){
    B.pay(1+d);let m=a.filter(t=>t===0).length;
    if(remaining===0){a[i]=-1;continue}
    if(remaining===m){a[i]=1;remaining--;continue}
    a[i]=-1;let no=evaluate(a,remaining,B);
    a[i]=1;let yes=evaluate(a,remaining-1,B);
    B.pay(1+d*d);
    if(yes.numerator*no.denominator>=no.numerator*yes.denominator)remaining--;
    else a[i]=-1;
   }
   ck(remaining===0,"cardinality debt");
   let after=evaluate(a,0,B);
   ck(after.numerator*before.denominator>=before.numerator,"conditional expectation regression");
   let vertex=x;
   for(let i=0;i<d;i++){B.pay(1+n);if(a[i]===1)vertex^=masks[i]}
   // Original source replay, including repeated occurrences.
   let gain=0;
   for(let c of F){B.pay(1+c.length*(n+1));let old=K.valid([c],x),now=K.valid([c],vertex);ck(!old||now,"retained clause broke");gain+=Number(!old&&now)}
   ck(BigInt(gain)===after.numerator,"original synthesis gain");
   return {trits:a,vertex,gain};
  }
  // Only the incidence of the chosen coordinate changes a row.
  // Histogram counts preserve every original occurrence. All operations
  // below are charged logical Work, not a certified bit-cost model.
  function selectIndexed(trits,k,B){
   let a=trits.slice(),{m,rows}=face(a,B);
   ck(Number.isSafeInteger(k)&&k>=0&&k<=m,"invalid completion cardinality");
   let before=evaluate(a,k,B),remaining=k;
   let counts=Array(d+1).fill(0),post=Array.from({length:d},()=>[]),live=rows.map(r=>!r.hit),sizes=rows.map(r=>r.neutral.length);
   B.pay(1+3*d+2*rows.length);
   rows.forEach((r,j)=>{B.pay();if(live[j]){counts[sizes[j]]++;for(let i of r.neutral){B.pay(1+d);post[i].push(j)}}});
   // Pascal column recurrence, exact for all n including n<k.
   function column(m,k){
    let out=Array(m+1).fill(0n);B.pay(1+m);
    if(k>m||k<0)return out;
    out[k]=1n;
    for(let j=k+1;j<=m;j++){B.pay(1+d);out[j]=out[j-1]*BigInt(j)/BigInt(j-k)}
    return out;
   }
   for(let i=0;i<d;i++)if(a[i]===0){
    B.pay(1+d);
    let selected=remaining===m;
    if(remaining>0&&remaining<m){
     let inc=Array(m+1).fill(0);B.pay(m+1);
     for(let j of post[i]){B.pay();if(live[j])inc[sizes[j]]++}
     let no=column(m-1,remaining),yes=column(m-1,remaining-1);
     let mn=0n,my=0n;
     for(let r=0;r<=m;r++){
      B.pay(1+d);
      ck(inc[r]<=counts[r],"incidence histogram");
      let outside=BigInt(counts[r]-inc[r]),inside=BigInt(inc[r]);
      if(r<m){mn+=outside*no[m-1-r];my+=outside*yes[m-1-r]}
      if(r>0)mn+=inside*no[m-r];
     }
     B.pay(1+d*d);selected=my*no[m-1]<=mn*yes[m-1];
    }
    a[i]=selected?1:-1;
    if(selected)remaining--;
    for(let j of post[i]){B.pay();if(live[j]){
     counts[sizes[j]]--;ck(sizes[j]>0,"neutral support debt");
     if(selected)live[j]=false;
     else{sizes[j]--;counts[sizes[j]]++}
    }}
    m--;
   }
   ck(remaining===0&&m===0,"indexed cardinality debt");
   let after=evaluate(a,0,B);ck(after.numerator*before.denominator>=before.numerator,"indexed expectation regression");
   let vertex=x;for(let i=0;i<d;i++){B.pay(1+n);if(a[i]===1)vertex^=masks[i]}
   let gain=0;for(let c of F){B.pay(1+c.length*(n+1));let old=K.valid([c],x),now=K.valid([c],vertex);ck(!old||now,"retained clause broke");gain+=Number(!old&&now)}
   ck(BigInt(gain)===after.numerator,"indexed original synthesis gain");
   return {trits:a,vertex,gain};
  }
  // Joint reference consumer: exact second coverage moment on a
  // fixed-cardinality face. Pair occurrences, including diagonal and
  // duplicates, by support union. No independence assumption.
  function moments(trits,k,B){
   let {m,rows}=face(trits,B);
   ck(Number.isSafeInteger(k)&&k>=0&&k<=m,"invalid moment cardinality");
   let den=choose(m,k,B),cache=new Map();
   function misses(r){B.pay();if(!cache.has(r))cache.set(r,choose(m-r,k,B));return cache.get(r)}
   let miss=rows.map(r=>r.hit?0n:misses(r.neutral.length)),first=0n,second=0n;
   for(let i=0;i<rows.length;i++){
    B.pay(1+d);first+=den-miss[i];
    for(let j=i;j<rows.length;j++){
     B.pay(1+d+rows[i].neutral.length+rows[j].neutral.length);
     let both=rows[i].hit||rows[j].hit?0n:misses(new Set([...rows[i].neutral,...rows[j].neutral]).size);
     second+=(i===j?1n:2n)*(den-miss[i]-miss[j]+both);
    }
   }
   ck(second*den>=first*first,"negative exact variance");
   return {denominator:den,first,second};
  }
  function selectSizeBiased(trits,k,B){
   let a=trits.slice(),start=moments(a,k,B),remaining=k;
   if(start.first===0n)return selectIndexed(trits,k,B);
   for(let i=0;i<d;i++)if(a[i]===0){
    B.pay(1+d);let m=a.filter(t=>t===0).length;
    if(remaining===0){a[i]=-1;continue}
    if(remaining===m){a[i]=1;remaining--;continue}
    a[i]=-1;let no=moments(a,remaining,B);
    a[i]=1;let yes=moments(a,remaining-1,B);
    B.pay(1+d*d);
    ck(no.first>0n||yes.first>0n,"lost positive gain");
    if(yes.first>0n&&(no.first===0n||yes.second*no.first>=no.second*yes.first))remaining--;
    else a[i]=-1;
   }
   ck(remaining===0,"moment cardinality debt");
   let after=selectIndexed(a,0,B);
   ck(BigInt(after.gain)*start.first>=start.second,"size-biased gain regression");
   return after;
  }
  // Bind immutable copies of the actual source/masks at admission:
  // callers cannot mutate the verification source after admission.
  F=F.map(c=>c.slice());masks=masks.slice();
  B.pay(1+d+F.reduce((s,c)=>s+1+c.length,0));
  return {dimension:d,evaluate,walsh,select,selectIndexed,moments,selectSizeBiased};
 }
 function campaign(){
  let seed=913369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  let cases=0,faces=0,slices=0,walshChecks=0,syntheses=0,unsafe=0,duplicates=0,momentChecks=0,strictImprovement=0;
  for(let n=1;n<=7;n++)for(let trial=0;trial<32;trial++){
   let F=Array.from({length:rnd(3*n+1)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n))));
   if(trial%4===0&&F.length){F.push(F[0].slice());duplicates++}
   let x=BigInt(rnd(1<<n)),y=BigInt(rnd(1<<n)),B=new K.Work(100000000);
   let C=K.coarsenRepairCube(n,F,x,y,B);
   if(!C){unsafe++;continue}
   let A=admit(n,F,x,y,C.masks,B),d=A.dimension,base=F.filter(c=>K.valid([c],x)).length;
   const gain=S=>{let v=x;for(let i=0;i<d;i++)if(S>>i&1)v^=C.masks[i];return F.filter(c=>K.valid([c],v)).length-base};
   for(let trialFace=0;trialFace<7;trialFace++){
    let trits=Array.from({length:d},()=>rnd(3)-1);
    if(trialFace===0)trits.fill(0);
    let Z=trits.map((v,i)=>v===0?i:-1).filter(i=>i>=0),m=Z.length;
    let verts=[];for(let S=0;S<1<<d;S++)if(trits.every((v,i)=>v===0||((S>>i&1)?1:-1)===v))verts.push(S);
    let E=A.evaluate(trits,null,B),gs=verts.map(gain);
    ck(E.completions===BigInt(verts.length)&&E.numerator===BigInt(gs.reduce((a,b)=>a+b,0))&&E.lower===Math.min(...gs)&&E.upper===Math.max(...gs),"all-face exact");
    faces++;
    for(let k=0;k<=m;k++){
     let ss=verts.filter(S=>Z.filter(i=>S>>i&1).length===k),g=ss.map(gain),v=A.evaluate(trits,k,B);
     ck(v.completions===BigInt(ss.length)&&v.numerator===BigInt(g.reduce((a,b)=>a+b,0))&&v.lower<=Math.min(...g)&&v.upper>=Math.max(...g),"slice exact");slices++;
     let a=A.select(trits,k,B);ck(a.gain>=v.lower&&a.trits.filter((t,i)=>trits[i]===0&&t===1).length===k,"synthesis slice");let b=A.selectIndexed(trits,k,B);ck(a.vertex===b.vertex&&a.gain===b.gain,"indexed synthesis differential");let mom=A.moments(trits,k,B),sb=A.selectSizeBiased(trits,k,B);ck(mom.first===v.numerator&&mom.second===BigInt(g.reduce((s,x)=>s+x*x,0)),"exact joint moment");ck(BigInt(sb.gain)*mom.denominator>=mom.first&&BigInt(sb.gain)*mom.first>=mom.second,"size-biased certificate");if(sb.gain>a.gain)strictImprovement++;momentChecks++;syntheses++;
    }
    for(let J=0;J<1<<m;J++){
     let I=Z.filter((_,j)=>J>>j&1),w=A.walsh(trits,I,B);
     let num=verts.reduce((a,S)=>a+gain(S)*I.reduce((p,i)=>p*((S>>i&1)?1:-1),1),0);
     ck(w.numerator===BigInt(num)&&w.denominator===BigInt(verts.length),"restricted Walsh exact");walshChecks++;
    }
   }
   cases++;
  }
  // Wide source, no enumeration: one axis per variable, repeated
  // support occurrences, exact fixed-budget completion and readback.
  let n=96,F=Array.from({length:n},(_,i)=>[i+1,(i+1)%n+1]),B=new K.Work(100000000);
  let A=admit(n,F,0n,(1n<<BigInt(n))-1n,Array.from({length:n},(_,i)=>bit(i)),B),trits=Array(n).fill(0);
  let v=A.evaluate(trits,24,B),b0=new K.Work(100000000),b1=new K.Work(100000000),w=A.select(trits,24,b0),w1=A.selectIndexed(trits,24,b1);ck(w.vertex===w1.vertex&&w.gain===w1.gain,"wide indexed differential");
  ck(BigInt(w.gain)*v.denominator>=v.numerator,"wide synthesis");
  let rejected=false;try{admit(2,[[1,2]],1n,2n,[1n,2n],new K.Work(10000))}catch(e){rejected=String(e).includes("unsafe")}
  ck(rejected,"unsafe refusal");
  return {cases,unsafe,duplicates,faces,slices,walshChecks,syntheses,momentChecks,strictImprovement,wide:{axes:n,budget:24,gain:w.gain,expectedNumerator:String(v.numerator),expectedDenominator:String(v.denominator),work:B.cap-B.left,baselineSelectionWork:b0.cap-b0.left,indexedSelectionWork:b1.cap-b1.left},rejected};
 }
 function momentCohort(){
  let seed=73591,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,better=0,worse=0,equal=0,example=null;
  for(let t=0;t<120;t++){
   let n=8,F=Array.from({length:12+rnd(12)},()=>Array.from({length:1+rnd(4)},()=>1+rnd(n))),B=new K.Work(100000000),A=admit(n,F,0n,255n,Array.from({length:n},(_,i)=>1n<<BigInt(i)),B),trits=Array(n).fill(0),k=2+rnd(3),u=A.selectIndexed(trits,k,B),v=A.selectSizeBiased(trits,k,B),m=A.moments(trits,k,B);
   ck(BigInt(v.gain)*m.first>=m.second,"cohort size-biased certificate");
   if(v.gain>u.gain){better++;if(!example)example={F,k,baseline:u.gain,second:v.gain,first:String(m.first),secondMoment:String(m.second),den:String(m.denominator)}}
   else if(v.gain<u.gain)worse++;else equal++;
  }
  return {better,worse,equal,example};
 }
 return {admit,campaign,momentCohort};
}
if(typeof module!=="undefined"){
 module.exports=pointedRepairFace;
 if(require.main===module){const P=pointedRepairFace(require("./check_pnp_mixed_source_certificate_20261129.js"));console.log(JSON.stringify({...P.campaign(),cohort:P.momentCohort()}))}
}
