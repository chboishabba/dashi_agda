// Exact bounded campaign for Section81 polynomial enclosure.
function campaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=K.seq;
 const cap=20000000;let seed=81369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 function rawHunter(n,F){
  const V=F.map(c=>{let m=0n,b=0n;for(let l of c){let p=1n<<BigInt(Math.abs(l)-1);m|=p;if(l<0)b|=p}return [m,b]});
  const wt=x=>{let n=0;while(x){x&=x-1n;n++}return n},E=[];
  for(let i=0;i<V.length;i++)for(let j=0;j<i;j++){let [a,b]=V[i],[c,d]=V[j];if(((b^d)&a&c)===0n)E.push([i,j,1n<<BigInt(n-wt(a|c))])}
  E.sort((a,b)=>a[2]>b[2]?-1:a[2]<b[2]?1:0);
  let p=seq(V.length),find=i=>p[i]===i?i:find(p[i]),L=(1n<<BigInt(n))-V.reduce((s,[a])=>s+(1n<<BigInt(n-wt(a))),0n);
  for(let [i,j,w] of E){let a=find(i),b=find(j);if(a!==b){p[a]=b;L+=w}}return L;
 }
 function sample(n,m,planted){let F=[],D=new Set();while(F.length<m){let I=new Set();while(I.size<3)I.add(1+rand(n));let c=[...I].sort((a,b)=>a-b).map(i=>rand(2)?i:-i);if(planted&&!c.some(l=>l>0))continue;let k=c.join();if(!D.has(k)){D.add(k);F.push(c)}}return F}
 let points=0,random=0,admitted=0,degreeRaised=0,negativeHunter=0,refused=0,first=null,rows=[];
 for(let i=0;i<160;i++){
  const n=5+i%2,m=16+i%4,F=sample(n,m,i%2===0),L=rawHunter(n,F);
  let count=0;for(let x=0;x<1<<n;x++){count+=Number(K.valid(F,BigInt(x)));points++}
  const q=K.enclosureSolve(n,F,cap,2);random++;
  if(q.status==="WITNESS"){admitted++;ck(count>0&&K.valid(F,BigInt(q.witness)),"original witness");
    if(q.stats.degree.some(d=>d>0))degreeRaised++;
    if(L<=0n){negativeHunter++;if(!first)first={n,F,rawHunter:String(L),count,result:q};}
  }else{ck(q.status==="UNKNOWN");refused++}
  rows.push({n,m,planted:i%2===0,count,rawHunter:String(L),status:q.status,work:q.work,stats:q.stats});
 }
 ck(first!==null,"negative Hunter control");
 // Repeat that actual connected residual in disjoint intrinsic coordinates.
 // Source has exponential small satisfying density; local certificates still compose.
 let blocks=[];
 for(let b of [1,2,4,8,16]){let F=seq(b).flatMap(i=>first.F.map(c=>c.map(l=>Math.sign(l)*(Math.abs(l)+i*first.n))));
  const q=K.enclosureSolve(first.n*b,F,80000000,2);ck(q.status==="WITNESS"&&K.valid(F,BigInt(q.witness)),"block reopen");
  ck(q.stats.components===b*first.result.stats.components,"factor components");
  blocks.push({b,n:first.n*b,m:F.length,work:q.work,stats:q.stats});
 }
 // Independent pointwise check of the polynomial brackets and geometric tail.
 let polynomialChecks=0;for(let m=1;m<=64;m++)for(let k=0;k<=8;k++){
  function p(t){if(!k||m===1)return 1n;let x=BigInt(m+1-2*t),h=BigInt(m-1),a=1n,b=x;for(let i=1;i<k;i++)[a,b]=[b,2n*x*b-h*h*a];return b}
  let A=p(0)**2n;for(let t=0;t<=m;t++){let u=p(t)**2n,l=BigInt(1-t)*u,v=t===0?A:0n;ck(l<=v&&v<=u);if(t>0&&m>1)ck(u<=BigInt(m-1)**BigInt(2*k));polynomialChecks++}
 }
 ck(K.enclosureSolve(3,[[1,2,3]],0).status==="UNKNOWN");
 ck(K.enclosureSolve(1,[[1],[-1]],cap).status==="UNKNOWN");
 let portfolio=0,portfolioWitness=0,portfolioEmpty=0,portfolioUnknown=0;
 for(const [n,F] of [[first.n,first.F],[1,[[1],[-1]]],[3,[[1,2,3]]],[3,[]]]){
  for(const cap of [0,100,1000000]){
   let q=K.geometricSolve(n,F,cap);ck(q.work<=cap,"shared budget");
   if(q.status==="WITNESS"){ck(K.valid(F,BigInt(q.witness)));portfolioWitness++}
   else if(q.status==="EMPTY"){ck(K.verify(n,F,q.receipt,new K.Work(1000000)));portfolioEmpty++}
   else{ck(q.status==="UNKNOWN");portfolioUnknown++}
   portfolio++;
  }
 }
 return {status:"PASS",random,points,admitted,degreeRaised,negativeHunter,refused,first,blocks,polynomialChecks,portfolio,portfolioWitness,portfolioEmpty,portfolioUnknown,rows};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));}
