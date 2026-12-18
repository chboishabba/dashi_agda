// Paper 9 #1546 Atlas::extend and midpoint DAG adapted to Cryptids.
// Donor blobs: 85f5729fc43e40463fdc5c51646e8edc26019cf8,
// b86386e896a3f0dc52ab063e695d52cedc304503. See controlling roadmap.
// Shunia/DeepMind attribution retained in vendor/cryptids/NOTICE.md.
"use strict";
const unit=()=>({lo:1n,hi:1n,shift:0n});
const stats=()=>({multiplies:0,maxMantissa:1});
const exact=x=>({lo:BigInt(x),hi:BigInt(x),shift:0n});
class Atlas {
 constructor(){this.spf=new Uint32Array(2);this.limit=1;this.primes=[];this.newSlots=0;}
 extend(n){
  if(!Number.isSafeInteger(n)||n<1||n>10000000)throw Error("atlas domain");
  const old=this.limit;if(n<=old)return;
  if(n>=this.spf.length){const v=new Uint32Array(Math.max(n+1,this.spf.length*2));v.set(this.spf);this.spf=v;}
  const spf=this.spf,first=old+1;
  for(const p of this.primes){if(p*p>n)break;for(let j=Math.max(p*p,Math.ceil(first/p)*p);j<=n;j+=p)if(!spf[j])spf[j]=p;}
  for(let i=Math.max(2,first);i<=n;i++)if(!spf[i]){spf[i]=i;this.primes.push(i);if(i*i<=n)for(let j=i*i;j<=n;j+=i)if(!spf[j])spf[j]=i;}
  this.limit=n;this.newSlots+=n-old;
 }
 prime(n){return n>=2&&n<=this.limit&&this.spf[n]===n;}
}
// A_n = product of j or j^2 according to primality. One fixed dyadic
// subtree per live level; no full integer product or prefix copy.
class Prefix {
 constructor(atlas,w,ops,mul){this.atlas=atlas;this.w=w;this.ops=ops;this.mul=mul;this.level=[];this.n=1;this.leaves=0;this.joins=0;this.reopens=0;}
 advance(n){
  if(n<this.n||n>this.atlas.limit)throw Error("prefix domain");
  for(let j=this.n+1;j<=n;j++){
   let v=exact(j);if(this.atlas.prime(j))v=this.mul(v,v,this.w,this.ops);
   let k=0;this.leaves++;
   while(this.level[k]){v=this.mul(this.level[k],v,this.w,this.ops);this.level[k++]=null;this.joins++;}
   this.level[k]=v;
  }this.n=n;
 }
 value(){let v=unit();for(let k=this.level.length-1;k>=0;k--)if(this.level[k]){v=this.mul(v,this.level[k],this.w,this.ops);this.reopens++;}return v;}
}
function width(n,B){const q=B.quarter(n);return (q+1n)*(1n<<q);}
function ge(a,b,B){return B.cmp(a.lo,a.shift,b.hi,b.shift)>=0;}
function lt(a,b,B){return B.cmp(a.hi,a.shift,b.lo,b.shift)<0;}
// Sufficient all-stage certificate; no inference from two safe endpoints.
function range(a,b,A,w,B,ops){
 if(a<2||b<a)throw Error("range");
 const t=width(a,B);if(t>=BigInt(b))return {kind:"guard"};
 const L=B.mul(B.mul(exact(a-1),A,w,ops),B.power(a+1,BigInt(b-a),w,ops),w,ops);
 const R=B.power(b,BigInt(b)-t,w,ops);
 return ge(L,R,B)?{kind:"bound"}:{kind:"unresolved"};
}
function point(a,A,w,B,ops){
 const t=width(a,B);if(t>=BigInt(a))return "safe";
 const L=B.mul(exact(a-1),A,w,ops),R=B.power(a,BigInt(a)-t,w,ops);
 return ge(L,R,B)?"safe":lt(L,R,B)?"hit":"unresolved";
}
function campaign(N,atlas,B,w=32){
 if(N<2||N>atlas.limit)throw Error("campaign domain");
 const ops=stats(),P=new Prefix(atlas,w,ops,B.mul),blocks=[],unresolved=[],hits=[];
 let a=2,hint=64,probes=0,guardStages=0,safe=0,maxBlock=0;
 while(a<=N){
  P.advance(a);const A=P.value();let b=Math.min(N,a+hint-1),c;
  for(;;){probes++;c=range(a,b,A,w,B,ops);if(c.kind!=="unresolved"||a===b)break;b=a+Math.floor((b-a)/2);}
  if(c.kind==="unresolved"){
   const v=point(a,A,w,B,ops);if(v==="hit")hits.push(a);else if(v==="unresolved")unresolved.push(a);else {blocks.push([a,a,"point"]);safe++;}
   a++;hint=1;
  }else{
   const len=b-a+1;blocks.push([a,b,c.kind]);safe+=len;if(c.kind==="guard")guardStages+=len;
   maxBlock=Math.max(maxBlock,len);a=b+1;hint=Math.min(65536,2*len);
  }
 }
 let end=1;const ledger=[...blocks.map(x=>[x[0],x[1]]),...unresolved.map(x=>[x,x]),...hits.map(x=>[x,x])].sort((a,b)=>a[0]-b[0]);
 for(const [a,b] of ledger){if(a!==end+1||b<a)throw Error("coverage gap");end=b;}if(end!==N||safe+unresolved.length+hits.length!==N-1)throw Error("coverage count");
 return {N,safe,unresolved,hits,blocks,probes,guardStages,maxBlock,ops,leaves:P.leaves,joins:P.joins,reopens:P.reopens};
}
// i=N/2, p=2j+1, q=2k+1 => i=j+k+1. Shift actual odd-prime
// support onto uncovered target bits; retain the witness prime per hit.
function batchGoldbach(N,atlas,maxPrime=N){
 if(N<4||N%2||N>atlas.limit)throw Error("batch domain");
 const M=N/2,words=(M>>>5)+1,odd=new Uint32Array(words),pending=new Uint32Array(words),witness=new Uint32Array(M+1);
 for(const p of atlas.primes){if(p>N)break;if(p!==2){const j=p>>>1;odd[j>>>5]|=1<<(j&31);}}
 for(let i=3;i<=M;i++)pending[i>>>5]|=1<<(i&31);witness[2]=2;let left=M-2,wordOps=0,usedPrimes=0;
 for(const p of atlas.primes){
  if(p===2)continue;if(p>Math.min(M,maxPrime)||!left)break;usedPrimes++;
  const shift=(p+1)>>>1,ws=shift>>>5,bs=shift&31;
  for(let w=p>>>5;w<words;w++){
   if(!pending[w])continue;wordOps++;
   const j=w-ws;let v=j>=0?(odd[j]<<bs):0;
   if(bs&&j>0)v|=odd[j-1]>>>(32-bs);
   if(w===(p>>>5))v&=(-1<<(p&31));
   let hit=(v&pending[w])>>>0;pending[w]&=~hit;
   while(hit){const bit=31-Math.clz32(hit&-hit),i=(w<<5)+bit;witness[i]=p;left--;hit=(hit&(hit-1))>>>0;}
  }
 }
 return {witness,left,wordOps,usedPrimes};
}
function verify(B){
 const atlas=new Atlas();atlas.extend(17);const first=Array.from(atlas.spf.slice(0,18));atlas.extend(1024);atlas.extend(1000000);
 if(first.some((p,i)=>atlas.spf[i]!==p))throw Error("atlas prefix");
 const full=B.sieve(1000000);let primeChecks=0;
 for(let n=2;n<=1000000;n++){if(atlas.prime(n)!==!!full.flag[n]||n%atlas.spf[n]||!atlas.prime(atlas.spf[n]))throw Error("atlas");primeChecks++;}
 for(let n=2;n<=4096;n++){let d=2;while(n%d)d++;if(atlas.spf[n]!==d)throw Error("spf");}
 const small=campaign(4096,atlas,B),large=campaign(1000000,atlas,B);
 if(small.unresolved.length||small.hits.length||large.unresolved.length||large.hits.length)throw Error("campaign incomplete");
 let product=1n,last=1,blockChecks=0,pointChecks=0;
 for(const [a,b,kind] of small.blocks){for(let j=last+1;j<=a;j++){product*=BigInt(j);if(atlas.prime(j))product*=BigInt(j);}last=a;
  const t=width(a,B);if(kind==="guard"){if(t<BigInt(b))throw Error("bad guard");}
  else if((BigInt(a)-1n)*product*BigInt(a+1)**BigInt(b-a)<BigInt(b)**(BigInt(b)-t))throw Error("bad range");blockChecks++;
 }
 for(let n=2;n<=2048;n++){if(B.reference(n,full).hit)throw Error("RH point");pointChecks++;}
 const tiny=campaign(128,atlas,B,2);
 if(range(100,100,exact(1),32,B,stats()).kind!=="unresolved")throw Error("bad lower-bound control");
 // Independently check every certified low-precision stage and every hit.
 for(const [a,b] of tiny.blocks)for(let n=a;n<=b;n++)if(B.reference(n,full).hit)throw Error("tiny unsafe");
 for(const n of tiny.hits)if(!B.reference(n,full).hit)throw Error("tiny false hit");
 const g=batchGoldbach(1000000,atlas),truncated=batchGoldbach(1000000,atlas,3);
 if(g.left||!truncated.left)throw Error("coverage controls");
 let witnessChecks=0,scalarChecks=0;
 for(let i=2;i<g.witness.length;i++){const p=g.witness[i],q=2*i-p;if(!atlas.prime(p)||!atlas.prime(q)||p>q)throw Error("bad witness");witnessChecks++;
 if(i<=2048){let p0=2;while(p0<=i&&!(full.flag[p0]&&full.flag[2*i-p0]))p0++;if(p0!==p)throw Error("scalar witness mismatch");scalarChecks++;}}
 // Range theorem stress: arbitrary positive A_a and t with monotone
 // future widths. Check all members, not just endpoints.
 let rangeControls=0,admitted=0;
 for(let a=2;a<=12;a++)for(let b=a;b<=a+7;b++)for(let t=1;t<=b+1;t++)for(const A of [1n,BigInt(a)**BigInt(a),BigInt(b)**BigInt(b)]){
  const yes=t>=b||(BigInt(a)-1n)*A*BigInt(a+1)**BigInt(b-a)>=BigInt(b)**BigInt(b-t);
  if(yes){admitted++;let V=A;for(let n=a;n<=b;n++){if(n>a)V*=BigInt(n);if(t<n&&(BigInt(n)-1n)*V<BigInt(n)**BigInt(n-t))throw Error("range implication");}}
  rangeControls++;
 }
 return {primeChecks,spfChecks:4095,small:{...small,blockCount:small.blocks.length},large:{...large,blockCount:large.blocks.length},blockChecks,pointChecks,tiny:{safe:tiny.safe,unresolved:tiny.unresolved.length,hits:tiny.hits.length},goldbach:{witnessChecks,scalarChecks,wordOps:g.wordOps,usedPrimes:g.usedPrimes,unresolved:g.left,truncatedUnresolved:truncated.left},rangeControls,admitted};
}
// Matched warm-atlas CPU JS timing. No setup cost hidden: atlas is
// shared and built separately; baseline does exact per-stage signed comparison.
function bench(B,N=4096){
 const s=B.sieve(N),a=new Atlas();a.extend(N);
 const modes=[()=>{let safe=0,multiplies=0;for(let n=2;n<=N;n++){const v=B.rh(n,s);if(v.verdict!=="safe")throw Error("baseline");safe++;multiplies+=v.stats?.multiplies||0;}return {safe,multiplies};},
 ()=>{const v=campaign(N,a,B);if(v.safe!==N-1)throw Error("batch");return {safe:v.safe,multiplies:v.ops.multiplies};}];
 const samples=[[],[]],counts=[];for(let r=0;r<3;r++)for(const j of (r%2?[1,0]:[0,1])){const t=Date.now(),c=modes[j]();samples[j].push(Date.now()-t);counts[j]=c;}
 return {N,scope:"warm prebuilt atlas, JS, milliseconds; no kernel or native timing",baseline:samples[0],batch:samples[1],counts};
}
if(typeof module!=="undefined")module.exports={Atlas,Prefix,range,point,campaign,batchGoldbach,verify,bench};
if(typeof require!=="undefined"&&require.main===module){const B=require("./check_hyperfabric_cryptids_arithmetic_20261202.js");console.log(JSON.stringify(process.argv.includes("--bench")?bench(B):verify(B),null,2));}
