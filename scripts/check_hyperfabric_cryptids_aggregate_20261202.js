// Aggregate analytic certificate and sparse Goldbach residual traversal.
// Johnston (2022), DOI 10.1007/s11139-022-00616-x, Thm 3.2/Cor 3.3.
// External analytic theorem not independently checked by this program.
// Reuses Paper 9 atlas/forest port through the prior batch owner.
"use strict";
const CAP=110100000000000000000000000n,MIN=599n;
function qClock(n){let z=n-1n,q=0n;while(z){z=(z-1n)/4n;q++;}return q;}
function bands(a,b){
 if(a<2n||a>b)throw Error("domain");
 let q=qClock(a),out=[],left=a;
 while(left<=b){
  const u=4n**q,v=4n*u,hi=(v-1n)/3n;
  if(3n*left<u||3n*left>=v||hi<left)throw Error("clock");
  const right=hi<b?hi:b;
  if(3n*right>=v)throw Error("upper");
  out.push({a:String(left),b:String(right),q:String(q),width:String((q+1n)*2n**q)});
  left=right+1n;q++;
 }return out;
}
function plan(a,b,authority=false){
 if(a<2n||a>b)throw Error("domain");
 const ledger=[];
 if(a<MIN)ledger.push({a:String(a),b:String(b<MIN?b:MIN-1n),status:"local-exact-prefix-required"});
 const l=a>MIN?a:MIN,r=b<CAP?b:CAP;
 if(l<=r)ledger.push({a:String(l),b:String(r),status:authority?"external-theorem-dependent":"authority-required",bands:bands(l,r)});
 if(b>CAP)ledger.push({a:String(a>CAP?a:CAP+1n),b:String(b),status:"unresolved"});
 let cursor=a;for(const z of ledger){if(BigInt(z.a)!==cursor)throw Error("gap");cursor=BigInt(z.b)+1n;}if(cursor!==b+1n)throw Error("end");
 return ledger;
}
function prime(n){if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true;}
function smallPrefix(){
 let A=1n,checked=0;
 for(let n=2;n<599;n++){
  const x=BigInt(n);A*=x;if(prime(n))A*=x;
  let B=A-1n,d=0n;while(B){B=(B-1n)/x;d++;}
  const q=qClock(x),t=(q+1n)*2n**q,h=x-1n;
  const hit=t<=h&&d<=h-t,cmp=t<=h&&(x-1n)*A<x**(x-t);
  if(hit!==cmp||hit)throw Error("prefix "+n);checked++;
 }return checked;
}
function sparseGoldbach(N,atlas,limit=4096,maxPrime=N){
 if(N<4||N%2||N>atlas.limit)throw Error("domain");
 const M=N/2,words=(M>>>5)+1,odd=new Uint32Array(words),pending=new Uint32Array(words),witness=new Uint32Array(M+1);
 for(const p of atlas.primes){if(p>N)break;if(p!==2){let j=p>>>1;odd[j>>>5]|=1<<(j&31);}}
 for(let i=3;i<=M;i++)pending[i>>>5]|=1<<(i&31);
 let active=[];for(let w=0;w<words;w++)if(pending[w])active.push(w);
 witness[2]=2;let left=M-2,wordOps=0,wordVisits=0,scalarOps=0,usedPrimes=0,last=2;
 for(const p of atlas.primes){
  if(p===2)continue;if(p>Math.min(M,maxPrime)||!left||left<=limit)break;
  usedPrimes++;last=p;const sh=(p+1)>>>1,ws=sh>>>5,bs=sh&31,next=[];
  for(const w of active){wordVisits++;if(w<(p>>>5)){next.push(w);continue;}wordOps++;
   const j=w-ws;let v=j>=0?(odd[j]<<bs):0;if(bs&&j>0)v|=odd[j-1]>>>(32-bs);
   if(w===(p>>>5))v&=(-1<<(p&31));
   let hit=(v&pending[w])>>>0;pending[w]&=~hit;
   while(hit){const bit=31-Math.clz32(hit&-hit),i=(w<<5)+bit;witness[i]=p;left--;hit=(hit&(hit-1))>>>0;}
   if(pending[w])next.push(w);
  }active=next;
 }
 const residualAtSwitch=left;
 for(const w of active){let m=pending[w]>>>0;while(m){
  const bit=31-Math.clz32(m&-m),i=(w<<5)+bit;m=(m&(m-1))>>>0;
  for(const p of atlas.primes){if(p<=last)continue;if(p>Math.min(i,maxPrime))break;scalarOps++;
   if(atlas.prime(2*i-p)){witness[i]=p;left--;break;}
  }
 }}
 return {witness,left,wordOps,wordVisits,scalarOps,usedPrimes,residualAtSwitch};
}
function verify(X){
 const small=smallPrefix(),full=plan(2n,CAP,true),held=plan(2n,CAP,false),over=plan(CAP,CAP+1n,true);
 if(held[1].status!=="authority-required"||over[1].status!=="unresolved")throw Error("authority");
 const bs=full[1].bands;let cursor=MIN;
 for(const z of bs){const a=BigInt(z.a),b=BigInt(z.b),q=BigInt(z.q);
  if(a!==cursor||qClock(a)!==q||qClock(b)!==q||3n*b>=4n**(q+1n)||3n*a<4n**q)throw Error("band");cursor=b+1n;}
 if(cursor!==CAP+1n)throw Error("band end");
 const atlas=new X.Atlas();atlas.extend(1000000);const prior=X.batchGoldbach(1000000,atlas);
 const samples=[];
 for(const limit of [0,256,4096,16384]){
  const v=sparseGoldbach(1000000,atlas,limit);
  for(let i=2;i<v.witness.length;i++)if(v.witness[i]!==prior.witness[i])throw Error("witness parity");
  samples.push({limit,left:v.left,wordOps:v.wordOps,wordVisits:v.wordVisits,scalarOps:v.scalarOps,usedPrimes:v.usedPrimes,residualAtSwitch:v.residualAtSwitch});
 }
 const negative=sparseGoldbach(1000000,atlas,4096,3);if(!negative.left)throw Error("budget");
 return {smallPrefix:small,externalRange:{a:String(MIN),b:String(CAP),status:"external_theorem_dependent",bands:bs.length,ledger:bs},authorityControl:held[1].status,beyondControl:over[1].status,goldbach:{baselineWordOps:prior.wordOps,baselineUsedPrimes:prior.usedPrimes,witnessChecksPerVariant:prior.witness.length-2,variants:samples,truncatedUnresolved:negative.left}};
}
if(typeof module!=="undefined")module.exports={qClock,bands,plan,smallPrefix,sparseGoldbach,verify};
if(typeof require!=="undefined"&&require.main===module){const X=require("./check_hyperfabric_cryptids_batch_20261202.js");console.log(JSON.stringify(verify(X),null,2));}
