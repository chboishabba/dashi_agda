// Exact integer interval comparison for Shunia RH and reflected Goldbach.
// No floating point decisions; source attribution in vendor/cryptids/NOTICE.md.
"use strict";
function sieve(N){
 if(!Number.isSafeInteger(N)||N<2||N>10000000)throw Error("sieve domain");
 const flag=new Uint8Array(N+1);flag.fill(1,2);
 for(let p=2;p*p<=N;p++)if(flag[p])for(let k=p*p;k<=N;k+=p)flag[k]=0;
 const primes=[];for(let i=2;i<=N;i++)if(flag[i])primes.push(i);return {flag,primes};
}
function goldbach(N,s){
 if(!Number.isSafeInteger(N)||N<4||N%2||N>=s.flag.length)throw Error("Goldbach domain");
 let count=0,first=null,visited=0;
 for(const p of s.primes){if(p>N/2)break;visited++;if(s.flag[N-p]){count++;if(!first)first=[p,N-p];}}
 return {first,count,visited,ordered:2*count-(s.flag[N/2]?1:0)};
}
function quarter(n){let z=BigInt(n)-1n,q=0n;while(z){q++;z=(z-1n)/4n}return q;}
function exponent(n,p){let x=BigInt(n),b=BigInt(p),v=1n;while(x>=b){x/=b;v+=x}return v;}
function factors(n,s){let x=n,out=new Map();for(const p of s.primes){if(p*p>x)break;while(x%p===0){out.set(p,(out.get(p)||0n)+1n);x/=p;}}if(x>1)out.set(x,(out.get(x)||0n)+1n);return out;}
function signedFactors(n,k,s){
 const map=factors(n-1,s),base=factors(n,s);
 for(const p of s.primes){if(p>n)break;map.set(p,(map.get(p)||0n)+exponent(n,p));}
 for(const [p,e] of base)map.set(p,(map.get(p)||0n)-k*e);
 return [...map].filter(([,e])=>e!==0n);
}
function bits(x){return x===0n?0:x.toString(2).length}
function trim(lo,hi,shift,w,stats){
 const d=Math.max(0,bits(hi)-w);
 if(d){const m=BigInt(d),mask=(1n<<m)-1n;lo>>=m;hi=(hi+mask)>>m;shift+=m;}
 stats.maxMantissa=Math.max(stats.maxMantissa,bits(hi));return {lo,hi,shift};
}
function mul(a,b,w,stats){stats.multiplies++;return trim(a.lo*b.lo,a.hi*b.hi,a.shift+b.shift,w,stats);}
function power(p,e,w,stats){
 let a=trim(BigInt(p),BigInt(p),0n,w,stats),r={lo:1n,hi:1n,shift:0n};
 while(e){if(e&1n)r=mul(r,a,w,stats);e>>=1n;if(e)a=mul(a,a,w,stats);}return r;
}
function cmp(a,sa,b,sb){
 if(a===0n||b===0n)return a===b?0:a===0n?-1:1;
 const ta=BigInt(bits(a))+sa,tb=BigInt(bits(b))+sb;
 if(ta!==tb)return ta<tb?-1:1;
 if(sa<sb)b<<=sb-sa;else a<<=sa-sb;return a===b?0:a<b?-1:1;
}
function compareSigned(f,w){
 const stats={multiplies:0,maxMantissa:1};let L={lo:1n,hi:1n,shift:0n},R={...L};
 for(const [p,e] of f){const z=power(p,e<0n?-e:e,w,stats);if(e>0n)L=mul(L,z,w,stats);else R=mul(R,z,w,stats);}
 let verdict=cmp(L.hi,L.shift,R.lo,R.shift)<0?"hit":cmp(L.lo,L.shift,R.hi,R.shift)>=0?"safe":"unresolved";
 return {verdict,stats,L,R};
}
function rh(n,s,precisions=[32,64,128,256]){
 if(!Number.isSafeInteger(n)||n<2||n>=s.flag.length)throw Error("RH domain");
 const q=quarter(n),t=(q+1n)*(1n<<q),h=BigInt(n)-1n;
 if(t>h)return {verdict:"safe",guard:true,q:Number(q),width:Number(t)};
 const k=h-t+1n,f=signedFactors(n,k,s);if(!f.length)return {verdict:"safe",equal:true};
 let last;for(const w of precisions){last=compareSigned(f,w);if(last.verdict!=="unresolved")return {...last,precision:w,axes:f.length};}
 return {...last,precision:precisions.at(-1),axes:f.length};
}
function reference(n,s){
 let A=1n;for(let j=2;j<=n;j++){A*=BigInt(j);if(s.flag[j])A*=BigInt(j);}
 let x=A-1n,d=0n,b=BigInt(n);while(x){x=(x-1n)/b;d++;}
 const q=quarter(n),t=(q+1n)*(1n<<q),h=b-1n;
 const hit=t<=h&&d<=h-t;
 if(hit!==(t<=h&&(b-1n)*A<b**(h-t+1n)))throw Error("offset threshold");
 return {hit,A,d};
}
function verify(){
 const s=sieve(1000000);let gold=0,reflection=0,rhChecks=0,guards=0,intervals=0,axes=0,capChecks=0,unresolved=0;
 for(let b=2n;b<=12n;b++)for(let k=0n;k<=5n;k++){let cap=0n;for(let j=0n;j<k;j++)cap=b*(1n+cap);
 for(const x of [cap===0n?0n:cap-1n,cap,cap+1n]){let y=x,d=0n;while(y){y=(y-1n)/b;d++}if((d<=k)!==(x<=cap))throw Error("cap");capChecks++;}}
 for(let N=4;N<=4000;N+=2){const g=goldbach(N,s);let ordered=0;
 for(let p=2;p<=N-2;p++)if(s.flag[p]&&s.flag[N-p])ordered++;
 if(g.ordered!==ordered||!g.first||g.first[0]+g.first[1]!==N)throw Error("Goldbach reflection");
 gold++;reflection+=N-3;}
 for(let n=2;n<=2048;n++){const v=rh(n,s),r=reference(n,s);if(v.verdict==="unresolved")unresolved++;else if((v.verdict==="hit")!==r.hit)throw Error("RH parity "+n);
 if(v.guard)guards++;else intervals++;axes+=v.axes||0;rhChecks++;}
 const controls=[[[[2,3n],[3,-2n]],"hit"],[[[2,4n],[3,-2n]],"safe"],[[],"safe"],[[[3,100n],[2,-158n]],"safe"],[[[3,100n],[2,-159n]],"hit"]];
 for(const [f,want] of controls){const got=compareSigned(f,128).verdict;if(got!==want)throw Error("sign control "+got+" "+want);}
 const overlap=compareSigned([[3,100n],[2,-159n]],2).verdict;if(overlap!=="unresolved")throw Error("overlap");
 // Exhaust small signed interval comparisons against materialized products.
 let intervalChecks=0,overlapChecks=0;
 for(let a=2;a<=11;a++)for(let b=2;b<=11;b++)for(let x=1;x<=8;x++)for(let y=1;y<=8;y++){
 const f=[[a,BigInt(x)],[b,-BigInt(y)]],exact=BigInt(a)**BigInt(x)<BigInt(b)**BigInt(y);
 for(const w of [2,8,32]){const v=compareSigned(f,w).verdict;if(v==="unresolved")overlapChecks++;else if((v==="hit")!==exact)throw Error("interval soundness");intervalChecks++;}}
 const large=[21845,65536,1000000].map(n=>{const v=rh(n,s);return {n,verdict:v.verdict,precision:v.precision,axes:v.axes,stats:v.stats};});
 return {gold,reflection,rhChecks,guards,intervals,axes,capChecks,unresolved,signControls:controls.length,overlap,intervalChecks,overlapChecks,large};
}
if(typeof module!=="undefined")module.exports={sieve,goldbach,quarter,exponent,factors,signedFactors,compareSigned,rh,reference,verify,bits,trim,mul,power,cmp};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
