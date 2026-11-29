// Classical cyclic linear complexity calibration.
function cycleCampaign(){
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i);
let seed=5901;function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
const degree=x=>x?x.toString(2).length-1:-1;
function gcd(a,b){while(b){let d=degree(b);while(a&&degree(a)>=d)a^=b<<BigInt(degree(a)-d);[a,b]=[b,a]}return a}
function parity(a){while(a>>64n)a=(a&((1n<<64n)-1n))^(a>>64n);a^=a>>32n;a^=a>>16n;a^=a>>8n;a^=a>>4n;return Number((0x6996n>>(a&15n))&1n)}
// Packed history, conventional Berlekamp–Massey over F2; two periods.
function bm(s){let C=1n,B=1n,H=0n,L=0,m=1;for(let i=0;i<2*s.length;i++){H=(H<<1n)|BigInt(s[i%s.length]);if(parity(C&H)){let T=C;C^=B<<BigInt(m);if(2*L<=i){L=i+1-L;B=T;m=1}else m++}else m++}return L}
function randomWord(N,balanced){if(!balanced)return seq(N).map(()=>rnd()&1);let s=seq(N).map(i=>Number(i<N/2));for(let i=N-1;i>0;i--){let j=rnd()%(i+1);[s[i],s[j]]=[s[j],s[i]]}return s}
let rows=[],checks=0;
for(let n of [4,6,8,10,12,14])for(let balanced of [false,true]){
let N=1<<n,count=n<=10?64:n===12?32:16,hist={},bms=0,first=[];
for(let j=0;j<count;j++){let s=randomWord(N,balanced),H=0n;for(let i=0;i<N;i++)if(s[i])H|=bit(i);let m=degree(gcd(bit(N)|1n,H));hist[m]=(hist[m]||0)+1;if(j<(n<=8?8:n<=12?4:2)){ck(bm(s)===N-m,"BM rank");bms++;checks++}if(j<3)first.push(N-m)}
rows.push({n,N,balanced,samples:count,defectHistogram:hist,bmChecks:bms,first,medianDefect:Object.keys(hist).map(Number).sort((a,b)=>a-b).find((x,i,A)=>A.slice(0,i+1).reduce((s,y)=>s+hist[y],0)>=(count+1)/2)})}
return {status:"PASS",seed:5901,bmChecks:checks,rows,scope:"seeded IID-bit and shuffled balanced observation words; latter models single coordinate on uniformly random ordered full-state cycle, modulo PRNG bias; not random de Bruijn sequences"};
}
if(require.main===module)console.log(JSON.stringify(cycleCampaign(),null,2));
module.exports=cycleCampaign;
