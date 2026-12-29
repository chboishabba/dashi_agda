#!/usr/bin/env node
"use strict";
// Integer endpoint optimization experiment. Classical Ryser, Bareiss,
// support-block factorization; Paper9 supplies deferred-scale and cost discipline.
// Bounded masks: n <= 12 in this campaign. No general complexity breakthrough.
const {fresh,densePair,reachablePair,compact,reopen}=require("./math_tier_matching_kernels.js");
function main(log) {
 const Z=0n,O=1n,assert=(p,m)=>{if(!p)throw Error(m)},pairs=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 let seed=0x6bd50217;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
 const shuffle=x=>{for(let i=x.length-1;i>0;i--){let j=rand(i+1);[x[i],x[j]]=[x[j],x[i]]}return x};
 function matrix(n,kind){let a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{if(kind==="components"&&Math.floor(i/3)!==Math.floor(j/3))return Z;if(kind==="sparse"&&i!==j&&rand(5))return Z;return BigInt(rand(13)-6)}));if(kind==="scaled")a=a.map((r,i)=>r.map((x,j)=>x*(2n**BigInt(16+i))*(3n**BigInt(9+j))));if(kind==="components"){let p=shuffle([...Array(n).keys()]),q=shuffle([...Array(n).keys()]);a=p.map(i=>q.map(j=>a[i][j]))}return a}
 let checks=0,controls=0,summary=[];
 for(let n=0;n<=8;n++)for(const kind of ["dense","sparse","components","scaled"])for(let t=0;t<10;t++){let a=matrix(n,kind),ref=densePair(a,fresh());assert(pairs(ref,reachablePair(a,fresh())),"reachable control");for(let mode of ["both","perm","det"]){let s=fresh(),c=compact(a,mode,s),v=reopen(c,s);assert(v[0]===(mode==="det"?null:ref[0])&&v[1]===(mode==="perm"?null:ref[1]),"consumer "+kind+" "+n);if(mode==="both"){assert((v[0]+v[1])%2n===Z,"parity integrality");assert(pairs(v,reopen(compact(a,mode,fresh(),false),fresh())),"normalization parity")}checks++}}
 for(let n of [8,10,12])for(let kind of ["dense","sparse","components","scaled"]){let a=matrix(n,kind),base=fresh(),reachable=fresh(),opt=fresh(),expected=densePair(a,base),reachableResult=reachablePair(a,reachable),c=compact(a,"both",opt),internalBits=opt.peakBits,actual=reopen(c,opt);assert(pairs(expected,actual)&&pairs(expected,reachableResult),"campaign");summary.push({n,kind,baseStates:base.states,reachableStates:reachable.states,reachableMults:reachable.mults,reachableBits:reachable.peakBits,optStates:opt.states,baseMults:base.mults,optMults:opt.mults,baseBits:base.peakBits,optInternalBits:internalBits,optFinalBits:opt.peakBits,gcds:opt.gcds,divs:opt.divs,scans:opt.scan,components:opt.components,factors:c.f.length,scaleMults:opt.scaleMults});checks++}
 for(const a of [[[Z,O],[O,Z]],[[O,O],[Z,Z]],[[O,O],[O,O]],[[2n,4n],[3n,6n]],[[0n,0n,1n],[1n,0n,0n],[0n,1n,0n]]]){let s=fresh();assert(pairs(densePair(a,fresh()),reopen(compact(a,"both",s),s)),"negative control");controls++}
 log(JSON.stringify({checks,controls,summary}));
}
main(console.log);
