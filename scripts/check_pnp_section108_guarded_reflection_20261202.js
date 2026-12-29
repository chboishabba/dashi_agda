// Literal guarded semantic reflection: independent finite regression.
// Both inputs have a known zero witness; full equivalence decides
// whether the original source is empty. No hard-side complexity claim.
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i),ck=(v,m)=>{if(!v)throw Error(m)};
function guard(F){return F.map(c=>[-1,...c.map(l=>Math.sign(l)*(Math.abs(l)+1))])}
function campaign(M){
 let fixtures=0,empty=0,inhabited=0,points=0,anchorChecks=0,reflection=0;
 let seed=108369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 function check(n,F){
  let G=guard(F),B=[[-1]],sat=false,eq=true;
  for(let x of seq(2**n).map(BigInt)){
   let v=M.valid(F,x);sat||=v;
   for(let b of [0n,1n]){let y=(x<<1n)|b,g=M.valid(G,y),h=M.valid(B,y);
    ck(g===(b===0n||v)&&h===(b===0n),"guard semantics");
    eq&&=g===h;points++}
  }
  ck(M.valid(G,0n)&&M.valid(B,0n),"known zero anchors");anchorChecks+=2;
  ck(eq===!sat,"exact reflection");reflection++;fixtures++;if(sat)inhabited++;else empty++;
 }
 for(let n of [0,1,2]){
  let C=seq(3**n).map(z=>{let c=[];for(let i=0;i<n;i++){let a=z%3;z=Math.floor(z/3);if(a)c.push(a===1?i+1:-(i+1))}return c});
  for(let m=0;m<2**C.length;m++)check(n,C.filter((_,i)=>m>>i&1))
 }
 for(let n=3;n<=7;n++)for(let t=0;t<64;t++)check(n,seq(rnd(3*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))));
 ck(empty>0&&inhabited>0,"both directions");
 return {fixtures,empty,inhabited,points,anchorChecks,reflection}
}
module.exports={guard,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));
