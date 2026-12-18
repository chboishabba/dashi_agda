'use strict';
// PEqualNP Search binary names -> compact Lax CNF word -> Section 63 frame.
// Source: open-goat/pequalnp-proofs a4d76e17, Defs/Search.lean;
// Edouard Bonnet, cook-levin 905f2da2, concepts/Lax429075/Encoding.lean.
// This is a host reference with explicit character/comparison work counters,
// NOT an ordinary finite tape machine or a physical time proof.
const {laxFrameLocal,runFrame,donorWord}=require('./check_pnp_terminal_lax_word_frame.js');
const {originalCookFoldBits}=require('./check_pnp_terminal_archive_compiler.js');
function ck(x,m){if(!x)throw Error(m)}
function parse(w){
 if(w.length%2)return null;
 let F=[],C=[],lit=null;
 for(let i=0;i<w.length;i+=2){
  const a=w[i],b=w[i+1];if(![0,1].includes(a)||![0,1].includes(b))return null;
  if(a===1){if(lit===null)lit={sign:b,digits:[]};else lit.digits.push(b)}
  else if(b===1){if(lit===null||lit.digits.length&&lit.digits.at(-1)!==1)return null;
   C.push(lit);lit=null}
  else {if(lit!==null)return null;F.push(C);C=[]}
 }
 return lit===null&&C.length===0?F:null;
}
function encode(F){const w=[];for(const C of F){for(const l of C){w.push(1,l.sign);for(const b of l.digits)w.push(1,b);w.push(0,1)}w.push(0,0)}return w}
function compact(w){
 const F=parse(w);if(F===null)return null;
 const names=[],out=[];let comparisons=0,occurrences=0;
 for(const C of F){const D=[];for(const l of C){occurrences++;let j=0;
  for(;j<names.length;j++){comparisons++;
   const a=names[j],b=l.digits;if(a.length!==b.length)continue;
   let same=true;for(let k=0;k<a.length;k++){comparisons++;if(a[k]!==b[k]){same=false;break}}if(same)break;
  }
  if(j===names.length)names.push(l.digits.slice());D.push((l.sign?1:-1)*(j+1));
 }out.push(D)}
 const lax=donorWord(out);return {F,names,out,lax,comparisons,occurrences};
}
function campaign(){
 let valid=0,invalid=0,assignments=0,large=0,maxRatio=0,maxComparisons=0,physical=0;
 const P=laxFrameLocal();
 function check(w,runPhysical=false){const r=compact(w);if(!r){invalid++;return}
  valid++;ck(JSON.stringify(w)===JSON.stringify(encode(r.F)),'canonical roundtrip');
  const L=w.length,m=r.occurrences,k=r.names.length;
  ck(k<=m&&m*4<=L,'distinct and occurrence bound');
  // Lax word: 1+2*clauses+sum(index+3). Since index < k,
  // |Lax| <= 1+2*clauses+m*(k+2).
  ck(r.lax.length<=1+2*r.F.length+m*(k+2),'lax length bound');
  ck(r.comparisons<= (L+1)**2,'dictionary comparison bound');
  maxComparisons=Math.max(maxComparisons,r.comparisons);
  maxRatio=Math.max(maxRatio,r.lax.length/Math.max(1,L));
  ck(JSON.stringify(r.F)===JSON.stringify(r.out.map(C=>C.map(l=>({sign:l>0?1:0,digits:r.names[Math.abs(l)-1]})))),'same ordered source');
  if(k<=10)for(let a=0;a<2**k;a++){
   const orig=r.F.every(C=>C.some(l=>{const i=r.names.findIndex(x=>JSON.stringify(x)===JSON.stringify(l.digits));return ((a>>i)&1)===l.sign}));
   const ren=r.out.every(C=>C.some(l=>(((a>>(Math.abs(l)-1))&1)===Number(l>0))));
   ck(orig===ren,'assignment satisfaction');assignments++;
  }
  if(runPhysical){const z=runFrame(P,r.lax);ck(z.q==='done','physical frame accepted');
   ck(z.frame[0]==='B'&&z.frame.at(-1)==='E','physical frame delimiters');
   ck(originalCookFoldBits(r.out).length<=4*r.lax.length,'native Cook bound');physical++}
 }
 for(let n=0;n<=12;n++)for(let j=0;j<2**n;j++)check(Array.from({length:n},(_,i)=>(j>>i)&1));
 let seed=64123;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let i=0;i<160;i++){const names=Array.from({length:1+rnd(6)},(_,j)=>Array.from({length:64+j},(_,k)=>k===63+j?1:rnd(2)));
  const F=Array.from({length:rnd(6)},()=>Array.from({length:rnd(5)},()=>({sign:rnd(2),digits:names[rnd(names.length)]})));
  check(encode(F),i<24);large++;
 }
 return {valid,invalid,assignments,large,physical,maxRatio,maxComparisons};
}
module.exports={parse,encode,compact,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
