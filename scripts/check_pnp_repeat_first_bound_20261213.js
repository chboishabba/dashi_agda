"use strict";
// Source-level campaign: actual canonical lower, lift, prefixTrace.
const ck=(p,m)=>{if(!p)throw Error(m)};
function campaign(C,D){
 let seed=392781, rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let cases=0,readOnce=0,positive=0,empty=0,visits=0,assignments=0,probes=0,maxRatio=0;
 function check(f,exhaustive=true){
  let w=C.encode(f),Q=C.lower(w),cnt=new Map();for(let v of Q.p.occ)cnt.set(v,(cnt.get(v)||0)+1);let m=cnt.size,r=[...cnt.values()].filter(v=>v>1).length,s=m-r;
  let z=D.prefixTrace(Q,true,true),budget=2**r*(4*s+6);
  ck(z.visits+z.assignments<=budget,"repeat-first visit bound");ck(z.probes.length<=Q.cols.length*z.visits,"actual probe work");
  if(exhaustive){let found=false,vars=[...cnt.keys()];for(let bits=0;bits<2**m;bits++){let map=new Map(vars.map((v,j)=>[v,(bits>>j)&1]));if(C.lift(Q,map)!==null){found=true;break}}ck(found===z.found,"complete literal cover semantics")}
  cases++;if(r===0)readOnce++;if(z.found)positive++;else empty++;visits+=z.visits;assignments+=z.assignments;probes+=z.probes.length;maxRatio=Math.max(maxRatio,(z.visits+z.assignments)/budget);
 }
 function f(depth){if(!depth||rnd(4)===0)return rnd(4)===0?[3+rnd(2)]:[2,rnd(5)];let t=5+rnd(3);return t===5?[5,f(depth-1)]:[t,f(depth-1),f(depth-1)]}
 for(let i=0;i<240;i++)check(f(4));
 for(let n of [1,2,4,8,16,32,64])for(let mode of [0,1,2]){
  let f=mode===0?[2,n-1]:mode===1?[5,[2,n-1]]:[6,[2,n],[3]];
  for(let j=n-2;j>=0;j--)f=[6,mode===1?[5,[2,j]]:[2,j],f];
  check(f,n<=8);
 }
 return {cases,readOnce,positive,empty,visits,assignments,probes,maxRatio};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_canonical_dense_search_20261210.js"))));
