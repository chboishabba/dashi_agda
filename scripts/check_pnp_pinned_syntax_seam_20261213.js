"use strict";
// Compose the existing signed occurrence/constant cut producer with the
// actual canonical syntax seam. Replays original source cover, not a new ABI.
const ck=(b,m)=>{if(!b)throw Error(m)};
function campaign(C,D,S){
 let seed=1081247,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},cases=0,positive=0,empty=0,oldWork=0,newWork=0,shrink=0,guards=0,chain=[];
 function test(f,brute=true){let Q=C.lower(C.encode(f)),a=S.solve(Q,C,10),b=S.solve(Q,C,10,D);
 ck(b.status!=="UNKNOWN","fixture");ck(b.width<=a.width&&b.joinWidth<=a.joinWidth,"nonexpanding seam");if(a.status!=="UNKNOWN")ck(a.status===b.status,"same outcome");else guards++;
 if(brute){let vs=[...new Set(Q.p.occ)],sat=false;for(let bits=0;bits<2**vs.length;bits++){if(C.lift(Q,new Map(vs.map((v,j)=>[v,(bits>>j)&1])))!==null){sat=true;break}}ck(sat===(b.status==="WITNESS"),"original lift exhaustive");}
 if(b.status==="WITNESS")ck(C.lift(Q,b.x)!==null,"original witness");
 cases++;positive+=b.status==="WITNESS";empty+=b.status==="EMPTY";oldWork+=a.work;newWork+=b.work;shrink+=b.joinWidth<a.joinWidth;
 return {status:b.status,old:a.status,oldWidth:a.joinWidth,newWidth:b.joinWidth,work:b.work};}
 function f(d){if(!d||rnd(4)===0)return rnd(5)===0?[3+rnd(2)]:[2,rnd(7)];let t=5+rnd(3);return t===5?[5,f(d-1)]:[t,f(d-1),f(d-1)];}
 for(let i=0;i<500;i++)test(f(5));
 for(let n of [2,4,8,16,32,64,128])for(let bad of [false,true]){
 let L=[2,0],R=[2,0];for(let j=1;j<n;j++){L=[6,L,[2,j]];R=[6,R,[2,j]]}
 // Wide seam of repeated monotone variables; contradictory constant only in negative control.
 let F=[6,[6,L,R],bad?[6,[2,n],[5,[2,n]]]:[7,[2,n],[5,[2,n]]]];
 let z=test(F,n<=8);ck(z.status===(bad?"EMPTY":"WITNESS")&&z.newWidth===0,"wide unate seam");chain.push({n,bad,...z});
 }
 return {cases,positive,empty,oldWork,newWork,shrink,guards,chain};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_canonical_dense_search_20261210.js"),require("./check_pnp_canonical_syntax_seam_20261213.js"))));
