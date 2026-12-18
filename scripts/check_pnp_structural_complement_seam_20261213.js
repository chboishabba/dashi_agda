"use strict";
// Exact signed normal-form interning on the original syntax, no hash collision
// or truth-table approximation. Only certified constant cuts are consumed.
function analyze(Q){
 const P=Q.p,intern=new Map(),cuts=new Map(),ids=[],signs=new Map(P.occ.map(v=>[v,0]));
 const atom=k=>{if(!intern.has(k))intern.set(k,intern.size+1);return 2*intern.get(k)};
 function pair(t,a,b){if(a>b)[a,b]=[b,a];return atom(t+"/"+a+"/"+b)}
 function node(i){
  const n=P.nodes[i],kids=n.kids.map(node);let v;
  if(n.t===2)v=atom("v/"+n.label);
  else if(n.t===3||n.t===4)v=n.t-3;
  else if(n.t===5)v=kids[0]^1;
  else{
   let [a,b]=kids,zero=n.t===6?0:1,unit=zero^1;
   if(a===zero||b===zero||a===(b^1))v=zero;
   else if(a===unit)v=b;else if(b===unit||a===b)v=a;
   else {
    // Canonical AND of signed children, OR via De Morgan.
    v=n.t===6?pair("and",a,b):pair("and",a^1,b^1)^1;
   }
  }
  ids[i]=v;if(v<2)cuts.set(i,v);return v;
 }
 node(P.root);
 function go(i,b){if(cuts.has(i))return;let n=P.nodes[i];if(n.t===2)signs.set(n.label,signs.get(n.label)|(b?2:1));else for(let j of n.kids)go(j,n.t===5?1-b:b)}
 go(P.root,1);let pins=new Map([...signs].filter(([_,s])=>s!==3).map(([i,s])=>[i,s===1?0:1]));
 return {cuts,pins,ids,interned:intern.size};
}
const policy={complementCuts:Q=>analyze(Q).cuts,unatePins:Q=>analyze(Q).pins};
function campaign(C,D,S){
 let seed=579113,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let cases=0,assignments=0,cutTests=0,pinTests=0,shrink=0,refused=0,positive=0,empty=0,oldWork=0,newWork=0,controls=[];
 function test(f,brute=true){let Q=C.lower(C.encode(f)),a=analyze(Q),x=S.solve(Q,C,8,D),y=S.solve(Q,C,8,policy),vs=[...new Set(Q.p.occ)];
 if(y.status==="UNKNOWN")throw Error("fixture refusal");
 if(x.status!=="UNKNOWN"&&x.status!==y.status)throw Error("old result");
 if(y.joinWidth>x.joinWidth||y.width>x.width)throw Error("width");
 if(brute){let sat=false;function evalAt(i,v){let n=Q.p.nodes[i],k=n.kids.map(j=>evalAt(j,v));return n.t===2?v.get(n.label):n.t===3?0:n.t===4?1:n.t===5?1-k[0]:n.t===6?k[0]&k[1]:k[0]|k[1]}
 for(let b=0;b<2**vs.length;b++){let m=new Map(vs.map((v,j)=>[v,(b>>j)&1]));assignments++;for(let [i,c] of a.cuts){if(evalAt(i,m)!==c)throw Error("cut soundness");cutTests++}if(C.lift(Q,m)!==null){sat=true;let p=new Map(m);for(let [v,b] of a.pins)p.set(v,b);if(C.lift(Q,p)===null)throw Error("pin soundness");pinTests++;}}
 if(sat!==(y.status==="WITNESS"))throw Error("exact source outcome");}
 if(y.status==="WITNESS"&&C.lift(Q,y.x)===null)throw Error("original lift");
 cases++;positive+=y.status==="WITNESS";empty+=y.status==="EMPTY";shrink+=y.joinWidth<x.joinWidth;refused+=x.status==="UNKNOWN";oldWork+=x.work;newWork+=y.work;return {old:x.status,new:y.status,oldWidth:x.joinWidth,newWidth:y.joinWidth,work:y.work};}
 function f(d){if(!d||rnd(4)===0)return rnd(5)===0?[3+rnd(2)]:[2,rnd(6)];let t=5+rnd(3);return t===5?[5,f(d-1)]:[t,f(d-1),f(d-1)]}
 for(let i=0;i<500;i++)test(f(5));
 // Mask a complement behind constants and De Morgan, with wide shared labels.
 for(let n of [2,4,8,16,32,64,128])for(let bad of [false,true]){
 let L=[2,0],R=[5,[2,0]];for(let j=1;j<n;j++){L=[6,L,[7,[2,j],[3]]];R=[7,[5,[2,j]],R]}
 let F=bad?[6,[6,L,[4]],R]:[7,[6,L,[4]],R];let z=test(F,n<=8);if(z.new!==(bad?"EMPTY":"WITNESS")||z.newWidth!==0)throw Error("masked complement");controls.push({n,bad,...z});}
 return {cases,assignments,cutTests,pinTests,shrink,refused,positive,empty,oldWork,newWork,controls};
}
module.exports={analyze,policy,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_canonical_dense_search_20261210.js"),require("./check_pnp_canonical_syntax_seam_20261213.js"))));
