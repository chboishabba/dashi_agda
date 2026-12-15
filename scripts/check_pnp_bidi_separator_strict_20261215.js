"use strict";
function strict(E,F){
 function clique(a){const C=[];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)C.push([a[i],a[j],a[k]]);return C;}
 const cases=[
 {n:9,C:clique([0,1,2,3,8]).concat(clique([4,5,6,7,8])),x:[[0,1,2],[4,5,6]],want:"REFUSED"},
 {n:12,C:clique([0,1,2,3,4,11]).concat(clique([5,6,7,8,9,10,11])),x:[[0,1,2],[5,6,7],[8,9,10]],want:"WITNESS"}
 ];
 const C=[];
 for(const o of [0,5]){
  C.push([o,o+1,o+2]);for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)C.push([o+i,o+j,10]);C.push([o,o+1,11],[o,o+2,11]);
 }
 cases.push({n:12,C,x:[[0,1,2],[3,4,10],[5,6,7]],want:"REFUSED"});
 const results=[];
 for(const {n,C,x,want} of cases){
  const X=x.map(a=>C.findIndex(c=>c.join()===a.join()));const z=E.solve(C,n,X,[],F,{nodes:10000,quotient:true,factor:true,separator:true,separatorWidth:2,separatorCandidates:12,separatorTries:100});const v=E.replay(C,n,X,[],F,z);
  if(z.status!==want||z.proof.kind!=="separator")throw Error("strict seam "+JSON.stringify({want,status:z.status,T:z.T}));
  const bad=JSON.parse(JSON.stringify(z));bad.proof.proof.groups[0].profiles.pop();let rejected=false;try{E.replay(C,n,X,[],F,bad)}catch(e){rejected=true;}if(!rejected)throw Error("tamper");
  const q=E.solve(C,n,X,[],F,{nodes:1,quotient:true,factor:true,separator:true,separatorWidth:2,separatorCandidates:12,separatorTries:100});E.replay(C,n,X,[],F,q);
  results.push({n,status:z.status,T:z.T,replay:v,profiles:z.proof.proof.groups.map(b=>b.profiles.map(p=>({B:p.B,status:p.proof.status||p.proof.kind}))),possibleSupport:z.proof.proof.possibleSupport,definiteSupport:z.proof.proof.definiteSupport,capStatus:q.status,tamperRejected:rejected});
 }
 return results;
}
module.exports={strict};
if(require.main===module)console.log(JSON.stringify(strict(require("./check_pnp_bidi_endpoint_guard_weld_20261215.js"),require("./check_pnp_bidi_persistent_exchange_20261215.js"))));
