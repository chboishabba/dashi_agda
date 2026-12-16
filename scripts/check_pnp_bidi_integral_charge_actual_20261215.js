"use strict";
// Original generator callback exposes only incidence; no diagnostic labels.
function actual(E,G,receipt){
 let C;G.wideCampaign({},0,(n,c,_,o)=>{if(n===192&&c.length===576&&o.seed===370)C=c;return {}});
 if(!C)throw Error("source");let h=2166136261;for(const c of C)for(const v of c)h=Math.imul(h^v,16777619)>>>0;
 if(h!==2953556593)throw Error("fingerprint");
 const {L:X,R}=receipt.result,check=(v,m)=>{if(!v)throw Error(m)};
 const S=C.map(c=>new Set(c)),conf=(j,k)=>C[j].some(r=>S[k].has(r));
 for(const a of [X,R])check(a.length===63&&new Set(a.flatMap(j=>C[j])).size===189,"incumbent");
 const common=X.filter(j=>R.includes(j)),L=X.filter(j=>!R.includes(j)),Q=R.filter(j=>!X.includes(j)),V=[...new Set([...X,...R])].sort((a,b)=>a-b);
 const mate=new Map();
 function aug(j,seen){for(const k of Q)if(!seen.has(k)&&conf(j,k)){seen.add(k);if(!mate.has(k)||aug(mate.get(k),seen)){mate.set(k,j);return true;}}return false;}
 for(const j of L)aug(j,new Set());
 const edges=[...mate].map(([k,j])=>[j,k]);
 check(edges.every(([j,k])=>L.includes(j)&&Q.includes(k)&&conf(j,k))&&new Set(edges.flat()).size===2*edges.length,"matching proof");
 check(V.length-edges.length===63&&common.length===9,"bank bound");
 // Bank capacity <=63 via 54 independent conflict-pair blocks and nine singletons.
 const cuts=[{bank:V,min:1}];const results=[];
 for(const [tag,opts] of [["full-price",{nodes:48,trials:16,integral:false}],["full-weld",{nodes:48,trials:16}],["restricted-weld",{nodes:48,trials:16,bank:V}]]){
   const o=E.solve(C,192,cuts,opts),replayed=E.replay(C,192,cuts,opts,o);
   results.push({tag,status:o.status,T:o.T,replayed,root:o.proof.kind});
 }
 return {seed:370,fingerprint:h,columns:C.length,rows:192,bankSize:V.length,matchingEdges:edges,bank:V,common,results,scope:"Only one independently verified original two-packing bank demand; no 171-bank joint replay; no generator labels supplied."};
}
module.exports={actual};
if(require.main===module)console.log(JSON.stringify(actual(require("./check_pnp_bidi_joint_row_price_20261215.js"),require("./check_pnp_bidi_partition_synthesis_20261214.js"),require("./receipts/pnp_bidi_complementary_63_edges_20261214.json"))));
