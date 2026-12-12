'use strict';
function steelmanCampaign(D,C,A){
 const ck=(x,m)=>{if(!x)throw Error(m)},taut=i=>[7,[2,i],[5,[2,i]]],out=[];
 function family(kind,n){
  if(kind==="taut"){let G=taut(n);for(let j=n-1;j>=1;j--)G=[6,taut(j),G];return [7,taut(0),G]}
  if(kind==="negative"){let F=[5,[2,n-1]];for(let j=n-2;j>=0;j--)F=[6,[5,[2,j]],F];return F}
  if(kind==="priority"){let F=[6,[2,n+1],[5,[2,n+1]]];for(let j=n;j>=1;j--)F=[6,[7,[2,j],[4]],F];return [7,[5,[2,0]],F]}
  throw Error("family");
 }
 for(const kind of ["taut","negative","priority"])for(const n of [1,2,3,4,8,16,32,64]){
  const w=C.encode(family(kind,n)),Q=C.lower(w),a=D.prefixTrace(Q,true,true),row={kind,n,L:w.length,priority:{full:a.assignments,trials:a.tries,partial:a.visits,probes:a.probes.length,pruned:a.pruned}};
  ck(a.found,"family witness");if(kind==="taut")ck(a.assignments===1&&a.visits===0&&a.tries<=Q.cols.length,"no syntax histories");
  if(kind==="negative"||kind==="priority")ck(a.visits<=4*n+8&&a.assignments<=4,"bounded family prefix");
  if(n<=8){let b=D.prefixTrace(Q,true,false);row.order={full:b.assignments,trials:b.tries,partial:b.visits,probes:b.probes.length};if(kind==="negative"){let c=D.reverseTrace(Q);ck(c.assignments===2**n,"reverse adverse family");row.reverse={full:c.assignments,trials:c.tries}}if(kind==="taut"&&n<=4){let groups=Q.N.map(n=>Q.cols.filter((_,v)=>Q.meta[v].node===n.id)),root=Q.meta.filter(m=>m.node===0),block=(g,j)=>g===0&&root[j].out===0;row.guard=A.ownerTrace(Q.rows,groups,block).tries;row.forward=A.ownerTrace(Q.rows,groups,block,true).tries}}
  out.push(row);
 }
 return out;
}
if(require.main===module)console.log(JSON.stringify(steelmanCampaign(require('./check_pnp_canonical_dense_search_20261210.js'),require('./check_pnp_canonical_cook_cover_20261210.js'),require('./check_pnp_dense_bank_macro_20261212.js')),null,2));
module.exports={steelmanCampaign};
