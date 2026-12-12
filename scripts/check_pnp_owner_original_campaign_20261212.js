'use strict';
function ownerIngressCampaign(S,L){
 const ck=(x,m)=>{if(!x)throw Error(m)},valid=(F,x)=>F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0)));
 let seed=369182;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let stats={cases:0,assignments:0,positive:0,negative:0,witness:0,unknown:0,caps:0},dense=[];
 for(let t=0;t<500;t++){
  let n=1+rnd(9),F=[];
  for(let r=0,R=rnd(9);r<R;r++){let c=[];for(let i=1;i<=n;i++)if(rnd(2))c.push(i);if(!c.length)c=[1];F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  if(t%7===0)F.push([1],[-1]);if(t%11===0)F.push([1,-n]);
  let want=false;for(let x=0;x<2**n;x++){if(valid(F,Array.from({length:n},(_,i)=>x>>i&1)))want=true;stats.assignments++}
  const q=S.originalWitness(n,F,1e7,L);ck(q.work<=1e7&&["WITNESS","UNKNOWN"].includes(q.status),"admission");
  if(q.status==="WITNESS"){ck(want&&valid(F,q.witness),"original replay");const a=S.originalWitness(n,F,q.work-1,L),b=S.originalWitness(n,F,q.work,L);ck(a.status==="UNKNOWN"&&b.status==="WITNESS"&&b.witness.join()===q.witness.join(),"exact cap");stats.caps++}
  stats.cases++;stats[want?"positive":"negative"]++;stats[q.status==="WITNESS"?"witness":"unknown"]++;
 }
 const arm={rootAfter:128,maxRows:0,period:1,probes:1,retain:0};
 for(const a of S.fixtureSources()){
  for(let g=0;g<3;g++){
   let F=a.F,n=a.n;
   if(g){const perm=Array.from({length:n},(_,i)=>i+1);for(let i=n-1;i>1;i--){let j=1+rnd(i);[perm[i],perm[j]]=[perm[j],perm[i]]}F=F.map(c=>c.map(l=>Math.sign(l)*perm[Math.abs(l)-1]))}
   let p=S.originalWitness(n,F,8e7,L),q=S.originalWitness(n,F,8e7,L,arm);ck(p.status==="WITNESS"&&q.status==="WITNESS"&&valid(F,p.witness)&&valid(F,q.witness),"dense original replay");
   dense.push({k:a.k,t:a.t,g,base:p.work,delayed:q.work,root:q.rootWitness,nodes:q.nodes,normalization:q.normalization,ingress:q.ingress});
  }
 }
 for(const [F,n] of [[[[1,2]],2],[[[1,-2]],2],[[[1],[-1]],1]])ck(S.originalWitness(n,F,10000,L).status==="UNKNOWN","unsupported/contradiction not published");
 return {stats,dense};
}
if(require.main===module)console.log(JSON.stringify(ownerIngressCampaign(require('./check_pnp_owner_partition_repair_20261210.js'),require('./check_pnp_ndim_boundary_fabric_20261210.js')),null,2));
module.exports={ownerIngressCampaign};
