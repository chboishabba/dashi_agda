// Section102: recursive component-local backdoor depth, original verification.
function campaign(K,M){
 const ck=(x,m)=>{if(!x)throw Error(m||"component")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=102371,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},checks=0,extra=0,refusals=0,rows=[];
 for(let n=1;n<=7;n++)for(let t=0;t<30;t++){let F=seq(rnd(3*n+1)).map(()=>{let S=new Set(),d=1+rnd(Math.min(n,3));while(S.size<d)S.add(1+rnd(n));return [...S].map(i=>rnd(2)?i:-i)});
 for(let r=0;r<=Math.min(3,n);r++){let a=K.solve(n,F,r,new M.Work(30000000)),b=K.solve(n,F,r,new M.Work(30000000),false,true);ck(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN");if(a.status==="WITNESS")ck(b.status==="WITNESS","weak cover");if(b.status==="WITNESS"){ck(M.valid(F,BigInt(b.witness)));if(a.status!=="WITNESS")extra++}checks++;ck(K.solve(n,F,r,new M.Work(0),false,true).status==="UNKNOWN");refusals++}}
 // Connected original sources with pairwise disjoint ternary obligations
 // and one common articulation. Either selector value leaves binary
 // bridge clauses and independent width-three local components.
 for(let g of [4,8,16,32,64]){let n=1+4*g,F=[];for(let j=0;j<g;j++){let [a,b,c,d]=seq(4).map(i=>2+4*j+i),s=rnd(2)?1:-1,t=rnd(2)?1:-1,u=rnd(2)?1:-1,v=rnd(2)?1:-1;
  F.push([s*a,t*b,u*c],[1,-s*a,v*d],[-1,-s*a,v*d]);}
  let x=K.solve(n,F,2,new M.Work(50000000)),y=K.solve(n,F,2,new M.Work(50000000),false,true);
  ck(y.status==="WITNESS"&&M.valid(F,BigInt(y.witness))&&y.depth<=2,"factor "+JSON.stringify({g,y}));
  ck(x.status!=="WITNESS","global depth unexpectedly sufficient");
  rows.push({g,n,globalWeakLower:g,old:x.status,oldWork:x.work,new:y.status,newWork:y.work,depth:y.depth,stats:y.stats});
 }
 return {checks,extra,refusals,rows}
}
module.exports=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_section101_weak_backdoor_20261202.js')(M),M),null,2))}
