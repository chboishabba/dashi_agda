'use strict';
// Johl Brown / DASHI. Original boundary-conditioned two-origin packing.
// Classical bipartite matching; domain-specific costed pullback and paths.
// All costs and seam residuals refer to original integer payments.
const Bidi=require("./check_pnp_bidi_partition_synthesis_20261214.js");
const ck=(v,m)=>{if(!v)throw Error(m)};
function prepare(S,L,R,pay=()=>{}){
 let la=Bidi.replay(S,L,pay),ra=Bidi.replay(S,R,pay),left=new Set(L),A=L.slice(),B=R.filter(i=>!left.has(i)),ai=new Map(A.map((i,j)=>[i,j])),bi=new Map(B.map((i,j)=>[i,j])),union=new Set(A.concat(B));pay(A.length+B.length);
 let adj=A.map(i=>{let b=new Set();for(let r of S.C[i]){pay();let j=bi.get(ra[r]);if(j!==undefined)b.add(j)}return [...b]});
 let p=new Int32Array(A.length).fill(-1),q=new Int32Array(B.length).fill(-1),seen=new Int32Array(B.length),epoch=0;
 function aug(i,p,q,db){pay();for(let j of adj[i]){pay();if(db[j]||seen[j]===epoch)continue;seen[j]=epoch;if(q[j]<0||aug(q[j],p,q,db)){p[i]=j;q[j]=i;return true}}return false}
 let matching=0,empty=new Uint8Array(B.length);for(let i=0;i<A.length;i++){epoch++;if(aug(i,p,q,empty))matching++}
 let optimum=A.length+B.length-matching;
 function blockers(c){let a=new Set(),b=new Set();for(let r of S.C[c]){pay();let i=ai.get(la[r]),j=bi.get(ra[r]);if(i!==undefined)a.add(i);if(j!==undefined)b.add(j)}return {a:[...a],b:[...b]}}
 // Surviving original matching provides a certified upper bound on
 // the conditional packing before doing any further augmentation.
 function bound(a,b){let db=new Set(b),removed=0;for(let i of a){pay();if(p[i]>=0)removed++}let da=new Set(a);for(let j of b){pay();if(q[j]>=0&&!da.has(q[j]))removed++}return optimum-a.length-b.length+removed}
 function conditioned(D,trace=false,known=null){
  let a=new Set(),b=new Set(),rows=new Set();
  for(let c of D){pay();ck(!union.has(c),"boundary outside original origins");for(let r of S.C[c]){pay();ck(!rows.has(r),"boundary disjoint");rows.add(r)}let z=known?.get(c)??blockers(c);for(let i of z.a)a.add(i);for(let j of z.b)b.add(j)}
  let da=new Uint8Array(A.length),db=new Uint8Array(B.length),P=p.slice(),Q=q.slice(),m=matching;pay(A.length+B.length);
  for(let i of a){pay();da[i]=1;if(P[i]>=0){Q[P[i]]=-1;P[i]=-1;m--}}
  for(let j of b){pay();db[j]=1;if(Q[j]>=0){P[Q[j]]=-1;Q[j]=-1;m--}}
  for(let i=0;i<A.length;i++){pay();if(!da[i]&&P[i]<0){epoch++;if(aug(i,P,Q,db))m++}}
  let size=A.length+B.length-a.size-b.size-m,loss=optimum-size;
  if(!trace)return {size,loss,total:size+D.length};
  let zl=new Uint8Array(A.length),zr=new Uint8Array(B.length),queue=[];
  for(let i=0;i<A.length;i++){pay();if(!da[i]&&P[i]<0){zl[i]=1;queue.push(i)}}
  for(let t=0;t<queue.length;t++){let i=queue[t];for(let j of adj[i]){pay();if(db[j]||P[i]===j||zr[j])continue;zr[j]=1;ck(Q[j]>=0,"conditioned maximum");if(!zl[Q[j]]){zl[Q[j]]=1;queue.push(Q[j])}}}
  let leftPath=A.filter((_,i)=>!da[i]&&zl[i]),rightPath=B.filter((_,j)=>!db[j]&&!zr[j]);pay(A.length+B.length);
  let cover=A.filter((_,i)=>!da[i]&&!zl[i]).length+B.filter((_,j)=>!db[j]&&zr[j]).length;ck(cover===m&&leftPath.length+rightPath.length===size,"conditioned dual");
  for(let i=0;i<A.length;i++)if(!da[i])for(let j of adj[i]){pay();if(!db[j])ck(!zl[i]||zr[j],"conditioned edge covered")}
  let chosen=leftPath.concat(rightPath,D),actual=Bidi.replay(S,chosen,pay),lp=Bidi.replay(S,leftPath,pay),rp=Bidi.replay(S,rightPath,pay),bp=Bidi.replay(S,D,pay),seam=[];
  for(let r=0;r<S.n;r++){pay();let l=Number(lp[r]>=0),b=Number(bp[r]>=0),rr=Number(rp[r]>=0),residual=1-l-b-rr;ck(residual>=0&&Number(actual[r]<0)===residual,"integer seam replay");
   seam.push({row:r,left:l,meet:b,right:rr,residual,signLeft:l-Number(la[r]>=0),signRight:rr-Number(ra[r]>=0),zero:residual===0})}
  return {size,loss,total:chosen.length,chosen,leftPath,rightPath,meetPath:D.slice(),seam,matching:m}
 }
 return {S,A,B,union,optimum,blockers,bound,conditioned}
}
// Search only the declared boundary family, using conditional cost
// of the entire two-origin fibre, NOT the unconditioned optimum phase.
function pull(S,L,R,cap=100000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},queries=0,bounds=0,pairs=0,lossy=0,candidates=0,best=null;
 const result=(status,extra={})=>({status,work,queries,bounds,pairs,lossy,candidates,...extra});
 try{
  let F=prepare(S,L,R,pay),base=F.conditioned([],true),K=opt.maxExtra??2,known=new Map(),valid=[],baseHoles=new Set(base.seam.filter(s=>s.residual).map(s=>s.row));
  let outside=opt.outside??S.C.map((_,i)=>i);pay(outside.length);
  // Ordering only: outstanding original zero-modes first.
  let score=new Map();for(let i of outside){pay();score.set(i,S.C[i].reduce((s,r)=>s+Number(baseHoles.has(r)),0))}
  outside=outside.slice().sort((a,b)=>{pay();return score.get(b)-score.get(a)||a-b});
  for(let c of outside){pay();if(F.union.has(c))continue;let z=F.blockers(c);known.set(c,z);bounds++;if(F.optimum-F.bound(z.a,z.b)>=K)continue;
   queries++;let q=F.conditioned([c],false,known);if(q.loss>=K)continue;valid.push({c,loss:q.loss,z});candidates++;
   if(q.total>F.optimum){best=[c];if(opt.first!==false)break}
  }
  if(!best&&K>=2)outer:for(let i=0;i<valid.length;i++)for(let j=i+1;j<valid.length;j++){
   let u=valid[i],v=valid[j];pay();pairs++;if(S.C[u.c].some(r=>S.C[v.c].includes(r)))continue;let a=[...new Set(u.z.a.concat(v.z.a))],b=[...new Set(u.z.b.concat(v.z.b))];bounds++;if(F.optimum-F.bound(a,b)>=2)continue;
   queries++;let q=F.conditioned([u.c,v.c],false,known);if(q.total>F.optimum){best=[u.c,v.c];lossy=Number(q.loss>0);break outer}
  }
  if(best){let q=F.conditioned(best,true,known);ck(q.total>F.optimum,"strict destination");return result("POINT",{...q,base:F.optimum,gain:q.total-F.optimum})}
  return result("REFUSED",{base:F.optimum})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function campaign(){
 let seed=369422,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,conditional:0,pulls:0,hits:0,lossy:0,caps:0};
 for(let t=0;t<600;t++){let n=3+rnd(9),m=1+rnd(11),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),F=prepare(S,L,R),U=[...F.union],O=C.map((_,i)=>i).filter(i=>!F.union.has(i)),best=F.optimum;
  let D=[[]];for(let i of O){D.push([i]);for(let j of O)if(i<j&&C[i].every(r=>!C[j].includes(r)))D.push([i,j])}
  for(let d of D){let opt=0;for(let a=0;a<2**U.length;a++){T.subsets++;let rows=new Set(d.flatMap(i=>C[i])),k=0,ok=true;for(let j=0;j<U.length;j++)if(a>>j&1){k++;for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}}if(ok)opt=Math.max(opt,k)}
   let z=F.conditioned(d,true);ck(z.size===opt&&z.total===opt+d.length,"conditioned optimum oracle");best=Math.max(best,z.total);T.conditional++;
  }
  let z=pull(S,L,R,1e7);ck(z.status!=="UNKNOWN"&&(z.status==="POINT")===(best>F.optimum),"bounded boundary acquisition");if(z.status==="POINT"){T.hits++;T.lossy+=z.lossy}if(z.work>0){ck(pull(S,L,R,z.work-1).status==="UNKNOWN","pants cap");T.caps++}T.sources++;T.pulls++
 }return T
}
module.exports={prepare,pull,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
