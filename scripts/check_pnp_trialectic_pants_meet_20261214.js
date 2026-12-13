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

// Exact known-boundary completion of two retained packing origins
// plus an arbitrary third original support bank. No fixed exterior.
// The boundary is the path of ORIGINAL column decisions; its row
// payment mask is pulled into both origin fibres. Unit consequences
// propagate backwards through every original row posting.
// When the third support is gone, use the exact two-origin lift.
function bankMeet(S,L,R,third,cap=200000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},nodes=0,forced=0,pairQueries=0,pairExits=0,pairRefusals=0,branches=0,best=0;
 const {n,C}=S,m=C.length,result=(status,extra={})=>({status,work,nodes,forced,pairQueries,pairExits,pairRefusals,branches,best,...extra});
 try{
  ck(n%3===0,"uniform source");Bidi.replay(S,L,pay);Bidi.replay(S,R,pay);
  let a=new Set(L),b=new Set(R.filter(i=>!a.has(i))),U=[...new Set([...L,...R,...third])],post=Array.from({length:n},()=>[]),active=new Uint8Array(m),live=new Uint8Array(n).fill(1),kind=new Uint8Array(m),left=0,right=0,extra=0;pay(n+m+U.length);
  for(let i of U){pay();ck(i>=0&&i<m,"original bank id");active[i]=1;kind[i]=a.has(i)?1:b.has(i)?2:3;if(kind[i]===1)left++;else if(kind[i]===2)right++;else extra++;for(let r of C[i]){pay();post[r].push(i)}}
  let deg=Int32Array.from(post,q=>q.length),buckets=Array.from({length:Math.max(0,...post.map(p=>p.length))+1},()=>new Set()),chosen=[],trail=[],remaining=n;for(let r=0;r<n;r++){pay();buckets[deg[r]].add(r)}
  function remove(i){pay();if(!active[i])return;active[i]=0;trail.push(i);if(kind[i]===1)left--;else if(kind[i]===2)right--;else extra--;for(let r of C[i]){pay();if(live[r])buckets[deg[r]].delete(r);deg[r]--;if(live[r])buckets[deg[r]].add(r)}}
  function select(i){ck(active[i],"boundary choice");pay();chosen.push(i);for(let r of C[i]){pay();ck(live[r],"boundary disjoint");live[r]=0;buckets[deg[r]].delete(r);remaining--;trail.push(-r-1)}for(let r of C[i])for(let j of post[r])remove(j)}
  function undo(t,c){while(trail.length>t){let i=trail.pop();pay();if(i<0){let r=-i-1;live[r]=1;remaining++;buckets[deg[r]].add(r)}else{active[i]=1;if(kind[i]===1)left++;else if(kind[i]===2)right++;else extra++;for(let r of C[i]){pay();if(live[r])buckets[deg[r]].delete(r);deg[r]++;if(live[r])buckets[deg[r]].add(r)}}}chosen.length=c}
  function pair(){
   let LL=L.filter(i=>{pay();return active[i]}),RR=R.filter(i=>{pay();return active[i]&&!a.has(i)});pairQueries++;
   let z=Bidi.join(S,LL,RR,pay);if(z.X.length*3===remaining){pairExits++;return {witness:chosen.concat(z.X),leftPath:z.X.filter(i=>a.has(i)),rightPath:z.X.filter(i=>b.has(i)),meetPath:chosen.slice()}}
   if(!extra||3*(z.X.length+extra)<remaining){pairRefusals++;return {dead:true}}
   return {open:true}
  }
  function dfs(){pay();nodes++;let t=trail.length,c=chosen.length;
   let row=-1,d=0;
   for(;;){
    best=Math.max(best,chosen.length);
    if(!remaining)return {witness:chosen.slice(),leftPath:[],rightPath:[],meetPath:chosen.slice()};
    for(d=0;d<buckets.length;d++){pay();if(buckets[d].size){row=buckets[d].values().next().value;break}}
    if(!d||3*(left+right+extra)<remaining){undo(t,c);return null}
    if(d!==1)break;
    let i=post[row].find(j=>{pay();return active[j]});ck(i!==undefined,"boundary unit");forced++;select(i)
   }
   // Query the whole remaining pair only if its cardinality bound
   // could be productive, or if it is the exact terminal carrier.
   if(!extra||(extra<=(opt.pairThreshold??8)&&3*(left+right)>=remaining)){
    let z=pair();if(z.witness)return z;if(z.dead){undo(t,c);return null}
   }
   // Select the most constrained original row. Prefer, among equal
   // degrees, a row whose supply includes fewer third-bank choices.
   let rr=row,minExtra=Infinity;
   for(let r of buckets[d]){pay();let count=0;for(let i of post[r]){pay();if(active[i]&&kind[i]===3)count++}if(count<minExtra){minExtra=count;rr=r}if(!count)break}
   let options=post[rr].filter(i=>{pay();return active[i]});options.sort((i,j)=>{pay();return Number(kind[i]===3)-Number(kind[j]===3)||i-j});
   let mid=trail.length,cm=chosen.length;
   for(let i of options){branches++;select(i);let z=dfs();if(z)return z;undo(mid,cm)}
   undo(t,c);return null
  }
  let z=dfs();if(!z)return result("REFUSED");
  let out=z.witness,rr=Bidi.replay(S,out,pay);ck(out.length*3===n&&rr.every(i=>i>=0),"original meet full replay");
  // Original split retained: the path may commit either origin or
  // third-bank columns. It is not a privileged fixed exterior.
  let own=[[],[],[]];for(let i of out){pay();own[kind[i]-1].push(i)}
  return result("WITNESS",{chosen:out,paths:own,boundary:z.meetPath,pairPaths:[z.leftPath,z.rightPath]})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function bankMeetCampaign(){
 let seed=369978,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0,pairQueries:0,pairExits:0};
 for(let t=0;t<700;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),third=C.map((_,i)=>i).filter(()=>rnd(2)),U=[...new Set(L.concat(R,third))],hit=false;
  for(let a=0;a<2**U.length;a++){T.subsets++;let rows=new Set(),ok=true;for(let j=0;j<U.length;j++)if(a>>j&1)for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}if(ok&&rows.size===n)hit=true}
  let z=bankMeet(S,L,R,third,1e7);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"bank meet oracle");if(hit)T.hits++;else T.refused++;
  T.pairQueries+=z.pairQueries;T.pairExits+=z.pairExits;if(z.work){ck(bankMeet(S,L,R,third,z.work-1).status==="UNKNOWN","bank meet cap");T.caps++}T.sources++
 }return T
}

module.exports={prepare,pull,campaign,bankMeet,bankMeetCampaign};
if(require.main===module)console.log(JSON.stringify({conditioned:campaign(),bank:bankMeetCampaign()}));
