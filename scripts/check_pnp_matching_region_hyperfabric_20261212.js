'use strict';
// Research direction Johl Brown / DASHI; agent-assisted. Classical bipartite matching and bucket elimination. Positive original exact-one incidence reference only.
function solve(R,cols,width=10,cap=1e8){
 let work=0,evals=0,peak=0;
 const pay=(n=1)=>{work+=n;if(work>cap)throw Error("cap")};
 try{
  if(!Number.isInteger(R)||R<0||width<0||width>20)throw Error("input");
  const adj=Array.from({length:R},()=>[]),single=Array(R).fill(-1),ex=[],region=Array(R).fill(-1),par=Array(R).fill(-1),regs=[];
  for(let j=0;j<cols.length;j++){const c=cols[j];pay(1+c.length);
   if(c.some(r=>!Number.isInteger(r)||r<0||r>=R)||new Set(c).size!==c.length)throw Error("input");
   if(c.length===1)single[c[0]]=j;
   else if(c.length===2){adj[c[0]].push([c[1],j]);adj[c[1]].push([c[0],j]);}
   else if(c.length>2)ex.push(j);
  }
  for(let r=0;r<R;r++)if(region[r]<0){const id=regs.length,rows=[r];region[r]=id;par[r]=0;
   for(let i=0;i<rows.length;i++){let u=rows[i];pay(1+adj[u].length);for(const [v] of adj[u]){
    if(region[v]<0){region[v]=id;par[v]=1-par[u];rows.push(v);}
    else if(par[v]===par[u])throw Error("nonbipartite");
   }}regs.push({rows,scope:[],owned:new Map()});
  }
  for(const j of ex)for(const r of cols[j]){pay();const g=regs[region[r]];if(!g.owned.has(j)){g.owned.set(j,[]);g.scope.push(j);}g.owned.get(j).push(r);}
  function local(g,mask){
   evals++;const removed=new Set();pay(1+g.scope.length);
   for(let k=0;k<g.scope.length;k++)if(mask&(1<<k))for(const r of g.owned.get(g.scope[k])){pay();if(removed.has(r))return null;removed.add(r);}
   const A=[],B=[];for(const r of g.rows){pay();if(!removed.has(r))(par[r]===0?A:B).push(r);}
   const a=A.length,b=B.length,n=a+b,bi=new Map(B.map((r,i)=>[r,i])),edges=Array.from({length:n},()=>[]);
   for(let i=0;i<a;i++){for(const [v,j] of adj[A[i]]){pay();if(bi.has(v))edges[i].push([bi.get(v),j]);}if(single[A[i]]>=0)edges[i].push([b+i,single[A[i]]]);}
   for(let j=0;j<b;j++){if(single[B[j]]>=0)edges[a+j].push([j,single[B[j]]]);for(let i=0;i<a;i++){pay();edges[a+j].push([b+i,-1]);}}
   const mr=Array(n).fill(-1),ml=Array(n).fill(-1),chosen=Array(n).fill(-1);
   for(let root=0;root<n;root++){const prev=Array(n).fill(-1),edge=Array(n).fill(-1),visited=Array(n).fill(false),queue=[root];visited[root]=true;let end=-1;pay(3*n+1);
    for(let q=0;q<queue.length&&end<0;q++)for(const [v,j] of edges[queue[q]]){pay();if(prev[v]>=0)continue;prev[v]=queue[q];edge[v]=j;if(mr[v]<0){end=v;break;}if(!visited[mr[v]]){visited[mr[v]]=true;queue.push(mr[v]);}}
    if(end<0)return null;
    while(end>=0){pay();const u=prev[end],old=ml[u];mr[end]=u;ml[u]=end;chosen[u]=edge[end];end=old;}
   }return chosen.filter(j=>j>=0);
  }
  const empty=()=>({status:"EMPTY",work,evals,peak});
  let factors=[];
  for(const g of regs){peak=Math.max(peak,g.scope.length);if(g.scope.length>width)throw Error("local width");const values=[];for(let m=0;m<2**g.scope.length;m++)values.push(local(g,m)!==null);if(!values.some(Boolean))return empty();factors.push({scope:g.scope,values});}
  const active=new Set(ex),trail=[];
  function key(scope,all,mask){let k=0;for(let i=0;i<scope.length;i++){pay(1+all.length);if(mask&(1<<all.indexOf(scope[i])))k|=1<<i;}return k;}
  while(active.size){let best=-1,bound=null;
   for(const v of active){const s=new Set();for(const f of factors){pay(1+f.scope.length);if(f.scope.includes(v))for(const u of f.scope){pay();if(u!==v)s.add(u);}}if(bound===null||s.size<bound.length){best=v;bound=[...s];}}
   peak=Math.max(peak,bound.length+1);if(bound.length+1>width)throw Error("join width");
   const bucket=factors.filter(f=>f.scope.includes(best));pay(factors.length);factors=factors.filter(f=>!f.scope.includes(best));pay(factors.length);
   const all=[...bound,best],values=[],choice=[];
   for(let m=0;m<2**bound.length;m++){let b=-1;for(let t=0;t<2;t++){pay();if(bucket.every(f=>{pay();return f.values[key(f.scope,all,m|(t<<bound.length))];})){b=t;break;}}values.push(b>=0);choice.push(b);}
   if(!values.some(Boolean))return empty();factors.push({scope:bound,values});trail.push({best,bound,choice});active.delete(best);
  }
  const bits=new Map(),witness=[];
  for(const {best,bound,choice} of trail.reverse()){let m=0;for(let i=0;i<bound.length;i++){pay();if(bits.get(bound[i]))m|=1<<i;}const b=choice[m];if(b<0)throw Error("reopen");bits.set(best,b);if(b)witness.push(best);}
  for(const g of regs){let m=0;for(let i=0;i<g.scope.length;i++){pay();if(bits.get(g.scope[i]))m|=1<<i;}const w=local(g,m);if(w===null)throw Error("reopen");witness.push(...w);}
  const counts=Array(R).fill(0);for(const j of witness)for(const r of cols[j]){pay();counts[r]++;}
  pay(R+cols.length);if(counts.some(x=>x!==1)||new Set(witness).size!==witness.length)throw Error("replay");
  return {status:"WITNESS",witness,work,evals,peak,regions:regs.length};
 }catch(e){if(["cap","input","nonbipartite","local width","join width"].includes(e.message))return {status:"UNKNOWN",reason:e.message,work,evals,peak};throw e;}
}
function campaign(){
 let seed=369166;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const ck=(x,m)=>{if(!x)throw Error(m)};let checks=0,positive=0,negative=0,assignments=0;
 for(let t=0;t<750;t++){const R=1+rng(8),split=Math.floor(R/2),cols=[],C=rng(13);
  for(let j=0;j<C;j++){let c;const mode=rng(4);
   if(mode===0)c=[rng(R)];else if(mode===1&&split)c=[rng(split),split+rng(R-split)];
   else if(mode===2&&R>=3){c=[];while(c.length<3){let r=rng(R);if(!c.includes(r))c.push(r);}}else c=[];cols.push(c);
  }
  let any=false;for(let m=0;m<2**cols.length;m++){const a=Array(R).fill(0);for(let j=0;j<cols.length;j++)if(m&(1<<j))for(const r of cols[j])a[r]++;if(a.every(x=>x===1))any=true;assignments++;}
  const z=solve(R,cols,12);ck(z.status===(any?"WITNESS":"EMPTY"),"differential "+JSON.stringify({R,cols,z,any}));checks++;if(any)positive++;else negative++;
 }
 const dense=[];
 for(const k of [4,8,16,32]){const blocks=12,cols=[],W=2*k+1;
  for(let g=0;g<blocks;g++)for(let a=0;a<k;a++)for(let b=0;b<k+1;b++)cols.push([g*W+a,g*W+k+b]);
  for(let g=0;g<blocks;g+=3)cols.push([g*W+k,(g+1)*W+k,(g+2)*W+k]);
  for(let g=1;g<blocks-2;g+=3)cols.push([g*W+k+1,(g+1)*W+k+1,(g+2)*W+k+1]);
  const z=solve(blocks*W,cols);ck(z.status==="WITNESS","dense");
  dense.push({k,rows:blocks*W,columns:cols.length,work:z.work,evals:z.evals,peak:z.peak,regions:z.regions});
 }
 ck(solve(3,[[0,1],[1,2],[0,2]]).reason==="nonbipartite","odd refusal");
 ck(solve(3,[[0,1,2]],0).reason==="local width","width refusal");ck(solve(3,[[0,1,2]],10,0).reason==="cap","cap refusal");
 return {checks,positive,negative,assignments,dense,refusals:3};
}
function frontierCampaign(solve){
 const growth=[];
 for(const blocks of [12,24,48,96,192]){
  const k=8,W=2*k+1,cols=[];
  for(let g=0;g<blocks;g++)for(let a=0;a<k;a++)for(let b=0;b<k+1;b++)cols.push([g*W+a,g*W+k+b]);
  for(let g=0;g<blocks;g+=3)cols.push([g*W+k,(g+1)*W+k,(g+2)*W+k]);
  for(let g=1;g<blocks-2;g+=3)cols.push([g*W+k+1,(g+1)*W+k+1,(g+2)*W+k+1]);
  const z=solve(blocks*W,cols);if(z.status!=="WITNESS")throw Error(JSON.stringify(z));
  growth.push({blocks,exceptions:cols.length-blocks*k*(k+1),rows:blocks*W,columns:cols.length,work:z.work,evals:z.evals,peak:z.peak});
 }
 // Exact raw incidence generator from cutModularCampaign, held-out six cases.
 let seed=1342026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const original=[];
 for(const k of [40,48,64])for(let t=0;t<2;t++){
  let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};
  for(let i=0;i<k;i++)add([i,k+i,2*k+i]);while(T.length<6*k)add([rnd(k),k+rnd(k),2*k+rnd(k)]);
  for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
  const C=Array.from({length:3*k},()=>[]);for(let j=0;j<T.length;j++)for(let v of T[j])C[v].push(j);
  const z=solve(3*k,T);if(z.status!=="UNKNOWN")throw Error("expected admission boundary");
  const a=Array.from({length:T.length},()=>new Set());for(const c of C)for(const u of c)for(const v of c)if(u!==v)a[u].add(v);
  const live=new Set(T.map((_,i)=>i));let peak=0;
  while(live.size){let b=-1;for(const v of live)if(b<0||a[v].size<a[b].size)b=v;const ns=[...a[b]];peak=Math.max(peak,ns.length+1);for(const u of ns){a[u].delete(b);for(const v of ns)if(u!==v)a[u].add(v)}live.delete(b)}
  original.push({k,t,columns:T.length,rows:3*k,maxScope:Math.max(...C.map(c=>c.length)),greedyBag:peak,status:z.status,reason:z.reason,work:z.work});
 }return {growth,original};
}
if(require.main===module) console.log(JSON.stringify({...campaign(),...frontierCampaign(solve)},null,2));
module.exports={solve,campaign,frontierCampaign};
