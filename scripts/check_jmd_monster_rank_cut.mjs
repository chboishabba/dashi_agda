import {readFileSync} from "node:fs";
const enc=readFileSync(new URL("./fixtures/jmd_monster_prime_exponents.txt",import.meta.url),"utf8").trim();
if(enc.length!==5820)throw Error("fixture length");
const V=Array.from({length:194},(_,i)=>Array.from({length:15},(_,j)=>Number(enc.slice(i*30+j*2,i*30+j*2+2))));

// Unit-grid directed Steiner acquisition; original record IDs are never deduplicated in replay.
const rank=v=>v.reduce((a,b)=>a+b,0),key=v=>v.join(","),meet=(a,b)=>a.map((x,j)=>Math.min(x,b[j])),le=(a,b)=>a.every((x,j)=>x<=b[j]);
const uniq=rows=>[...new Map(rows.map(v=>[key(v),v])).values()];
function hierarchy(rows){
 const U=uniq(rows),N=U.length,nodes=U.map(v=>({v,kids:[],n:1})),live=nodes.map(()=>true),bins=Array.from({length:Math.max(...U.map(rank))+1},()=>[]);
 let scores=0,pops=0,stale=0,high=0,heapComparisons=0;
 const less=(a,b)=>{heapComparisons++;return a.i!==b.i?a.i<b.i:a.j<b.j};
 function insert(i,j){let m=meet(nodes[i].v,nodes[j].v),w=rank(m);scores++;high=Math.max(high,w);let a=bins[w],k=a.length;a.push({i,j,m});while(k){let p=(k-1)>>1;if(!less(a[k],a[p]))break;[a[k],a[p]]=[a[p],a[k]];k=p}}
 function pop(a){let x=a[0],z=a.pop();if(a.length){a[0]=z;let i=0;for(;;){let l=2*i+1,r=l+1,b=i;if(l<a.length&&less(a[l],a[b]))b=l;if(r<a.length&&less(a[r],a[b]))b=r;if(b===i)break;[a[i],a[b]]=[a[b],a[i]];i=b}}return x}
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)insert(i,j);
 for(let n=N;n>1;n--){let e;for(;;){while(!bins[high].length)high--;e=pop(bins[high]);pops++;if(live[e.i]&&live[e.j])break;stale++}live[e.i]=live[e.j]=false;let k=nodes.length,a=nodes[e.i],b=nodes[e.j];nodes.push({v:e.m,kids:[a,b],n:a.n+b.n});live.push(true);for(let i=0;i<k;i++)if(live[i])insert(i,k)}
 return {root:nodes.at(-1),scores,coordinateMinima:scores*rows[0].length,pops,stale,heapComparisons}
}
function expand(rows,t){let d=rows[0].length,z=key(Array(d).fill(0)),p=new Map,selected=new Set;
 function emit(a,b){let v=a.slice(),x=key(v);for(let j=0;j<d;j++)while(v[j]<b.v[j]){v[j]++;let y=key(v);if(!p.has(y))p.set(y,[x,j]);x=y}for(let c of b.kids)emit(b.v,c)}
 emit(Array(d).fill(0),t);
 const words=rows.map(v=>{let x=key(v),u=Array(d).fill(0),w=[];while(x!==z){let [a,j]=p.get(x);selected.add(x);u[j]++;w.push(j);x=a;if(w.length>rank(v))throw Error("cycle")}if(key(u)!==key(v))throw Error("replay");return w.reverse()});
 return {edges:selected.size,words}
}
// Exact on the supplied finite terminal subset: enumerate each unordered bipartition once.
function exactHierarchy(U){let n=U.length,N=1<<n,M=new Array(N),F=new Int32Array(N),split=new Int32Array(N);let transitions=0;
 for(let s=1;s<N;s++){let bit=s&-s,i=31-Math.clz32(bit),rest=s^bit;M[s]=rest?meet(M[rest],U[i]):U[i];if(!rest)continue;let best=-1;for(let a=(s-1)&s;a;a=(a-1)&s){if(!(a&bit))continue;let b=s^a;if(!b)continue;transitions++;let c=F[a]+F[b]+rank(M[s]);if(c>best){best=c;split[s]=a}}F[s]=best}
 function build(s){let a=split[s];return {v:M[s],n:s.toString(2).replace(/0/g,"").length,kids:a?[build(a),build(s^a)]:[]}}
 return {root:build(N-1),cost:U.reduce((s,v)=>s+rank(v),0)-F[N-1],transitions}
}
function refine(t,limit,stats){if(!t.kids.length)return t;if(t.n<=limit){let U=[];function collect(a){if(!a.kids.length)U.push(a.v);else a.kids.forEach(collect)}collect(t);let e=exactHierarchy(U);stats.subproblems++;stats.transitions+=e.transitions;return e.root}return {...t,kids:t.kids.map(c=>refine(c,limit,stats))}}
function verifyCut(rows,layers){const U=uniq(rows);let seen=new Set,total=0;for(let {r,w} of layers){if(!Number.isInteger(r)||r<=0||seen.has(r))throw Error("bad rank");seen.add(r);for(let i=0;i<w.length;i++){if(!Number.isInteger(w[i])||!U[w[i]]||rank(U[w[i]])<r)throw Error("bad terminal");for(let j=0;j<i;j++)if(rank(meet(U[w[i]],U[w[j]]))>=r)throw Error("not separated")}total+=w.length}return total}
function cuts(rows){const U=uniq(rows),R=U.map(rank),M=U.map(a=>U.map(b=>rank(meet(a,b)))),layers=[];for(let r=1;r<=Math.max(...R);r++){let forced=U.map((_,i)=>i).filter(i=>R[i]===r),active=U.map((_,i)=>i).filter(i=>R[i]>r&&!forced.some(j=>le(U[j],U[i]))),best=[];for(let start of [-1,...active]){let C=start<0?[]:[start],A=active.filter(i=>i!==start&&(start<0||M[i][start]<r));while(A.length){let b=A[0],n=-1;for(let i of A){let s=A.filter(j=>j!==i&&M[i][j]<r).length;if(s>n){n=s;b=i}}C.push(b);A=A.filter(i=>i!==b&&M[i][b]<r)}if(C.length>best.length)best=C}layers.push({r,w:forced.concat(best)})}return {bound:verifyCut(rows,layers),layers}}
function oracle(rows){let d=rows[0].length,N=1<<d,required=1;for(let v of rows)required|=1<<v.reduce((s,x,i)=>s+(x<<i),0);let best=N;for(let m=1;m<(1<<N);m+=2){if((m&required)!==required)continue;let c=0,ok=true;for(let i=1;i<N;i++)if(m>>i&1){c++;if(!Array.from({length:d},(_,j)=>j).some(j=>(i>>j&1)&&(m>>(i^(1<<j))&1))){ok=false;break}}if(ok)best=Math.min(best,c)}return best}
function controls(){let n=0;for(let m=1;m<256;m++){let rows=Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1).map(i=>[i&1,i>>1&1,i>>2&1]);let e=exactHierarchy(rows),o=oracle(rows);if(e.cost!==o||expand(rows,e.root).edges!==o||cuts(rows).bound>o)throw Error("oracle");n++}let bad=[3,4,6,9].map(i=>Array.from({length:4},(_,j)=>i>>j&1));if(exactHierarchy(bad).cost!==5||oracle(bad)!==5||expand(bad,hierarchy(bad).root).edges!==6)throw Error("counterexample");return n+1}
function run(rows){const h=hierarchy(rows),base=expand(rows,h.root),l=cuts(rows);let trials=[];for(let limit of [8,10,12,14]){let stats={subproblems:0,transitions:0},t=refine(h.root,limit,stats),r=expand(rows,t);trials.push({limit,edges:r.edges,...stats})}return {base:base.edges,lower:l.bound,rankCounts:l.layers.map(x=>x.w.length),scores:h.scores,coordinateMinima:h.coordinateMinima,heapComparisons:h.heapComparisons,pops:h.pops,stale:h.stale,trials,records:rows.length,controls:controls()}}

const result=run(V);if(result.base!==1206||result.lower!==942||result.scores!==28561||result.controls!==256||result.trials.map(t=>t.edges).join(",")!=="1205,1203,1203,1197")throw Error("regression");console.log(JSON.stringify(result));
// Emit independently checkable witness indices and original-record paths on request.
if(process.argv.includes("--certificate")){const h=hierarchy(V),t=refine(h.root,14,{subproblems:0,transitions:0});console.log(JSON.stringify({cut:cuts(V).layers,paths:expand(V,t).words}));}


/* Retain each immutable contracted subtree when changing the boundary. */
function branchMove(rows,maxPass=32){
 let t=refine(hierarchy(rows).root,14,{subproblems:0,transitions:0}),checks=0,history=[],complete=false;
 function join(a,b){return {v:meet(a.v,b.v),n:a.n+b.n,kids:[a,b]}}
 const cache=new WeakMap;
 function score(t){if(!cache.has(t))cache.set(t,t.kids.length?rank(t.v)+score(t.kids[0])+score(t.kids[1]):0);return cache.get(t)}
 function nodes(t){return [t,...t.kids.flatMap(nodes)]}
 function remove(t,x){if(!t.kids.length)return t;let [a,b]=t.kids;if(a===x)return b;if(b===x)return a;let u=remove(a,x),v=remove(b,x);return a===u&&b===v?t:join(u,v)}
 function insert(t,x,y){if(t===y)return join(t,x);if(!t.kids.length)return t;let [a,b]=t.kids,u=insert(a,x,y),v=insert(b,x,y);return a===u&&b===v?t:join(u,v)}
 for(let it=0;it<maxPass;it++){let base=score(t),best=base,win=null;
  for(let x of nodes(t).slice(1)){let rem=remove(t,x);for(let y of nodes(rem)){checks++;let cand=insert(rem,x,y),s=score(cand);if(s>best){best=s;win=cand}}}
  if(!win){complete=true;break}t=win;history.push({gain:best-base,score:best,edges:expand(rows,t).edges})
 }return {t,history,checks,complete}
}
/* Certificate verifier: within each rank, separate groups cannot share a
   crossing. A triple with insufficient collective meet needs two. */
function verifyGroups(rows,layers){
 const U=uniq(rows);let seen=new Set,total=0;
 for(let {r,groups} of layers){if(!Number.isInteger(r)||r<=0||seen.has(r))throw Error("rank");seen.add(r);
  const used=new Set;
  for(let g of groups){if(g.length!==1&&g.length!==3)throw Error("group");let m;const local=new Set;
   for(let i of g){if(!Number.isInteger(i)||!U[i]||used.has(i)||local.has(i)||rank(U[i])<r)throw Error("terminal");local.add(i);m=m?meet(m,U[i]):U[i]}
   for(let i of g)for(let j of used)if(rank(meet(U[i],U[j]))>=r)throw Error("cross group");
   if(g.length===3&&rank(m)>=r)throw Error("triple shares");
   for(let i of g)used.add(i);total+=g.length===1?1:2;
  }
 }return total
}
function groupCuts(rows){
 const U=uniq(rows),R=U.map(rank),M=U.map(a=>U.map(b=>rank(meet(a,b)))),base=cuts(rows).layers,layers=[];let tests=0;
 for(let {r,w} of base){
  const W=w.filter(i=>R[i]>r),forced=w.filter(i=>R[i]===r),A=U.map((_,i)=>i).filter(i=>R[i]>r&&!w.includes(i)&&!forced.some(j=>M[i][j]>=r)),opts=A.map(i=>W.filter(j=>M[i][j]>=r)),options=[];
  for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){tests++;if(opts[i].length===1&&opts[j].length===1&&opts[i][0]===opts[j][0]&&rank(meet(meet(U[A[i]],U[A[j]]),U[opts[i][0]]))<r)options.push([opts[i][0],A[i],A[j]])}
  let best=[];
  for(let start=-1;start<options.length;start++){
   let chosen=start<0?[]:[options[start]];
   for(let g of options)if(chosen.every(h=>g.every(i=>h.every(j=>i!==j&&M[i][j]<r))))chosen.push(g);
   if(chosen.length>best.length)best=chosen
  }
  let replaced=new Set(best.map(g=>g[0]));layers.push({r,groups:[...w.filter(i=>!replaced.has(i)).map(i=>[i]),...best]});
 }
 return {bound:verifyGroups(rows,layers),layers,tests}
}
function groupControls(){let count=0;for(let m=1;m<256;m++){let rows=Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1).map(i=>[i&1,i>>1&1,i>>2&1]);let x=groupCuts(rows);if(x.bound>oracle(rows))throw Error("cut oracle");count++}
 const triple=[[1,1,0],[1,0,1],[0,1,1]];
 if(verifyGroups(triple,[{r:1,groups:[[0,1,2]]}])!==2||oracle(triple)!==5)throw Error("triple");
 for(const bad of [[{r:1,groups:[[0,0,1]]}],[{r:1,groups:[[0],[1]]}],[{r:1,groups:[[0]]},{r:1,groups:[[0]]}]]){
  let refused=false;try{verifyGroups(triple,bad)}catch{refused=true}if(!refused)throw Error("invalid certificate accepted")
 }return count+1
}
const g=groupCuts(V),b=branchMove(V),upper=expand(V,b.t),controls2=groupControls();
if(g.bound!==959||upper.edges!==1170||!b.complete||controls2!==256||b.history.length!==17)throw Error("coupled regression");
console.log(JSON.stringify({lower:g.bound,upper:upper.edges,records:upper.words.length,triples:g.layers.reduce((s,x)=>s+x.groups.filter(g=>g.length===3).length,0),tests:g.tests,history:b.history,checks:b.checks,complete:b.complete,controls:controls2}));
if(process.argv.includes("--group-certificate"))console.log(JSON.stringify({cut:g.layers,paths:upper.words}));


/* Exact adjacent rank transfer for finite binary cubes.
   A boundary mask retains the actual selected vertices, not just its size.
   Every selected current vertex must have a selected immediate predecessor. */
function rankTransfer(rows){
 const d=rows[0].length;if(d>4)throw Error("binary transfer cap");
 const N=1<<d,pc=x=>x.toString(2).replace(/0/g,"").length;
 let T=rows.map(v=>v.reduce((s,x,i)=>s+(x<<i),0)),required=1;
 for(let t of T)required|=1<<t;
 let dp=new Map([[1,0]]),independent=0,transitions=0,states=0,layerMin=[];
 for(let r=1;r<=d;r++){
  const L=Array.from({length:N},(_,i)=>i).filter(i=>pc(i)===r),opts=[];
  for(let m=0;m<(1<<L.length);m++){
   let mask=0,c=0;for(let i=0;i<L.length;i++)if(m>>i&1){mask|=1<<L[i];c++}
   if(L.some(i=>(required>>i&1)&&!(mask>>i&1)))continue;
   if(T.some(t=>pc(t)>=r&&!L.some(i=>(mask>>i&1)&&(i&t)===i)))continue;
   opts.push({mask,c})
  }
  let min=Math.min(...opts.map(x=>x.c));independent+=min;layerMin.push(min);
  const next=new Map;
  for(let {mask,c} of opts)for(let [p,old] of dp){transitions++;
   if(L.some(i=>(mask>>i&1)&&!Array.from({length:d},(_,j)=>j).some(j=>(i>>j&1)&&(p>>(i^(1<<j))&1))))continue;
   let val=old+c;if(!next.has(mask)||val<next.get(mask))next.set(mask,val);
  }
  states+=next.size;dp=next;
 }
 return {exact:Math.min(...dp.values()),independent,layerMin,transitions,states}
}
function transferControls(){let n=0,gaps=0,witness=null;
 for(let m=1;m<256;m++){let rows=Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1).map(i=>[i&1,i>>1&1,i>>2&1]);let q=rankTransfer(rows);if(q.exact!==oracle(rows)||q.independent>q.exact)throw Error("transfer oracle");if(q.exact>q.independent){gaps++;if(!witness)witness={rows,...q}}n++}
 // Find a 4-cube counterexample to independent layer minima, if needed.
 if(!witness){for(let m=1;m<65536;m++){let rows=Array.from({length:16},(_,i)=>i).filter(i=>m>>i&1).map(i=>[i&1,i>>1&1,i>>2&1,i>>3&1]);if(rows.length>5)continue;let q=rankTransfer(rows);if(q.exact>q.independent){if(q.exact!==oracle(rows))throw Error("4d oracle");witness={rows,...q};break}}}
 return {controls:n,gaps,witness}
}

const transfer=transferControls();if(transfer.controls!==255||!transfer.witness)throw Error("transfer regression");console.log(JSON.stringify({transfer}));


/* Rank-local complete support quotient. A resource refusal is never exact. */
function popcount(x){let n=0;while(x){x&=x-1n;n++}return n}
function localizedSupport(U,r,cap=40000){
 const R=U.map(rank),F=U.map((_,i)=>i).filter(i=>R[i]===r),A=U.filter((v,i)=>R[i]>r&&!F.some(j=>le(U[j],v))),n=A.length,d=U[0].length;
 const full=(1n<<BigInt(n))-1n,B=A.map((_,i)=>1n<<BigInt(i));
 if(!n)return {r,n,forced:F.length,complete:true,masks:[],full,checks:0,peak:0};
 const thresholds=Array.from({length:d},(_,j)=>Array.from({length:Math.min(r,Math.max(0,...A.map(v=>v[j])))+1},(_,k)=>A.reduce((s,v,i)=>v[j]>=k?s|B[i]:s,0n)));
 let D=new Map([[full,0]]),out=new Set,checks=0,peak=1;
 const order=Array.from({length:d},(_,i)=>i).sort((i,j)=>thresholds[j].length-thresholds[i].length);
 for(let pos=0;pos<d;pos++){let j=order[pos],suffix=A.map(v=>order.slice(pos+1).reduce((s,k)=>s+v[k],0)),viable=Array.from({length:r+1},(_,need)=>suffix.reduce((s,v,i)=>v>=need?s|B[i]:s,0n));let N=new Map;
  for(let [s,z] of D)for(let k=0;k<thresholds[j].length;k++){checks++;let t=s&thresholds[j][k];if(!t)break;let v=z+k;if(v>=r){out.add(t);continue}t&=viable[r-v];if(t&&(N.get(t)??-1)<v)N.set(t,v)}
  D=N;peak=Math.max(peak,D.size);if(D.size+out.size>cap)return {r,n,complete:false,peak,out:out.size,checks}
 }
 const raw=[...out].map(s=>[s,popcount(s)]).sort((a,b)=>b[1]-a[1]),max=[];
 for(let [s,k] of raw)if(!max.some(t=>(s&t)===s))max.push(s);
 return {r,n,forced:F.length,complete:true,peak,raw:raw.length,max:max.length,checks,masks:max,full}
}
/* Exhaustive bounded set cover on a complete support family.
   Only a fully exhausted negative decision raises the lower bound. */
function coverSupport(s,lower,budget=15000){
 if(!s.complete)return {lower,complete:false,visits:0};
 let {masks,full,n,forced}=s;if(!n){if(lower>forced)throw Error("invalid prior lower");return {lower:forced,upper:forced,complete:true,visits:0}}
 const B=Array.from({length:n},(_,i)=>1n<<BigInt(i)),opts=B.map(b=>masks.filter(m=>m&b)),order=B.map((_,i)=>i).sort((i,j)=>opts[i].length-opts[j].length);
 const compatible=opts.map(a=>a.reduce((s,m)=>s|m,0n));
 let rem=full,upper=0;while(rem){let win=0n,k=0;for(let m of masks){let c=popcount(m&rem);if(c>k){k=c;win=m}}if(!win)throw Error("uncovered");rem&=~win;upper++}
 let visits=0,aborted=false,cert=Math.max(0,lower-forced),initial=upper+forced;
 if(cert>upper)throw Error("invalid prior lower");
 function decision(k){
  let memo=new Map;
  function dfs(rem,left){if(++visits>budget){aborted=true;return false}if(!rem)return true;if(!left)return false;
   if((memo.get(rem)??-1)>=left)return false;
   let pack=0,A=rem;for(let i of order)if(A&B[i]){pack++;A&=~compatible[i];if(pack>left){memo.set(rem,left);return false}}
   let i=order.find(i=>rem&B[i]),a=[...new Set(opts[i].map(m=>m&rem))].sort((a,b)=>popcount(b)-popcount(a)),max=[];
   for(let m of a){if(max.some(x=>(x&m)===m))continue;max.push(m);if(dfs(rem&~m,left-1))return true;if(aborted)return false}
   memo.set(rem,left);return false
  }
  return dfs(full,k)
 }
 while(cert<upper){if(decision(cert)){upper=cert;break}if(aborted)break;cert++}
 return {lower:cert+forced,upper:upper+forced,complete:cert===upper,visits,initial}
}
/* Rank-window cost via the existing subset hierarchy recurrence with
   clipped ranks. Components cannot share any vertex inside the window. */
function clippedHierarchy(rows,lo,hi){
 const n=rows.length;if(!n)return {cost:0,transitions:0};if(n>14)throw Error("regional cap");
 const N=1<<n,clip=r=>Math.max(0,Math.min(hi,r)-lo+1),M=new Array(N),F=new Int32Array(N);let transitions=0;
 for(let s=1;s<N;s++){let bit=s&-s,i=31-Math.clz32(bit),rest=s^bit;M[s]=rest?meet(M[rest],rows[i]):rows[i];if(!rest)continue;let best=-1;for(let a=(s-1)&s;a;a=(a-1)&s){if(!(a&bit)||a===s)continue;transitions++;best=Math.max(best,F[a]+F[s^a])}F[s]=best+clip(rank(M[s]))}
 return {cost:rows.reduce((s,v)=>s+clip(rank(v)),0)-F[N-1],transitions}
}
function separatedComponents(U,lo){let S=new Set(U.map((_,i)=>i).filter(i=>rank(U[i])>=lo)),C=[];while(S.size){let q=[S.values().next().value];S.delete(q[0]);for(let i of q)for(let j of S)if(rank(meet(U[i],U[j]))>=lo){S.delete(j);q.push(j)}C.push(q)}return C}
function clippedWindow(rows,lo,hi){let U=uniq(rows),C=separatedComponents(U,lo),cost=0,transitions=0;if(C.some(c=>c.length>14))return {complete:false};for(let c of C){let q=clippedHierarchy(c.map(i=>U[i]),lo,hi);cost+=q.cost;transitions+=q.transitions}return {complete:true,lo,hi,cost,transitions,components:C.length,max:Math.max(0,...C.map(c=>c.length))}}
function localRun(rows){
 const U=uniq(rows),g=groupCuts(rows),base=g.layers.map(x=>x.groups.reduce((s,g)=>s+(g.length===3?2:1),0)),stats=[];
 for(let r=1;r<=31;r++){let s=localizedSupport(U,r),c=coverSupport(s,base[r-1]);stats.push({r,old:base[r-1],supportComplete:s.complete,peak:s.peak,masks:s.max??null,checks:s.checks,...c})}
 const w=clippedWindow(rows,32,56),oldWindow=base.slice(31).reduce((a,b)=>a+b,0);
 if(!w.complete)throw Error("window incomplete");
 return {base:g.bound,lower:stats.reduce((s,x)=>s+x.lower,0)+w.cost,window:w,oldWindow,stats}
}
/* Independent bounded lattice oracle, including nonbinary coordinates.
   Enumerate every selected vertex set, not hierarchies or support states. */
function windowOracle(rows,lo,hi){
 const d=rows[0].length,lim=Array.from({length:d},(_,i)=>Math.max(...rows.map(v=>v[i]))),U=[Array(d).fill(0)];
 for(let j=0;j<d;j++){const old=U.slice();for(let k=1;k<=lim[j];k++)for(let v of old){let w=v.slice();w[j]=k;U.push(w)}}
 if(U.length>16)throw Error("oracle cap");
 const idx=new Map(U.map((v,i)=>[key(v),i])),parents=U.map(v=>v.flatMap((x,j)=>{if(!x)return [];let w=v.slice();w[j]--;return [idx.get(key(w))]}));
 let required=1;for(let v of rows)required|=1<<idx.get(key(v));
 let best=Infinity;for(let m=1;m<(1<<U.length);m+=2){if((m&required)!==required)continue;let ok=true,c=0;for(let i=1;i<U.length;i++)if(m>>i&1){if(!parents[i].some(p=>m>>p&1)){ok=false;break}let r=rank(U[i]);if(r>=lo&&r<=hi)c++}if(ok)best=Math.min(best,c)}return best
}
function localControls(){
 let cases=0,windows=0,supports=0;
 for(let m=1;m<256;m++){let rows=Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1).map(i=>[i&1,i>>1&1,i>>2&1]);for(let lo=1;lo<=3;lo++){let s=localizedSupport(rows,lo),q=coverSupport(s,0);if(!q.complete||q.lower!==windowOracle(rows,lo,lo))throw Error("support oracle");supports++;for(let hi=lo;hi<=3;hi++){if(clippedWindow(rows,lo,hi).cost!==windowOracle(rows,lo,hi))throw Error("window oracle");windows++}}cases++}
 for(let rows of [[[2,1],[1,2],[0,2]],[[3,0],[2,1],[0,2]],[[1,1],[2,0],[0,2]]]){for(let lo=1;lo<=3;lo++){let s=localizedSupport(rows,lo),q=coverSupport(s,0);if(!q.complete||q.lower!==windowOracle(rows,lo,lo))throw Error("nonbinary support oracle");supports++;for(let hi=lo;hi<=3;hi++){if(clippedWindow(rows,lo,hi).cost!==windowOracle(rows,lo,hi))throw Error("nonbinary window oracle");windows++}}cases++}
 let refused=localizedSupport([[1,1],[2,0],[0,2]],1,0);if(refused.complete||coverSupport(refused,1).lower!==1)throw Error("refusal");
 let stopped=coverSupport(localizedSupport([[1,1],[2,0],[0,2]],1),0,0);if(stopped.complete||stopped.lower!==0)throw Error("budget refusal");
 return {cases,windows,supports}
}

const localized=localRun(V),localizedControls=localControls();if(localized.lower!==975||localized.window.cost!==201||localizedControls.cases!==258||localizedControls.windows!==1548||localizedControls.supports!==774)throw Error("localized regression");console.log(JSON.stringify({localized,localizedControls}));


/* Weighted cover dual. Numerical proposals never certify themselves.
   Recompute all support sums with exact nonnegative safe integers. */
function verifyWeights(s,w){
 if(!s.complete||w.length!==s.n||w.some(x=>!Number.isSafeInteger(x)||x<0))throw Error("weight domain");
 let total=w.reduce((z,x)=>z+x,0),cap=0;
 if(!Number.isSafeInteger(total)||total<=0)throw Error("weight total");
 const B=w.map((_,i)=>1n<<BigInt(i));
 for(let m of s.masks){let z=0;for(let i=0;i<w.length;i++)if(m&B[i])z+=w[i];cap=Math.max(cap,z)}
 if(!cap)throw Error("zero capacity");
 return {lower:Number((BigInt(total)+BigInt(cap)-1n)/BigInt(cap))+s.forced,total,cap}
}
function weightedBound(s,iterations=800){
 if(!s.complete||!s.n)return null;
 const B=Array.from({length:s.n},(_,i)=>1n<<BigInt(i)),idx=s.masks.map(m=>B.flatMap((b,i)=>m&b?[i]:[]));
 let p=new Float64Array(s.n).fill(1/s.n),avg=new Float64Array(s.n),best={lower:0};
 for(let t=1;t<=iterations;t++){
  let m=-1,z=-1;for(let k=0;k<idx.length;k++){let q=0;for(let i of idx[k])q+=p[i];if(q>z){z=q;m=k}}
  for(let i=0;i<p.length;i++)avg[i]+=p[i];
  if(t%50===0||t===iterations){let w=Array.from(avg,x=>Math.round(x/t*1e7)),q=verifyWeights(s,w);if(q.lower>best.lower||q.lower===best.lower&&q.total/q.cap>best.total/best.cap)best={...q,w}}
  for(let i of idx[m])p[i]*=0.68;let sum=p.reduce((s,x)=>s+x,0);for(let i=0;i<p.length;i++)p[i]/=sum
 }
 return best
}
function weightedRun(rows,prior){
 const U=uniq(rows),ranks=[4,5,6,7,12,14,15,16,17,18,19,20,21,22,23,24,25],certs=[];
 for(let r of ranks){let s=localizedSupport(U,r),q=weightedBound(s);if(q){let v=verifyWeights(s,q.w);if(v.lower!==q.lower)throw Error("weight verification");certs.push({r,...q})}}
 const lower=prior.lower+certs.reduce((z,c)=>z+Math.max(0,c.lower-prior.stats[c.r-1].lower),0);
 return {lower,certs}
}
function weightedControls(){
 let n=0;for(let m=1;m<256;m++){let rows=Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1).map(i=>[i&1,i>>1&1,i>>2&1]);for(let r=1;r<=3;r++){let s=localizedSupport(rows,r);if(!s.n)continue;let q=weightedBound(s,50);if(q.lower>windowOracle(rows,r,r))throw Error("weight oracle");n++}}
 return n
}

const weighted=weightedRun(V,localized),weightedCount=weightedControls();if(weighted.lower!==992||weightedCount!==94)throw Error("weight regression");console.log(JSON.stringify({weightedLower:weighted.lower,weightedControls:weightedCount}));if(process.argv.includes("--weighted-certificate"))console.log(JSON.stringify(weighted.certs));
