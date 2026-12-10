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
 const inv=Array.from({length:n},()=>[]);for(let [s,k] of raw){let ids=[];for(let i=0;i<n;i++)if(s&B[i])ids.push(i);let p=ids.reduce((a,b)=>inv[a].length<=inv[b].length?a:b);if(!inv[p].some(t=>(s&t)===s)){max.push(s);for(let i of ids)inv[i].push(s)}}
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


/* Complete anchored fibre, with a fail-closed enumeration budget. */
function residualDemands(U,r){const F=U.filter(v=>rank(v)===r);return U.filter(v=>rank(v)>r&&!F.some(f=>le(f,v)))}
function supportMask(A,v){return A.reduce((s,u,i)=>le(v,u)?s|(1n<<BigInt(i)):s,0n)}
function reopenFibre(A,mask,r,anchor,cap=10000){
 if(!A.length||!mask||mask<0n||mask>>BigInt(A.length)||rank(anchor)>r)return {complete:true,points:[],visits:0};
 const M=A.filter((_,i)=>mask&(1n<<BigInt(i))).reduce(meet);
 if(!le(anchor,M)||rank(M)<r)return {complete:true,points:[],visits:0};
 let d=M.length,points=[],v=anchor.slice(),suffix=Array(d+1).fill(0),visits=0,complete=true;
 for(let j=d-1;j>=0;j--)suffix[j]=suffix[j+1]+M[j]-anchor[j];
 function dfs(j,left){if(!complete)return;if(++visits>cap){complete=false;return}if(j===d){if(!left&&supportMask(A,v)===mask)points.push(v.slice());return}
  for(let k=Math.max(0,left-suffix[j+1]);k<=Math.min(left,M[j]-anchor[j]);k++){v[j]=anchor[j]+k;dfs(j+1,left-k);if(!complete)return}}
 dfs(0,r-rank(anchor));return {complete,points,visits}
}
function maximalWitness(A,mask,r,anchor){
 if(!mask||mask<0n||mask>>BigInt(A.length)||rank(anchor)>r)return null;
 const M=A.filter((_,i)=>mask&(1n<<BigInt(i))).reduce(meet);if(!le(anchor,M)||rank(M)<r)return null;
 let v=anchor.slice(),left=r-rank(v);for(let j=0;j<v.length;j++){let k=Math.min(left,M[j]-v[j]);v[j]+=k;left-=k}
 if(left||supportMask(A,v)!==mask)throw Error("not maximal feasible support");return v
}
/* Exact positive clipped hierarchy forest. A below-window branch has
   zero reward, so only subsets with meet rank >= lo need enumeration. */
function sparseRegion(U,lo,hi,cap=200000,budget=150000){
 const n=U.length,B=U.map((_,i)=>1n<<BigInt(i)),all=(1n<<BigInt(n))-1n,clip=r=>Math.max(0,Math.min(hi,r)-lo+1),F=new Map,opts=U.map(()=>[]),adj=U.map(()=>0n);let subsets=0,splits=0,visits=0,aborted=false;
 function enumerate(start,mask,m,ids){for(let i=start;i<n;i++){let q=m?meet(m,U[i]):U[i];if(rank(q)<lo)continue;let s=mask|B[i],k=ids.concat(i);if(++subsets>cap){aborted=true;return}F.set(s,{v:q,ids:k,score:0});enumerate(i+1,s,q,k);if(aborted)return}}
 enumerate(0,0n,null,[]);if(aborted)return {complete:false,subsets,splits,visits};
 for(let [s,q] of [...F].sort((a,b)=>a[1].ids.length-b[1].ids.length)){if(q.ids.length>1){let bit=s&-s,best=0;for(let a=(s-1n)&s;a;a=(a-1n)&s){if(!(a&bit))continue;splits++;best=Math.max(best,F.get(a).score+F.get(s^a).score)}q.score=best+clip(rank(q.v));for(let i of q.ids){opts[i].push(s);adj[i]|=s}}}
 for(let a of opts)a.sort((s,t)=>F.get(t).score-F.get(s).score);
 const memo=new Map,bitIndex=new Map(B.map((b,i)=>[b,i]));
 function solve(s){if(!s||aborted)return 0;if(memo.has(s))return memo.get(s);if(++visits>budget){aborted=true;return 0}
  let seed=s&-s,c=seed,front=seed;while(front){let x=front&-front;front^=x;let i=bitIndex.get(x),more=adj[i]&s&~c;c|=more;front|=more}
  if(c!==s){let v=solve(c)+solve(s^c);if(!aborted)memo.set(s,v);return v}
  let i=-1,choices=null;for(let t=s;t;t&=t-1n){let j=bitIndex.get(t&-t),a=opts[j].filter(t=>(t&s)===t);if(i<0||a.length<choices.length){i=j;choices=a;if(!a.length)break}}
  let best=solve(s^B[i]);for(let t of choices){best=Math.max(best,F.get(t).score+solve(s^t));if(aborted)return 0}if(!aborted)memo.set(s,best);return best
 }
 let saving=solve(all);return {complete:!aborted,cost:aborted?null:U.reduce((a,v)=>a+clip(rank(v)),0)-saving,subsets,splits,visits}
}
function sparseWindow(rows,lo,hi){let U=uniq(rows),C=separatedComponents(U,lo),result=C.map(c=>sparseRegion(c.map(i=>U[i]),lo,hi));return {lo,hi,complete:result.every(x=>x.complete),cost:result.every(x=>x.complete)?result.reduce((s,x)=>s+x.cost,0):null,subsets:result.reduce((s,x)=>s+x.subsets,0),splits:result.reduce((s,x)=>s+x.splits,0),visits:result.reduce((s,x)=>s+x.visits,0),components:C.length,largest:Math.max(0,...C.map(c=>c.length)),refused:result.filter(x=>!x.complete).length}}
function verifyPrefix(rows,hi,points){
 let d=rows[0].length,z=Array(d).fill(0),P=new Map([[key(z),z]]);for(let p of points){if(p.length!==d||p.some(x=>!Number.isSafeInteger(x)||x<0)||rank(p)<1||rank(p)>hi||P.has(key(p)))throw Error("bad prefix point");P.set(key(p),p)}
 for(let p of points){if(!p.some((x,j)=>{if(!x)return false;let q=p.slice();q[j]--;return P.has(key(q))}))throw Error("missing predecessor")}
 for(let t of rows){if(rank(t)<=hi){if(!P.has(key(t)))throw Error("missing terminal")}else if(!points.some(p=>rank(p)===hi&&le(p,t)))throw Error("missing upper crossing")}
 return points.length
}
function networkCount(rows,words){let seen=new Set;for(let i=0;i<rows.length;i++){let v=Array(rows[i].length).fill(0);for(let j of words[i]){v[j]++;seen.add(key(v))}if(key(v)!==key(rows[i]))throw Error("replay")}return seen.size}
function splicePrefix(rows,words,hi,cap=14){
 const d=rows[0].length,targets=rows.map((v,i)=>{let a=Array(d).fill(0);for(let j of words[i].slice(0,hi))a[j]++;return a}),U=uniq(targets);if(U.length>cap)return {complete:false,terminals:U.length};
 const ex=exactHierarchy(U),w=expand(targets,ex.root),next=words.map((x,i)=>w.words[i].concat(x.slice(hi)));
 const before=networkCount(rows,words),after=networkCount(rows,next);if(after>before)throw Error("prefix increase");return {complete:true,terminals:U.length,before,after,transitions:ex.transitions,words:next}
}
function sparseControls(){
 let windows=0,fibres=0,anchors=0;
 const cases=Array.from({length:255},(_,m)=>Array.from({length:8},(_,i)=>i).filter(i=>(m+1)>>i&1).map(i=>[i&1,i>>1&1,i>>2&1])).concat([[[2,1],[1,2],[0,2]],[[3,0],[2,1],[0,2]],[[1,1],[2,0],[0,2]]]);
 for(let rows of cases){let U=uniq(rows),d=U[0].length,z=Array(d).fill(0);
  for(let lo=1;lo<=3;lo++){for(let hi=lo;hi<=3;hi++){let q=sparseWindow(U,lo,hi);if(!q.complete||q.cost!==windowOracle(U,lo,hi))throw Error("sparse oracle");windows++}
   let A=residualDemands(U,lo),s=localizedSupport(U,lo);for(let m of s.masks){let v=maximalWitness(A,m,lo,z),f=reopenFibre(A,m,lo,z);if(!v||!f.complete||!f.points.some(p=>key(p)===key(v)))throw Error("fibre");
    for(let p of f.points)for(let j=0;j<d;j++)if(p[j]){let a=p.slice();a[j]--;let q=reopenFibre(A,m,lo,a);if(!q.complete||!q.points.some(v=>key(v)===key(p)))throw Error("anchor");anchors++}fibres++}
  }
 }
 if(reopenFibre([[2,2]],1n,2,[0,0],0).complete||sparseRegion([[1,1],[1,0]],1,2,0).complete)throw Error("refusal");return {windows,fibres,anchors}
}
function reopenedRun(rows){
 const U=uniq(rows),ranks=[8,9,10,11,13],extra=[];
 for(let r of ranks){let s=localizedSupport(U,r,180000);if(!s.complete)throw Error("support refused");let A=residualDemands(U,r),z=Array(U[0].length).fill(0),samples=0;
  for(let i=0;i<s.masks.length;i+=Math.max(1,Math.floor(s.masks.length/100))){if(!maximalWitness(A,s.masks[i],r,z))throw Error("witness");samples++}
  let w=weightedBound(s,400);extra.push({r,masks:s.max,peak:s.peak,raw:s.raw,checks:s.checks,samples,lower:w.lower,w:w.w})}
 const window=sparseWindow(rows,28,56);if(!window.complete)throw Error("window refused");
 const words=[[14],[5],[3],[13,14],[5,5],[4,14],[3,3],[12,13,14],[10,13,14],[5,5,12],[5,5,9],[4,11,14],[3,3,3]];
 const points=words.map(w=>{let p=Array(U[0].length).fill(0);for(let i of w)p[i]++;return p});
 const prefix=verifyPrefix(rows,3,points);return {extra,window,prefix,points}
}

const reopened=reopenedRun(V),reopenedChecks=sparseControls();const combined=weighted.lower+reopened.extra.reduce((z,c)=>z+Math.max(0,c.lower-localized.stats[c.r-1].lower),0)+reopened.window.cost-(localized.window.cost+localized.stats.slice(27,31).reduce((z,c)=>z+c.lower,0));if(combined!==997||reopened.prefix!==13||reopened.window.cost!==360||reopenedChecks.windows!==1548)throw Error("sparse regression");console.log(JSON.stringify({combined,reopenedChecks,window:reopened.window,extra:reopened.extra.map(({w,...c})=>c),prefix:reopened.prefix}));if(process.argv.includes("--reopened-certificate"))console.log(JSON.stringify(reopened));
