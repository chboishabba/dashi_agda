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
