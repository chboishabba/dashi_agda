// Section53 independent mixed certificate kernel and campaign. Node CJS; assertions unconditional.
function mixedKernel(){
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i-1),par=x=>{let z=0;while(x){x&=x-1n;z^=1}return z},key=c=>[...new Set(c)].sort((a,b)=>a-b).join(","),norm=c=>[...new Set(c)].sort((a,b)=>a-b),valid=(F,x)=>F.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)))===(l>0)));
class Refusal extends Error{}
class Work{constructor(cap){this.cap=cap;this.left=cap}pay(n=1){ck(Number.isSafeInteger(n)&&n>=0);if(n>this.left)throw new Refusal("work");this.left-=n}}
function source(n,F,B){ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(F)&&F.every(c=>Array.isArray(c)&&c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)),"source");B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));return F.map(norm)}
function clauses(ids,b){return seq(1<<ids.length).filter(x=>par(BigInt(x))!==b).map(x=>ids.map((i,j)=>x>>j&1?-i:i))}
function row(r){return [r.ids.reduce((a,i)=>a|bit(i),0n),r.b]}
function extract(F,B){let D=new Set(F.map(key)),S=new Map(),R=[];for(let c of F){let ids=[...new Set(c.map(Math.abs))].sort((a,b)=>a-b);if(ids.length===c.length&&ids.length&&ids.length<=4)S.set(ids.join(","),ids)}for(let ids of S.values())for(let b of [0,1]){B.pay(1+(1<<ids.length)*(ids.length+1));if(clauses(ids,b).every(c=>D.has(key(c))))R.push({ids,b})}return R}
function checkRows(n,F,R,B){let D=new Set(F.map(key));return Array.isArray(R)&&R.every(r=>{if(!r||!Array.isArray(r.ids)||r.ids.length<1||r.ids.length>4||r.ids.some((i,j)=>!Number.isSafeInteger(i)||i<1||i>n||j>0&&i<=r.ids[j-1])||![0,1].includes(r.b))return false;B.pay(1+(1<<r.ids.length)*(1+r.ids.length));return clauses(r.ids,r.b).every(c=>D.has(key(c)))})}
function basis(n,R,B,record=false){let M=new Map(),bad=null,chosen=[];for(let j=0;j<R.length;j++){let [a,b]=R[j],p=1n<<BigInt(j);while(a){B.pay(n+R.length+1);let k=a.toString(2).length;if(!M.has(k)){M.set(k,[a,b,p]);if(record){B.pay();chosen.push(j)}break}let [u,v,w]=M.get(k);a^=u;b^=v;p^=w}if(!a&&b){bad=p;if(record){B.pay();chosen.push(j)}break}}
function query(a){let b=0,p=0n;while(a){B.pay(1);let k=a.toString(2).length;if(!M.has(k))return null;B.pay(n+R.length+1);let [u,v,w]=M.get(k);a^=u;b^=v;p^=w}return [b,p]}
function model(){let x=0n;for(let [k,[a,b]] of [...M].sort((a,b)=>a[0]-b[0])){B.pay(n+1);if(par(a&x)!==b)x|=bit(k)}return x}function reduce(a,b){let free=0n;while(a){B.pay(1);let k=a.toString(2).length;if(M.has(k)){B.pay(n+1);let [u,v]=M.get(k);a^=u;b^=v}else{let t=bit(k);free|=t;a^=t}}return [free,b]}
 return {bad,query,model,chosen,reduce,rank:M.size}}
function rup(F,c,B){let M=new Map();function set(l){let i=Math.abs(l),b=l>0;if(M.has(i))return M.get(i)===b;M.set(i,b);return true}for(let l of c)if(!set(-l))return true;while(true){let changed=false;for(let d of F){B.pay(1+d.length);if(d.some(l=>M.get(Math.abs(l))===(l>0)))continue;let U=d.filter(l=>!M.has(Math.abs(l)));if(!U.length)return true;if(U.length===1){if(!set(U[0]))return true;changed=true}}if(!changed)return false}}
function verify(n,input,P,B){
try{let F=source(n,input,B);if(!P||!Array.isArray(P.rup)||!Array.isArray(P.rows))return false;
for(let c of P.rup){if(!Array.isArray(c)||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>n))return false;let d=norm(c);if(!rup(F,d,B))return false;F.push(d)}
if(!checkRows(n,F,P.rows,B))return false;
let D=new Set(F.map(key)),R0=P.rows.map(row);
function combo(R,s,a,b){if(typeof s!=="string"||!/^(0|[1-9][0-9]*)$/.test(s))return false;B.pay(1+s.length);let p=BigInt(s);if(p>>BigInt(R.length))return false;let u=0n,v=0;for(let j=0;j<R.length;j++){B.pay(n+1);if(p&(1n<<BigInt(j))){u^=R[j][0];v^=R[j][1]}}return u===a&&v===b}
function falses(R,c,E){return Array.isArray(E)&&E.length===c.length&&c.every((l,j)=>combo(R,E[j],bit(Math.abs(l)),Number(l<0)))}
function clause(i){return Number.isSafeInteger(i)&&i>=0&&i<F.length?F[i]:null}
function go(R,p,d){B.pay();if(!p||d>n+1)return false;
if(p.tag==="xor")return combo(R,p.mask,0n,1);
if(p.tag==="clause"){let c=clause(p.i);return c!==null&&falses(R,c,p.e)}
if(p.tag==="unit"){let c=clause(p.i);return c!==null&&c.includes(p.l)&&falses(R,c.filter(l=>l!==p.l),p.e)&&go([...R,[bit(Math.abs(p.l)),Number(p.l>0)]],p.child,d+1)}
if(p.tag==="split"){if(typeof p.a!=="string"||!/^[1-9][0-9]*$/.test(p.a))return false;B.pay(1+p.a.length);let a=BigInt(p.a);return !(a>>BigInt(n))&&go([...R,[a,0]],p.zero,d+1)&&go([...R,[a,1]],p.one,d+1)}
if(p.tag!=="hall"||!Array.isArray(p.rows)||!Array.isArray(p.cols)||p.rows.length<=p.cols.length)return false;
let U=new Set(),V=new Set(),I=new Set();
for(let z of p.rows){let c=clause(z.i);if(I.has(z.i)||c===null||!c.length||c.some(l=>l<1)||!Array.isArray(z.drop))return false;I.add(z.i);let drop=new Map(z.drop);if(drop.size!==z.drop.length||[...drop.keys()].some(l=>!c.includes(l)))return false;for(let l of c){B.pay();if(drop.has(l)){if(!combo(R,drop.get(l),bit(l),0))return false}else{if(U.has(l))return false;U.add(l)}}}
for(let C of p.cols){if(!Array.isArray(C)||!C.length)return false;for(let i=0;i<C.length;i++){let a=C[i];if(!U.has(a)||V.has(a))return false;V.add(a);for(let j=0;j<i;j++){B.pay();if(!D.has(key([-a,-C[j]])))return false}}}return U.size===V.size}
return go(R0,P.tree,0)
}catch(e){if(e instanceof Refusal)throw e;return false}}
function hall(n,F,M,B){
let P=[],used=new Set(),G=seq(n+1).map(()=>new Set());for(let c of F){B.pay(1+c.length);if(c.length===2&&c.every(l=>l<0)){let [a,b]=c.map(Math.abs);G[a].add(b);G[b].add(a)}}
for(let [c,i] of F.map((c,i)=>[c,i]).filter(([c])=>c.length&&c.every(l=>l>0)).sort((a,b)=>b[0].length-a[0].length||a[1]-b[1])){let drop=[],keep=[];for(let l of c){let q=M.query(bit(l));if(q&&q[0]===0)drop.push([l,String(q[1])]);else keep.push(l)}if(keep.some(l=>used.has(l)))continue;keep.forEach(l=>used.add(l));P.push({i,drop,keep})}
let cols=[],col=new Map();for(let a of [...used].sort((a,b)=>a-b)){let j=cols.findIndex(c=>{B.pay(1+c.length);return c.every(v=>G[a].has(v))});if(j<0){j=cols.length;cols.push([])}cols[j].push(a);col.set(a,j)}
let E=P.map(p=>new Map(p.keep.map(a=>[col.get(a),a]))),match=new Map();function aug(i,seen){for(let j of E[i].keys()){B.pay();if(seen.has(j))continue;seen.add(j);if(!match.has(j)||aug(match.get(j),seen)){match.set(j,i);return true}}return false}
for(let i=0;i<P.length;i++)if(!aug(i,new Set())){let L=new Set([i]),R=new Set(),todo=[i];while(todo.length){let a=todo.pop();for(let j of E[a].keys()){B.pay();if(R.has(j))continue;R.add(j);ck(match.has(j));let k=match.get(j);if(!L.has(k)){L.add(k);todo.push(k)}}}ck(L.size>R.size);let U=new Set([...L].flatMap(i=>P[i].keep));return {proof:{tag:"hall",rows:[...L].map(i=>({i:P[i].i,drop:P[i].drop})),cols:[...R].map(j=>cols[j].filter(a=>U.has(a)))}}}
let chosen=new Set([...match].map(([j,i])=>E[i].get(j)));return {pins:[...used].map(a=>[bit(a),Number(chosen.has(a))])}}
// Section93: incremental sparse normal rows and source-combination receipts.
// Rows use sorted original coordinate supports. A branch pushes one original
// equation and restores its exact ancestor table; no copying whole basis.
function sparseStack(n,R,B,stats,cached=false){
 const M=new Map(),history=[],cache=new Map(),waiting=new Map();let bad=null,invalidated=[];
 function invalidate(k){invalidated=[];if(!cached||k===null)return;for(let x of waiting.get(k)??[]){B.pay();cache.delete(x);invalidated.push(x)}waiting.delete(k)}
 function ids(a){let out=[];while(a){B.pay();let t=a&-a;out.push(t.toString(2).length);a^=t}return out}
 function xor(a,b){B.pay(1+a.length+b.length);stats.sparseXors++;stats.supportReads+=a.length+b.length;let i=0,j=0,c=[];while(i<a.length||j<b.length){if(j===b.length||i<a.length&&a[i]<b[j])c.push(a[i++]);else if(i===a.length||b[j]<a[i])c.push(b[j++]);else{i++;j++}}return c}
 function mask(S){let p=0n;for(let i of S){B.pay();p|=1n<<BigInt(i-1)}return p}
 function push([x,b]){
  B.pay();stats.pushes++;let a=ids(x),p=[history.length+1],old=bad,k=null;
  if(bad===null){while(a.length){B.pay();let j=a.at(-1),v=M.get(j);if(!v){M.set(j,[a,b,p]);k=j;stats.maxSupport=Math.max(stats.maxSupport,a.length);stats.maxProvenance=Math.max(stats.maxProvenance,p.length);break}a=xor(a,v[0]);p=xor(p,v[2]);b^=v[1]}
   if(!a.length&&b)bad=mask(p)}
  invalidate(k);history.push({k,old});return k!==null||old===null&&bad!==null
 }
 function pop(){B.pay();let z=history.pop();ck(z);if(z.k!==null)M.delete(z.k);bad=z.old;stats.pops++;if(cached){B.pay(1+cache.size+waiting.size);cache.clear();waiting.clear();invalidated=[]}}
 // Do not materialize a coefficient mask when the normal is not implied.
 function query(x){B.pay();if(cached&&cache.has(x)){stats.queryHits++;return cache.get(x)}let a=ids(x),b=0,steps=[];stats.sparseQueries++;while(a.length){B.pay();let k=a.at(-1),v=M.get(k);if(!v){if(cached){cache.set(x,null);let S=waiting.get(k);if(!S)waiting.set(k,S=new Set());S.add(x)}return null}a=xor(a,v[0]);b^=v[1];steps.push(v[2])}let p=[];for(let q of steps)p=xor(p,q);let ans=[b,mask(p)];if(cached)cache.set(x,ans);return ans}
 function model(){let x=0n;for(let [k,[a,b]] of [...M].sort((a,b)=>a[0]-b[0])){B.pay(1+a.length);let v=0;for(let i of a)v^=Number((x>>BigInt(i-1))&1n);if(v!==b)x|=bit(k)}return x}
 let chosen=[];for(let j=0;j<R.length;j++){if(push(R[j]))chosen.push(j);if(bad!==null)break}
 return {push,pop,query,model,chosen,get invalidated(){return invalidated},get bad(){return bad},get rank(){return M.size}};
}

// Section93: source-ordered event propagation on the actual affine stack.
// In a consistent extension, a determined normal stays determined. An
// unresolved normal remains unresolved until its first missing pivot is
// inserted. Invalidate just that wait list; rescan its original clauses.
function watchedSolve(n,input,cap,learning=false){
 let B=new Work(cap),stage="produce",stats={nodes:0,units:0,hall:0,splits:0,extracted:0,pushes:0,pops:0,sparseXors:0,supportReads:0,sparseQueries:0,maxSupport:0,maxProvenance:0,queryHits:0,clauseVisits:0,dirtyEvents:0,learned:0,learnRejected:0,learnWork:0,learnHits:0};
 try{
  let F=source(n,input,B),R0=extract(F,B);ck(checkRows(n,F,R0,B));stats.extracted=R0.length;
  let M=sparseStack(n,R0.map(row),B,stats,true),occ=new Map();
  for(let i=0;i<F.length;i++)for(let l of F[i]){B.pay();let x=bit(Math.abs(l)),I=occ.get(x);if(!I)occ.set(x,I=[]);I.push(i)}
  const learned=[],known=new Set(F.map(key)),deps=R0.map(()=>0n),decisions=[];
  function support(masks){let a=0n;for(let z of masks){let m=BigInt(z);while(m){B.pay();let t=m&-m,j=t.toString(2).length-1;ck(j<deps.length);a|=deps[j];m^=t}}return a}
  function learn(masks){if(!learning)return;let p=support(masks),c=[];for(let j=0;j<decisions.length;j++)if(p&(1n<<BigInt(j)))c.push(-decisions[j]);c=norm(c);B.pay(1+c.length);let k=key(c);if(known.has(k)){stats.learnHits++;return}if(c.length>8||B.left<1000)return;
   const cap=Math.min(20000,Math.floor(B.left/20)),Q=new Work(cap);let ok=false;try{ok=rup(F,c,Q)}catch(e){if(!(e instanceof Refusal))throw e}let cost=cap-Q.left;B.pay(cost);stats.learnWork+=cost;if(!ok){stats.learnRejected++;return}
   let i=F.length;F.push(c);learned.push(c);known.add(k);stats.learned++;for(let l of c){B.pay();let x=bit(Math.abs(l)),I=occ.get(x);if(!I)occ.set(x,I=[]);I.push(i)}
  }
  function audit(x){B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));return valid(F,x)}
  function go(d){B.pay();stats.nodes++;ck(d<=n+1);if(d===0)stats.rootRank=M.rank;
   let pending=[],queue=seq(F.length),head=0,inQueue=new Set(queue),forced=[];
   B.pay(1+F.length);
   function enq(i){B.pay();if(!inQueue.has(i)){inQueue.add(i);queue.push(i);stats.dirtyEvents++}}
   function info(i){let c=F[i],E=[],U=[];stats.clauseVisits++;B.pay(1+c.length);for(let l of c){let q=M.query(bit(Math.abs(l)));if(!q)U.push(l);else if(q[0]===Number(l>0))return null;else E.push(String(q[1]))}return {E,U}}
   function wrap(z){if(!z.proof)return z;for(let i=forced.length-1;i>=0;i--){B.pay();z={proof:{...forced[i],child:z.proof}}}return z}
   try{
    if(M.bad!==null){learn([M.bad]);return wrap({proof:{tag:"xor",mask:String(M.bad)}})}
    while(head<queue.length){
     B.pay();let i=queue[head++];inQueue.delete(i);let z=info(i);if(!z)continue;
     if(!z.U.length){learn(z.E);return wrap({proof:{tag:"clause",i,e:z.E}})}
     if(z.U.length===1){let l=z.U[0];if(learning)deps.push(support(z.E));M.push([bit(Math.abs(l)),Number(l>0)]);forced.push({tag:"unit",i,l,e:z.E});stats.units++;
      if(M.bad!==null){learn([M.bad]);return wrap({proof:{tag:"xor",mask:String(M.bad)}})}
      for(let x of M.invalidated)for(let j of occ.get(x)??[])enq(j);
     }
    }
    // One paid final scan certifies propagation and chooses a residual
    // branch; a missed unit is an implementation error, not a heuristic.
    let branch=null;for(let i=0;i<F.length;i++){let z=info(i);if(!z)continue;ck(z.U.length>=2,"missed dirty clause");if(!branch||z.U.length<branch.length)branch=z.U}
    let x=M.model();if(audit(x))return {witness:String(x)};
    let H=hall(n,F,M,B);if(H.proof){stats.hall++;return wrap(H)}
    let pushed=0;
    try{for(let e of H.pins){M.push(e);pushed++;if(M.bad!==null)break}if(pushed&&M.bad===null){let y=M.model();if(audit(y))return {witness:String(y)}}}
    finally{while(pushed-->0)M.pop()}
    ck(branch!==null,"residual");let v=bit(Math.abs(branch[0]));if(stats.splits===0)stats.firstSplitFree=n-M.rank;stats.splits++;
    function child(b){if(learning){deps.push(1n<<BigInt(decisions.length));decisions.push(v.toString(2).length*(b?1:-1))}M.push([v,b]);try{return go(d+forced.length+1)}finally{M.pop();if(learning){deps.pop();decisions.pop()}}}
    let l=child(0);if(!l.proof)return l;let r=child(1);if(!r.proof)return r;
    return wrap({proof:{tag:"split",a:String(v),zero:l.proof,one:r.proof}})
   }finally{for(let i=forced.length-1;i>=0;i--){M.pop();if(learning)deps.pop()}}
  }
  let z=go(0);if(z.witness!==undefined){ck(audit(BigInt(z.witness)));return {status:"WITNESS",witness:z.witness,stats,work:cap-B.left}}
  let receipt={rows:R0,rup:learned,tree:z.proof};stage="replay";let bytes=JSON.stringify(receipt).length;B.pay(bytes);ck(verify(n,input,receipt,B),"original proof replay");return {status:"EMPTY",receipt,stats,work:cap-B.left,bytes}
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",stage,reason:e.message,stats,work:cap-B.left};throw e}
}

function solve(n,input,cap,proposed=null,sparse=false){
let B=new Work(cap),stage="produce",stats={nodes:0,units:0,hall:0,splits:0,extracted:0};if(sparse)Object.assign(stats,{pushes:0,pops:0,sparseXors:0,supportReads:0,sparseQueries:0,maxSupport:0,maxProvenance:0});
try{let F=source(n,input,B),R0=proposed===null?extract(F,B):proposed;ck(checkRows(n,F,R0,B),"source rows");stats.extracted=R0.length;
function audit(x){B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));return valid(F,x)}
const stack=sparse?sparseStack(n,R0.map(row),B,stats):null;
function descend(R,d,e){if(!sparse)return go([...R,e],d+1);stack.push(e);try{return go([...R,e],d+1)}finally{stack.pop()}}
function go(R,d){B.pay();stats.nodes++;ck(d<=n+1,"rank progress");let M=stack??basis(n,R,B);if(d===0)stats.rootRank=M.rank;if(stats.splits===0)stats.preSplitRank=M.rank;stats.maxBranchRank=Math.max(stats.maxBranchRank??0,M.rank);if(M.bad!==null)return {proof:{tag:"xor",mask:String(M.bad)}};let branch=null;
for(let i=0;i<F.length;i++){let c=F[i],E=[],U=[],yes=false;B.pay(1+c.length);for(let l of c){let q=M.query(bit(Math.abs(l)));if(!q){U.push(l);continue}if(q[0]===Number(l>0)){yes=true;break}E.push(String(q[1]))}if(yes)continue;if(!U.length)return {proof:{tag:"clause",i,e:E}};if(U.length===1){stats.units++;let l=U[0],z=descend(R,d,[bit(Math.abs(l)),Number(l>0)]);return z.proof?{proof:{tag:"unit",i,l,e:E,child:z.proof}}:z}if(!branch||U.length<branch.length)branch=U}
let x=M.model();if(audit(x))return {witness:String(x)};let H=hall(n,F,M,B);if(H.proof){stats.hall++;return H}
if(H.pins.length){let Q=sparse?sparseStack(n,[...R,...H.pins],B,stats):basis(n,[...R,...H.pins],B);if(Q.bad===null){let y=Q.model();if(audit(y))return {witness:String(y)}}}
ck(branch!==null,"missing residual");let a=bit(Math.abs(branch[0]));if(stats.splits===0)stats.firstSplitFree=n-M.rank;stats.splits++;let l=descend(R,d,[a,0]);if(!l.proof)return l;let r=descend(R,d,[a,1]);if(!r.proof)return r;return {proof:{tag:"split",a:String(a),zero:l.proof,one:r.proof}}}
let z=go(R0.map(row),0);if(z.witness!==undefined){ck(audit(BigInt(z.witness)));return {status:"WITNESS",witness:z.witness,stats,work:cap-B.left}}
let receipt={rows:R0,rup:[],tree:z.proof};stage="replay";let bytes=JSON.stringify(receipt).length;B.pay(bytes);let before=B.left;ck(verify(n,input,receipt,B),"proof replay");return {status:"EMPTY",receipt,stats,work:cap-B.left,replayWork:before-B.left,bytes}
}catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",stage,reason:e.message,stats,work:cap-B.left};throw e}}

// Keep a source-indexed independent set of extracted parity rows. The
// complete original CNF is still passed to solve and verify. For an
// inconsistent system retain the first contradictory row as well.
// Section92: exact source-level unit contraction before affine acquisition.
// Retain original clause indices and assignments; no inferred parity or oracle.
function unitIngress(n,input,B){
 const F=source(n,input,B),occ=new Map(),val=new Int8Array(n+1),alive=F.map(()=>true),left=F.map(c=>c.length),queue=[],trace=[];
 for(let i=0;i<F.length;i++){
  const c=F[i];B.pay(1+c.length);
  if(c.some(l=>c.includes(-l))){alive[i]=false;continue}
  if(!c.length)return {empty:i,trace};
  if(c.length===1)queue.push(i);
  for(let l of c){B.pay();let a=occ.get(l);if(!a)occ.set(l,a=[]);a.push(i)}
 }
 for(let k=0;k<queue.length;k++){
  const j=queue[k];B.pay();if(!alive[j])continue;
  const U=F[j].filter(l=>!val[Math.abs(l)]);B.pay(1+F[j].length);
  if(!U.length)return {empty:j,trace};
  ck(U.length===1&&left[j]===1,"unit ingress");
  const l=U[0],v=Math.abs(l);val[v]=l>0?1:-1;trace.push([j,l]);
  for(let i of occ.get(l)??[]){B.pay();alive[i]=false}
  for(let i of occ.get(-l)??[]){B.pay();if(!alive[i])continue;if(--left[i]===0)return {empty:i,trace};if(left[i]===1)queue.push(i)}
 }
 const old=[],map=new Int32Array(n+1);
 // All unassigned original coordinates, even unused, retained for reopening.
 for(let i=1;i<=n;i++){B.pay();if(!val[i]){old.push(i);map[i]=old.length}}
 const reduced=[];for(let i=0;i<F.length;i++){B.pay();if(!alive[i])continue;let c=F[i].filter(l=>!val[Math.abs(l)]).map(l=>Math.sign(l)*map[Math.abs(l)]);B.pay(1+F[i].length);ck(c.length===left[i]);reduced.push(c)}
 return {n:old.length,F:reduced,trace,old};
}
function replayIngress(n,input,z,B){
 // Independent full-source semantics, not the mutable occurrence counts.
 const F=source(n,input,B),v=new Map();
 for(let [i,l] of z.trace){
  B.pay();if(!Number.isSafeInteger(i)||i<0||i>=F.length||!F[i].includes(l)||v.has(Math.abs(l)))return null;
  let U=[];for(let a of F[i]){B.pay();if(!v.has(Math.abs(a)))U.push(a);else if(v.get(Math.abs(a))===(a>0))return null}
  if(U.length!==1||U[0]!==l)return null;v.set(Math.abs(l),l>0)
 }
 if(z.empty!==undefined){let c=F[z.empty];if(!c)return null;for(let l of c){B.pay();if(v.get(Math.abs(l))!== (l<0))return null}return {empty:true}}
 let old=[];for(let i=1;i<=n;i++){B.pay();if(!v.has(i))old.push(i)}
 if(JSON.stringify(old)!==JSON.stringify(z.old)||z.n!==old.length)return null;
 let map=new Map(old.map((x,i)=>[x,i+1])),R=[];
 for(let c of F){B.pay(1+c.length);if(c.some(l=>c.includes(-l)||v.get(Math.abs(l))===(l>0)))continue;
  R.push(c.filter(l=>!v.has(Math.abs(l))).map(l=>Math.sign(l)*map.get(Math.abs(l))))}
 if(JSON.stringify(R)!==JSON.stringify(z.F))return null;
 return {v,old};
}

 // Exact global existential projection (Davis--Putnam). Retained
 // coordinates keep their literal IDs. Every eliminated pivot has a
 // reverse extension, not merely an entailed residual clause set.

 // Signed AND-DAG projection on original coordinates; only choice
 // variables are eliminated, never definitional gate auxiliaries.
 function factorDAG(n,B){
  ck(Number.isSafeInteger(n)&&n>=0,'factor DAG arity');
  B.pay(1+n);let nodes=[null,null,...seq(n).map(()=>null)],support=[0n,0n,...seq(n).map(i=>bit(i+1))],memo=new Map();
  const has=(a,v)=>Boolean(support[Math.abs(a)]&bit(v));
  function and(a,b){
   B.pay();if(a===1||b===1||a===-b)return 1;if(a===-1||a===b)return b;if(b===-1)return a;
   function absorbs(a,b){let q=nodes[Math.abs(b)];if(!q)return null;
    if(b>0){if(q.includes(a))return b;if(q.includes(-a))return 1}
    else {if(q.includes(-a))return a;if(q.includes(a))return and(a,-q.find(x=>x!==a))}
    return null}
   let z=absorbs(a,b);if(z!==null)return z;z=absorbs(b,a);if(z!==null)return z;
   if(a>b)[a,b]=[b,a];let k=a+','+b;if(memo.has(k))return memo.get(k);
   let id=nodes.length;B.pay(1+n);nodes.push([a,b]);support.push(support[Math.abs(a)]|support[Math.abs(b)]);memo.set(k,id);return id
  }
  const or=(a,b)=>-and(-a,-b),all=L=>L.reduce(and,-1),any=L=>L.reduce(or,1);
  function cofactor(root,v,b,cache){
   B.pay();if(!has(root,v))return root;
   let id=Math.abs(root),z=cache.get(id);
   if(z===undefined){let q=nodes[id];z=q?and(cofactor(q[0],v,b,cache),cofactor(q[1],v,b,cache)):b?-1:1;cache.set(id,z)}
   return root>0?z:-z
  }
  function project(factors,order){
   let trace=[],peak=nodes.length-1,seen=new Set();
   for(let v of order){
    ck(Number.isSafeInteger(v)&&v>=1&&v<=n&&!seen.has(v),'factor pivot');seen.add(v);
    let active=[],rest=[];for(let f of factors){B.pay(1+n);(has(f,v)?active:rest).push(f)}
    let lowCache=new Map(),highCache=new Map();
    let lo=all(active.map(f=>cofactor(f,v,false,lowCache))),hi=all(active.map(f=>cofactor(f,v,true,highCache)));
    let merged=or(lo,hi);if(merged!==-1)rest.push(merged);
    B.pay(1+rest.length);trace.push({v,lo,hi});factors=rest;peak=Math.max(peak,nodes.length-1);
    if(factors.includes(1)){factors=[1];break}
   }
   return {factors,trace,peak}
  }
  // Bucket a factor at the earliest remaining extension pivot in its
  // actual support. Preserve all conjuncts and the original reopen trace.
  function projectBuckets(factors,order){
   B.pay(1+n+order.length);let rank=new Map(),mask=0n;
   for(let i=0;i<order.length;i++){let v=order[i];ck(Number.isSafeInteger(v)&&v>=1&&v<=n&&!rank.has(v),'factor pivot');rank.set(v,i);mask|=bit(v);B.pay(1+n)}
   let buckets=order.map(()=>[]),rest=[],trace=[],peak=nodes.length-1,contradiction=false;
   // Monotone original forward/reverse pivot charts have an exact
   // earliest address at the least/greatest live support bit.
   let asc=true,desc=true;B.pay(1+order.length);
   for(let j=1;j<order.length;j++){asc=asc&&order[j-1]<order[j];desc=desc&&order[j-1]>order[j]}
   function route(f){
    B.pay(1+n);let bits=support[Math.abs(f)]&mask,i=order.length;
    if(bits&&(asc||desc)){B.pay(1+n);let v=(asc?(bits&-bits):bits).toString(2).length;i=rank.get(v)}
    else while(bits){let b=bits&-bits,v=b.toString(2).length;bits^=b;B.pay(1+n);i=Math.min(i,rank.get(v))}
    if(i===order.length){rest.push(f);if(f===1)contradiction=true}else buckets[i].push(f);
   }
   for(let f of factors)route(f);
   for(let i=0;i<order.length;i++){
    let v=order[i],active=buckets[i];mask&=~bit(v);B.pay(1+n+active.length);
    let lowCache=new Map(),highCache=new Map();
    let lo=all(active.map(f=>cofactor(f,v,false,lowCache))),hi=all(active.map(f=>cofactor(f,v,true,highCache)));
    let merged=or(lo,hi);trace.push({v,lo,hi});
    if(merged!==-1)route(merged);
    peak=Math.max(peak,nodes.length-1);
    if(contradiction){rest=[1];break}
   }
   return {factors:rest,trace,peak}
  }
  function evaluator(x){
   const cache=new Map([[1,false]]);
   function ev(a){B.pay();let id=Math.abs(a);if(!cache.has(id)){let q=nodes[id];cache.set(id,q?(ev(q[0])&&ev(q[1])):Boolean(x&bit(id-1)))}return cache.get(id)===(a>0)}
   return ev
  }
  // Exact evaluation on singleton activation lanes, not an antichain expansion.
  function singletonBatch(root,seeds){
   const k=seeds.length,words=Math.max(1,Math.ceil(k/32));
   B.pay(1+k*(1+words));let full=(1n<<BigInt(k))-1n,leaves=new Map();
   for(let i=0;i<k;i++){let v=seeds[i];ck(Number.isSafeInteger(v)&&v>=1&&v<=n,'singleton seed');leaves.set(v,(leaves.get(v)??0n)|(1n<<BigInt(i)))}
   const cache=new Map([[1,0n]]);
   function ev(a){B.pay(1+words);let id=Math.abs(a);if(!cache.has(id)){let q=nodes[id];if(q){const left=ev(q[0]);cache.set(id,left===0n?0n:left&ev(q[1]))}else cache.set(id,leaves.get(id-1)??0n)}let z=cache.get(id);return a>0?z:full^z}
   return ev(root);
  }
  // On singleton seeds an arbitrary signed gate has a baseline value
  // at the zero mask and a set of variables whose toggle changes it.
  // Keep this exact consumer quotient; never use it for multi-bit masks.
  function singletonSparse(root,seeds,returnPredicate=false){
   B.pay(1+seeds.length);let wanted=new Set(seeds);
   for(let v of wanted){B.pay();ck(Number.isSafeInteger(v)&&v>=1&&v<=n,'singleton seed')}
   const cache=new Map([[1,{base:false,flips:new Set()}]]);
   function ev(a){
    B.pay();let id=Math.abs(a),z=cache.get(id);
    if(!z){
     let q=nodes[id];
     if(!q){z={base:false,flips:new Set(wanted.has(id-1)?[id-1]:[])};B.pay()}
     else{
      let x=ev(q[0]);
      // Constant false on the admitted singleton domain: the second
      // operand cannot change the result there. No multi-bit inference.
      if(!x.base&&x.flips.size===0){B.pay();z=x}
      else{
       let y=ev(q[1]),base=x.base&&y.base,f=new Set();B.pay();
       // Baselines 00: intersection; 01: X\Y; 10: Y\X; 11: union.
       if(!x.base&&!y.base){let a=x.flips,b=y.flips;if(a.size>b.size)[a,b]=[b,a];for(let v of a){B.pay();if(b.has(v))f.add(v)}}
       else if(!x.base){for(let v of x.flips){B.pay();if(!y.flips.has(v))f.add(v)}}
       else if(!y.base){for(let v of y.flips){B.pay();if(!x.flips.has(v))f.add(v)}}
       else{for(let v of x.flips){B.pay();f.add(v)}for(let v of y.flips){B.pay();f.add(v)}}
       z={base,flips:f};
      }
     }
     cache.set(id,z);
    }
    return a>0?z:{base:!z.base,flips:z.flips};
   }
   let z=ev(root);
   if(returnPredicate)return v=>{B.pay();ck(wanted.has(v),'unadmitted singleton');return z.base!==z.flips.has(v)};
   let out=0n,words=Math.max(1,Math.ceil(seeds.length/32));
   for(let i=0;i<seeds.length;i++){B.pay(1+words);if(z.base!==z.flips.has(seeds[i]))out|=1n<<BigInt(i)}
   return out;
  }
  function reopen(z,x){
   ck(z.factors.every(evaluator(x)),'retained factor witness');
   for(let i=z.trace.length-1;i>=0;i--){let {v,lo,hi}=z.trace[i],ev=evaluator(x);
    if(ev(lo))x&=~bit(v);else{ck(ev(hi),'factor extension');x|=bit(v)}B.pay(1+n)}
   return x
  }
  function emit(factors,inputIds,zero,first){
   let nv=first,F=[],map=new Map([[1,zero]]);
   function lit(a){B.pay();let id=Math.abs(a),z=map.get(id);if(z===undefined){let q=nodes[id];if(!q){z=inputIds[id-2];ck(Number.isSafeInteger(z)&&z>0,'uneliminated input')}
    else{let u=lit(q[0]),v=lit(q[1]);z=++nv;B.pay(10);F.push([-z,u],[-z,v],[z,-u,-v])}map.set(id,z)}return a>0?z:-z}
   let roots=factors.map(lit);return {F,nv,roots}
  }
  return {nodes,support,and,or,all,any,project,projectBuckets,evaluator,singletonBatch,singletonSparse,reopen,emit}
 }
 function factorProjectionSolve(n,input,cap){
  let B=new Work(cap);
  try{
   let F=source(n,input,B),G=factorDAG(n,B),factors=F.map(c=>G.any(c.map(l=>Math.sign(l)*(Math.abs(l)+1))));
   let z=G.project(factors,seq(n).map(i=>i+1)),ev=G.evaluator(0n);
   if(!z.factors.every(ev))return {status:'EMPTY',receipt:{kind:'factor-projection-empty'},work:cap-B.left,stats:{peak:z.peak}};
   let x=G.reopen(z,0n);B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),'original factor witness');
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats:{peak:z.peak}};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left};throw e}
 }
 
 // Existing source-extracted affine equations become exact coordinate
 // maps BEFORE nonlinear factor projection. No truth-table expansion of
 // parity; every original assignment is reconstructed through the chart.
 
 // Port the existing guarded_binary_boundary implication_point SCC
 // producer to literal signed clauses; also retain all binary-subgraph
 // equivalences as exact affine consequences on MIXED sources.
 function implicationChart(n,F,B){
  B.pay(1+2*n);let A=seq(2*n).map(()=>[]),R=seq(2*n).map(()=>[]),binary=true;
  const idx=l=>2*(Math.abs(l)-1)+Number(l>0);
  for(let c of F){
   B.pay(1+c.length);if(!c.length)return {bad:true};
   if(c.length>2){binary=false;continue}
   let a=idx(c[0]),b=idx(c.at(-1));
   for(let [u,v] of [[a^1,b],[b^1,a]]){B.pay();A[u].push(v);R[v].push(u)}
  }
  let seen=new Set(),order=[];
  for(let u=0;u<A.length;u++){
   B.pay();if(seen.has(u))continue;seen.add(u);let Q=[[u,0]];
   while(Q.length){B.pay();let p=Q.at(-1),[v,i]=p;if(i===A[v].length){Q.pop();order.push(v);continue}let w=A[v][p[1]++];if(!seen.has(w)){seen.add(w);Q.push([w,0])}}
  }
  let comp=seq(A.length).map(()=>-1),k=0;
  for(let j=order.length-1;j>=0;j--){
   B.pay();let u=order[j];if(comp[u]>=0)continue;comp[u]=k;let Q=[u];
   while(Q.length){B.pay();let v=Q.pop();for(let w of R[v]){B.pay();if(comp[w]<0){comp[w]=k;Q.push(w)}}}k++
  }
  let x=0n,rows=[],groups=new Map();
  for(let i=0;i<n;i++){
   B.pay(1+n);let p=comp[2*i+1],q=comp[2*i];if(p===q)return {bad:true,conflict:i+1};
   if(p>q)x|=bit(i+1);
   let key=[Math.min(p,q),Math.max(p,q)].join(','),old=groups.get(key),phase=Number(p>q);
   if(old){rows.push([bit(old.i)|bit(i+1),old.phase^phase])}else groups.set(key,{i:i+1,phase})
  }
  return {bad:false,binary,x,rows,components:k}
 }

function affineFactorSolve(n,input,cap,implications=false){
  let B=new Work(cap),stats={};
  try{
   let F=source(n,input,B),kind=implications?'implication-factor-empty':'affine-factor-empty',I=implications?implicationChart(n,F,B):null;
   if(I?.bad)return {status:'EMPTY',receipt:{kind},work:cap-B.left,stats:{implicationContradiction:true}};
   if(I?.binary){B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,I.x),'literal SCC witness');return {status:'WITNESS',witness:String(I.x),work:cap-B.left,stats:{binary:true,components:I.components,implicationRows:I.rows.length}}}
   let R=extract(F,B),A=basis(n,R.map(row).concat(I?.rows??[]),B,true);
   stats={affineRows:R.length,rank:A.rank,implicationRows:I?.rows.length??0};
   if(A.bad!==null)return {status:'EMPTY',receipt:{kind},work:cap-B.left,stats};
   let G=factorDAG(n,B),forms=[],free=[];
   // Free original coordinates are precisely those reducing to themselves.
   for(let i=1;i<=n;i++){let [m,b]=A.reduce(bit(i),0);if(m===bit(i)&&b===0)free.push(i);
    let v=b?-1:1;while(m){B.pay(1+n);let t=m&-m,j=t.toString(2).length,u=j+1;v=G.or(G.and(v,-u),G.and(-v,u));m^=t}forms.push(v)}
   let factors=F.map(c=>G.any(c.map(l=>l>0?forms[l-1]:-forms[-l-1])));
   let z=G.project(factors,free),ev=G.evaluator(0n);stats.free=free.length;stats.peak=z.peak;
   if(!z.factors.every(ev))return {status:'EMPTY',receipt:{kind},work:cap-B.left,stats};
   let seed=G.reopen(z,0n),read=G.evaluator(seed),x=0n;
   for(let i=0;i<n;i++){B.pay(1+n);if(read(forms[i]))x|=bit(i+1)}
   B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),'affine factor original witness');
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 
 function implicationCampaign(){
  let seed=424242,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,checks=0,empty=0,rows=[];
  for(let n=1;n<=8;n++)for(let t=0;t<50;t++){
   let F=seq(rnd(3*n+1)).map(()=>seq(1+rnd(t%2?3:2)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let B=new Work(5000000),I=implicationChart(n,F,B);
   for(let x=0n;x<1n<<BigInt(n);x++)if(valid(F,x)){
    ck(!I.bad&&I.rows.every(([m,b])=>par(m&x)===b),'SCC affine consequence');checks++
   }
   let q=affineFactorSolve(n,F,5000000,true),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));
   ck(q.status===(truth?'WITNESS':'EMPTY'),'SCC factor classification');
   if(truth)ck(valid(F,BigInt(q.witness)));else{empty++;ck(verifyUnit(n,F,q.receipt,new Work(5000000)))}cases++;
  }
  for(let n of [17,33,65,129]){
   let F=[];for(let i=0;i<n;i++)for(let d=1;d<=(n-1)/2;d++)F.push([i+1,-((i+d)%n+1)]);
   let q=affineFactorSolve(n,F,100000000,true);ck(q.status==='WITNESS'&&valid(F,BigInt(q.witness))&&q.stats.implicationRows===n-1);
   // Keep the actual cyclic source and append a genuinely nonlinear
   // constraint on three new coordinates, not a pre-supplied witness.
   let G=F.concat([[n+1,n+2,n+3],[-n,n+1,n+2]]);
   let p=affineFactorSolve(n+3,G,100000000,true);
   ck(p.status==='WITNESS'&&valid(G,BigInt(p.witness))&&p.stats.implicationRows===n-1&&p.stats.free===4);
   rows.push({n,binaryWork:q.work,mixedWork:p.work,rank:p.stats.rank,free:p.stats.free})
  }
  ck(affineFactorSolve(1,[[1]],0,true).status==='UNKNOWN');
  return {cases,checks,empty,rows}
 }

function affineFactorCampaign(){
  let seed=412369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},cases=0,empty=0,sat=0,work=0;
  for(let n=1;n<=8;n++)for(let j=0;j<48;j++){
   let F=seq(rnd(9)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   for(let k=0;k<rnd(5);k++){let ids=[...new Set(seq(1+rnd(Math.min(4,n))).map(()=>1+rnd(n)))];F.push(...clauses(ids,rnd(2)))}
   let q=affineFactorSolve(n,F,5000000),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));
   ck(q.status===(truth?'WITNESS':'EMPTY'),'affine factor decision');
   if(truth){sat++;ck(valid(F,BigInt(q.witness)))}else{empty++;ck(verifyUnit(n,F,q.receipt,new Work(5000000)))}
   cases++;work+=q.work;
  }
  let chains=[];
  for(let n of [16,32,64,128]){
   let F=[];for(let i=1;i<=n-2;i++)F.push(...clauses([i,i+1,i+2],i%2));
   // non-affine positive clause, not a supplied witness.
   F.push([1,2,n]);
   let q=affineFactorSolve(n,F,5000000);ck(q.status==='WITNESS'&&valid(F,BigInt(q.witness))&&q.stats.free===2,'affine chain');
   chains.push({n,work:q.work,stats:q.stats})
  }
  ck(affineFactorSolve(1,[[1]],0).status==='UNKNOWN');return {cases,sat,empty,work,chains}
 }

function factorProjectionCampaign(){
  let seed=41,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,checks=0,empty=0;
  for(let n=1;n<=7;n++)for(let t=0;t<50;t++){
   let F=seq(rnd(14)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));let B=new Work(2000000),G=factorDAG(n,B),fac=F.map(c=>G.any(c.map(l=>Math.sign(l)*(Math.abs(l)+1)))),elim=seq(n).map(i=>i+1).filter(()=>rnd(2)),z=G.project(fac,elim),mask=elim.reduce((m,i)=>m|(1<<i-1),0);
   for(let x=0;x<1<<n;x++)if(!(x&mask)){let expected=false;for(let y=0;y<1<<n;y++)if((y&~mask)===x&&valid(F,BigInt(y))){expected=true;break}
    ck(z.factors.every(G.evaluator(BigInt(x)))===expected,'factor projection');
    if(expected)ck(valid(F,G.reopen(z,BigInt(x))),'factor reopen');checks++}
   let q=factorProjectionSolve(n,F,2000000),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));ck(q.status===(truth?'WITNESS':'EMPTY'),'factor solve');
   if(!truth){empty++;ck(verifyUnit(n,F,q.receipt,new Work(2000000)),'factor replay')}cases++;
  }
  ck(factorProjectionSolve(1,[[1]],0).status==='UNKNOWN');return {cases,checks,empty}
 }


 // Signed no-growth projection: every non-tautological cross-polarity
 // resolvent is one of its two tails. This is DP-simplicial elimination
 // (Ordyniak--Paulusma--Szeider), not a claim all sources admit such an order.
 function noGrowthProject(n,input,B,frontier=false,emit=null){
  let F=source(n,input,B),trace=[],stages=[],left=new Set(seq(n).map(i=>i+1));
  function clean(rows){let D=new Map();for(let c of rows){B.pay(1+c.length);let d=norm(c),S=new Set(d);if(d.some(l=>S.has(-l)))continue;D.set(key(d),d);if(!d.length)return [[]]}return [...D.values()]}
  F=clean(F);const initial=F.reduce((a,c)=>a+1+c.length,0),L=1+n+initial;ck(Number.isSafeInteger(L),'original normalized grade');let width=0;while(2**(width+1)<=L){B.pay();width++}
  while(left.size&&!(F.length===1&&!F[0].length)){
   let before=B.left,W=left.size+1,selected=null,best=null;
   // Scan all candidate pivots, including their failed admission tests.
   for(let v of left){
    B.pay();let P=[],Q=[],R=[];
    for(let c of F){B.pay(1+c.length);if(c.includes(v))P.push(c.filter(l=>l!==v));else if(c.includes(-v))Q.push(c.filter(l=>l!==-v));else R.push(c)}
    if(frontier){let scope=[...new Set(P.concat(Q).flat().map(Math.abs))].sort((a,b)=>a-b);B.pay(1+P.reduce((a,c)=>a+c.length+1,0)+Q.reduce((a,c)=>a+c.length+1,0));if(scope.length<=width&&(!best||scope.length<best.scope.length))best={v,P,Q,R,scope}}
    let D=new Map(),ok=true;
    outer:for(let p of P)for(let q of Q){
     B.pay(1+p.length+q.length);let S=new Set(p),T=new Set(q);
     if(p.some(l=>T.has(-l)))continue;
     let d=p.every(l=>T.has(l))?q:q.every(l=>S.has(l))?p:null;
     if(d===null){ok=false;break outer}
     D.set(key(d),d)
    }
    if(ok){selected={v,P,Q,R:[...R,...D.values()],kind:'no-growth'};break}
   }
   if(!selected&&best){
    let {v,P,Q,R,scope}=best,rows=2**scope.length;
    // Exact local compatibility truth table. A forbidden row is one
    // canonical clause. No new variables and at most 2^width rows.
    for(let j=0;j<rows;j++){
     B.pay(1+n+scope.length);let x=0n;for(let i=0;i<scope.length;i++)if(BigInt(j)>>BigInt(i)&1n)x|=bit(scope[i]);
     const holds=c=>{B.pay(1+c.length);return valid([c],x)};
     if(!P.every(holds)&&!Q.every(holds)){B.pay(1+scope.length);R.push(scope.map((v,i)=>BigInt(j)>>BigInt(i)&1n?-v:v))}
    }
    selected={v,P,Q,R,kind:'scope',width:scope.length}
   }
   if(!selected){stages.push({W,next:W,work:before-B.left,refused:true});break}
   let {v,P,Q,R}=selected,oldVolume=F.reduce((a,c)=>a+1+c.length,0);
   if(emit)emit(v,P,Q,R);
   B.pay(1+P.length+Q.length);trace.push({v,P,Q});left.delete(v);F=clean(R);
   let volume=F.reduce((a,c)=>a+1+c.length,0);ck(selected.kind==='no-growth'?volume<=oldVolume:volume<=oldVolume+L*(width+1),'local volume bound');
   ck(volume<=initial+n*L*(width+1),'aggregate volume bound');
   stages.push({W,next:W-1,work:before-B.left,volume,kind:selected.kind,width:selected.width});
  }
  return {F,trace,stages,initial,width,remaining:left.size}
 }
 // CSLib Frontier LRUP over Nat variable IDs (DIMACS absolute IDs,
 // NOT the zero-indexed Fin DPLL ABI). Restricted addRup/addEmpty only.
 function frontierLRUPReplay(n,input,steps,B){
  let F=source(n,input,B),W=0,ended=false;
  if(!Array.isArray(steps))return null;
  for(let step of steps){
   B.pay();if(ended||!step||!Array.isArray(step.clause)||!Array.isArray(step.hints)||step.id!==F.length+1)return null;
   const c=step.clause;
   B.pay(1+c.length+step.hints.length);
   if(c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>n)||norm(c).length!==c.length||c.some(l=>c.includes(-l)))return null;
   let M=new Map(c.map(l=>[Math.abs(l),l<0])),conflict=false;
   for(let i=0;i<step.hints.length;i++){
    const id=step.hints[i];if(!Number.isSafeInteger(id)||id<1||id>F.length||conflict)return null;
    const d=F[id-1];B.pay(1+d.length);W+=d.length;
    if(d.some(l=>M.get(Math.abs(l))===(l>0)))return null;
    const U=d.filter(l=>!M.has(Math.abs(l)));
    if(U.length>1)return null;
    if(!U.length)conflict=true;else M.set(Math.abs(U[0]),U[0]>0);
   }
   if(!conflict)return null;
   if(!c.length)ended=true;else F.push(c);
  }
  if(!ended)return null;
  const words=[input.length],enc=c=>[c.length,...c.map(l=>2*Math.abs(l)+Number(l>0))];
  for(let c of source(n,input,B)){B.pay(1+c.length);words.push(...enc(c))}
  for(let t of steps){B.pay(4+t.clause.length+t.hints.length);if(t.clause.length)words.push(1,t.id,...enc(t.clause),t.hints.length,...t.hints);else words.push(0,t.hints.length,...t.hints)}
  let max=0;for(let w of words){B.pay();max=Math.max(max,w)}
  return {words,L:words.length,W,wordBound:words.length+2*max+5,instructionBound:60*words.length+20*W+21}
 }
 function frontierLRUPSolve(n,input,cap){
  let B=new Work(cap),steps=[];
  try{
   let F=source(n,input,B),ids=new Map();for(let i=0;i<F.length;i++){B.pay(1+F[i].length);ids.set(key(F[i]),i+1)}
   let ended=false;
   function add(c,hints){B.pay(2+c.length+hints.length);let id=F.length+1;steps.push({id,clause:c,hints});if(!c.length){ended=true;return}F.push(c);ids.set(key(c),id)}
   function emit(v,P,Q,R){
    for(let raw of R){B.pay(1+raw.length);let c=norm(raw),S=new Set(c);if(c.some(l=>S.has(-l)))continue;
     const k=key(c);if(ids.has(k))continue;
     const find=L=>L.find(p=>{B.pay(1+p.length);return p.every(l=>S.has(l))});
     let p=find(P),q=find(Q);ck(p!==undefined&&q!==undefined,"frontier RUP tails");
     let i=ids.get(key(norm([v,...p]))),j=ids.get(key(norm([-v,...q])));ck(i&&j,"frontier parent addresses");add(c,[i,j]);if(ended)return;
    }
   }
   let z=noGrowthProject(n,input,B,true,emit);
   if(z.F.length===1&&!z.F[0].length){
    if(!ended){let i=ids.get(key([]));ck(i,"original empty clause");add([],[i])}
    const replay=frontierLRUPReplay(n,input,steps,B);ck(replay,"independent hinted proof replay");
    // Also use original independent unhinted checker on the same database.
    const V=source(n,input,B);for(let t of steps){ck(rup(V,t.clause,B),"original RUP replay");V.push(t.clause)}
    return {status:"EMPTY",steps,...replay,work:cap-B.left}
   }
   if(z.F.length)return {status:"UNKNOWN",work:cap-B.left};
   let x=reopenProjection(n,input,z,0n,B);return {status:"WITNESS",witness:String(x),work:cap-B.left};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",work:cap-B.left};throw e}
 }
 function frontierLRUPCampaign(){
  let seed=20261209,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,cases=0,points=0,empty=0,positive=0,refused=0,steps=0,words=0,hints=0,malformed=0;
  function test(n,F){let z=frontierLRUPSolve(n,F,20000000),truth=false;for(let x=0n;x<1n<<BigInt(n);x++){truth||=valid(F,x);points++}
   if(z.status==="WITNESS"){ck(truth&&valid(F,BigInt(z.witness)));positive++}
   else if(z.status==="EMPTY"){
    ck(!truth&&frontierLRUPReplay(n,F,z.steps,new Work(20000000)));empty++;steps+=z.steps.length;words+=z.L;hints+=z.steps.reduce((a,t)=>a+t.hints.length,0);
    let bad=JSON.parse(JSON.stringify(z.steps));bad.at(-1).hints=[F.length+bad.length+10];ck(!frontierLRUPReplay(n,F,bad,new Work(20000000)));malformed++;
    ck(!frontierLRUPReplay(n,F,z.steps.slice(0,-1),new Work(20000000)));malformed++;
   }else refused++;
   ck(frontierLRUPSolve(n,F,1).status==="UNKNOWN");cases++;
  }
  for(let n=1;n<=8;n++)for(let t=0;t<40;t++)test(n,seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=>(rnd(2)?1:-1)*(1+rnd(n)))));
  for(let mask=0;mask<256;mask++)test(3,seq(8).filter(i=>mask>>i&1).map(i=>[1,2,3].map((v,j)=>i>>j&1?-v:v)));
  let rows=[];
  for(let n of [3,6,12,24,48]){
   let N=n,F=[];for(let p=1;p<=n;p++){let r=++N,s=++N;F.push([p,r,s],[r],[-s])}
   for(let p=1;p<=n;p+=3)for(let k=0;k<8;k++){if(p!==1&&k===7)continue;let [a,b,c]=[p,p+1,p+2].map((v,i)=>k>>i&1?-v:v),u=++N;F.push([a,u],[-a,-u],[b,c,-u])}
   let z=frontierLRUPSolve(N,F,100000000);ck(z.status==="EMPTY","original functional negative LRUP");rows.push({n,N,steps:z.steps.length,L:z.L,W:z.W,bound:z.instructionBound,wordBound:z.wordBound,work:z.work});
  }
  return {cases,points,empty,positive,refused,steps,words,hints,malformed,rows}
 }
 function noGrowthSolve(n,input,cap,frontier=false){
  let B=new Work(cap),stats={};
  try{
   let z=noGrowthProject(n,input,B,frontier),kind=frontier?'frontier-empty':'no-growth-empty';stats={initial:z.initial,width:z.width,remaining:z.remaining,pivots:z.trace.length,stages:z.stages};
   if(z.F.length===1&&!z.F[0].length)return {status:'EMPTY',receipt:{kind},work:cap-B.left,stats};
   if(z.F.length===0){let x=reopenProjection(n,input,z,0n,B);return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
   // Transfer the actual reduced source, not an independent restart.
   let q=affineFactorSolve(n,z.F,Math.floor(B.left/2));B.pay(q.work);stats.residual=q.status;
   if(q.status==='WITNESS'){let x=reopenProjection(n,input,z,BigInt(q.witness),B);return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
   if(q.status==='EMPTY'&&verifyUnit(n,z.F,q.receipt,B))return {status:'EMPTY',receipt:{kind,inner:q.receipt},work:cap-B.left,stats};
   return {status:'UNKNOWN',work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function noGrowthCampaign(){
  let seed=4201,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,checks=0,empty=0,stopped=0,chains=[];
  for(let n=1;n<=7;n++)for(let t=0;t<40;t++){
   let F=seq(rnd(12)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let B=new Work(5000000),z=noGrowthProject(n,F,B),mask=z.trace.reduce((a,t)=>a|bit(t.v),0n);
   for(let x=0n;x<1n<<BigInt(n);x++)if(!(x&mask)){
    let yes=false;for(let y=0n;y<1n<<BigInt(n);y++)if((y&~mask)===x&&valid(F,y)){yes=true;break}
    ck(valid(z.F,x)===yes,'no growth projection');if(yes)ck(valid(F,reopenProjection(n,F,z,x,B)));checks++
   }
   if(z.stages.some(x=>x.refused))stopped++;
   let q=noGrowthSolve(n,F,5000000),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));
   ck(q.status===(truth?'WITNESS':'EMPTY'),'no growth complete fixture');
   if(truth)ck(valid(F,BigInt(q.witness)));else{empty++;ck(verifyUnit(n,F,q.receipt,new Work(5000000)))}cases++;
  }
  // Unbounded original nonlinear chains with leaf elimination (not XOR).
  for(let n of [16,32,64,128,256]){
   let F=seq(n-1).map(i=>[i+1,-(i+2)]);F.push([n]);
   let q=noGrowthSolve(n,F,10000000);ck(q.status==='WITNESS'&&valid(F,BigInt(q.witness))&&q.stats.remaining===0);
   chains.push({n,work:q.work,pivots:q.stats.pivots,initial:q.stats.initial,maxCharge:Math.max(...q.stats.stages.map(t=>t.W*t.work))})
  }
  // Non-simplicial cyclic source: every pivot has incomparable tails;
  // no-growth route must stop, but residual acquisition can still solve.
  let F=[[1,-2],[2,-3],[3,-1]],z=noGrowthProject(3,F,new Work(100000));
  ck(z.trace.length===0&&z.stages.at(-1).refused);let q=noGrowthSolve(3,F,1000000);
  ck(q.status==='WITNESS'&&valid(F,BigInt(q.witness)));
  ck(noGrowthSolve(1,[[1]],0).status==='UNKNOWN');
  return {cases,checks,empty,stopped,chains,cycle:{status:q.status,work:q.work}}
 }


 function frontierCampaign(){
  let seed=4291,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,checks=0,empty=0,scopeSteps=0,rows=[];
  for(let n=2;n<=7;n++)for(let j=0;j<40;j++){
   let F=seq(3*n).map(()=>seq(2+rnd(2)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let B=new Work(5000000),z=noGrowthProject(n,F,B,true),mask=z.trace.reduce((a,t)=>a|bit(t.v),0n);
   for(let x=0n;x<1n<<BigInt(n);x++)if(!(x&mask)){
    let yes=false;for(let y=0n;y<1n<<BigInt(n);y++)if((y&~mask)===x&&valid(F,y)){yes=true;break}
    ck(valid(z.F,x)===yes);if(yes)ck(valid(F,reopenProjection(n,F,z,x,B)));checks++
   }
   scopeSteps+=z.stages.filter(t=>t.kind==='scope').length;
   let q=noGrowthSolve(n,F,5000000,true),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));ck(q.status===(truth?'WITNESS':'EMPTY'));
   if(truth)ck(valid(F,BigInt(q.witness)));else{empty++;ck(verifyUnit(n,F,q.receipt,new Work(5000000)))}
   cases++;
  }
  // Unbounded cycles have no initial DP-simplicial pivot; local scope
  // projection closes each active two-neighbour compatibility exactly.
  for(let n of [8,16,32,64,128]){
   let F=seq(n).map(i=>[i+1,-((i+1)%n+1)]);
   let q=noGrowthSolve(n,F,10000000,true);ck(q.status==='WITNESS'&&valid(F,BigInt(q.witness))&&q.stats.remaining===0);
   rows.push({n,work:q.work,scopeSteps:q.stats.stages.filter(t=>t.kind==='scope').length})
  }
  // Complete cyclic tournament: explicit obstruction to BOTH local
  // admissions, not to SAT itself (all-zero and all-one are witnesses).
  let n=17,F=[];for(let i=0;i<n;i++)for(let d=1;d<=(n-1)/2;d++)F.push([i+1,-((i+d)%n+1)]);
  let z=noGrowthProject(n,F,new Work(10000000),true);ck(z.trace.length===0&&z.stages.at(-1).refused&&valid(F,0n));
  return {cases,checks,empty,scopeSteps,rows,obstruction:{n,clauses:F.length,width:z.width,actualScope:n-1,pivots:z.trace.length,work:z.stages[0].work}}
 }

function projectCNF(n,input,eliminate,B,maxPairs=Infinity){
 ck(maxPairs===Infinity||(Number.isSafeInteger(maxPairs)&&maxPairs>=0),'projection bound');
 let F=source(n,input,B),left=new Set(eliminate),trace=[],peak=0;
 ck(left.size===eliminate.length&&eliminate.every(v=>Number.isSafeInteger(v)&&v>0&&v<=n),"projection coordinates");
 function clean(rows){
  let D=new Map();
  for(let c of rows){B.pay(1+c.length);let d=norm(c),S=new Set(d);if(d.some(l=>S.has(-l)))continue;
   D.set(key(d),d);if(!d.length)return [[]]}
  return [...D.values()];
 }
 F=clean(F);peak=F.length;
 while(left.size&&!(F.length===1&&!F[0].length)){
  let counts=new Map();for(let v of left){B.pay();counts.set(v,[0,0])}
  for(let c of F){B.pay(1+c.length);for(let l of c){let q=counts.get(Math.abs(l));if(q)q[Number(l<0)]++}}
  let v=null,best=Infinity;
  for(let [i,[p,q]] of counts){B.pay();let score=p*q;if(score<best||(score===best&&i<v)){v=i;best=score}}
  ck(v!==null);if(best>maxPairs)break;left.delete(v);
  let P=[],Q=[],R=[];
  for(let c of F){B.pay(1+c.length);if(c.includes(v))P.push(c.filter(l=>l!==v));else if(c.includes(-v))Q.push(c.filter(l=>l!==-v));else R.push(c)}
  // Charge pairs before allocating their resolvents. Deduplication and
  // tautology deletion preserve the exact retained-coordinate language.
  for(let p of P)for(let q of Q){B.pay(1+p.length+q.length);R.push([...p,...q])}
  B.pay(1+P.length+Q.length);trace.push({v,P,Q});F=clean(R);peak=Math.max(peak,F.length);
 }
 return {F,trace,peak};
}
function reopenProjection(n,input,z,seed,B){
 let x=seed;const holds=c=>{B.pay(1+c.length);return valid([c],x)};
 ck(z.F.every(holds),"retained projection witness");
 for(let j=z.trace.length-1;j>=0;j--){let {v,P,Q}=z.trace[j],one=P.some(c=>!holds(c)),zero=Q.some(c=>!holds(c));
  ck(!(one&&zero),"incompatible projected tails");B.pay(1+n);x=one?x|bit(v):x&~bit(v)}
 B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),"original projection reopen");return x;
}
function projectionSolve(n,input,cap){
 const B=new Work(cap);try{
  let z=projectCNF(n,input,seq(n).map(i=>i+1),B);
  if(z.F.length===1&&!z.F[0].length)return {status:"EMPTY",receipt:{kind:"projection-empty"},work:cap-B.left,stats:{peak:z.peak,pivots:z.trace.length}};
  ck(z.F.length===0);let x=reopenProjection(n,input,z,0n,B);
  return {status:"WITNESS",witness:String(x),work:cap-B.left,stats:{peak:z.peak,pivots:z.trace.length}};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",work:cap-B.left};throw e}
}



 // Bound projection acquisition before committing to an expensive
 // pivot. If a hard residual remains, the actual watched consumer
 // solves that same exact projected source and the witness is reopened.
 // The 32-pair ceiling is a policy parameter, not a complexity theorem.
function projectionHybridSolve(n,input,cap){
 const B=new Work(cap),A=new Work(Math.floor(cap/3)),order=seq(n).map(i=>i+1);
 let z=null;
 try{z=projectCNF(n,input,order,A,32)}
 catch(e){if(!(e instanceof Refusal)&&!(e instanceof RangeError))throw e}
 finally{B.pay(A.cap-A.left)}
 if(z===null){
  let q=unitGeometrySolve(n,input,B.left,'watched');B.pay(q.work);
  return {...q,work:cap-B.left,stats:{...q.stats,projectionFallback:true}};
 }
 const stats={peak:z.peak,pivots:z.trace.length,remaining:z.F.length};
 try{
  if(z.F.length===1&&!z.F[0].length)return {status:'EMPTY',receipt:{kind:'projection-hybrid-empty'},work:cap-B.left,stats};
  if(z.F.length===0){let x=reopenProjection(n,input,z,0n,B);return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
  let q=unitGeometrySolve(n,z.F,Math.floor(B.left/2),'watched');B.pay(q.work);
  if(q.status==='EMPTY'){
   ck(verifyUnit(n,z.F,q.receipt,B),'projected residual replay');
   return {status:'EMPTY',receipt:{kind:'projection-hybrid-empty',inner:q.receipt},work:cap-B.left,stats};
  }
  if(q.status==='WITNESS'){
   let x=reopenProjection(n,input,z,BigInt(q.witness),B);
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats};
  }
  return {status:'UNKNOWN',work:cap-B.left,stats};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
}

function projectionCampaign(){
 let seed=39,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,checks=0,sat=0,empty=0,hybrid=0;
 for(let n=1;n<=6;n++)for(let t=0;t<36;t++){
  let F=seq(rnd(10)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  let elim=seq(n).map(i=>i+1).filter(()=>rnd(2)),B=new Work(1000000),z=projectCNF(n,F,elim,B),mask=elim.reduce((m,i)=>m|(1<<i-1),0);
  for(let x=0;x<1<<n;x++)if(!(x&mask)){
   let expected=false;for(let y=0;y<1<<n;y++)if((y&~mask)===x&&valid(F,BigInt(y))){expected=true;break}
   ck(valid(z.F,BigInt(x))===expected,'projection pointwise');
   if(expected)ck(valid(F,reopenProjection(n,F,z,BigInt(x),B)),'reverse witness');checks++;
  }
  let q=projectionSolve(n,F,1000000),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));
  ck(q.status===(truth?'WITNESS':'EMPTY'),'complete projection');
  if(truth)sat++;else{empty++;ck(verifyUnit(n,F,q.receipt,new Work(1000000)),'empty replay')}cases++;
  let h=projectionHybridSolve(n,F,1000000);ck(h.status===(truth?'WITNESS':'EMPTY'),'hybrid exact');
  if(truth)ck(valid(F,BigInt(h.witness)));else ck(verifyUnit(n,F,h.receipt,new Work(1000000)));hybrid++;
 }
 ck(projectionSolve(1,[[1]],0).status==='UNKNOWN');
 return {cases,checks,sat,empty,hybrid};
}


 // One ordinary finite budget, multiple actual original-source exits.
 // No failed arm's work is forgotten, and no refusal means EMPTY.
 
 // Source-preserving subsumption: retain a smaller original clause,
 // never replace it with a guessed semantic consequence.
 function subsumeSource(n,input,B){
  let F=source(n,input,B),D=new Map();
  for(let c of F){B.pay(1+c.length);let S=new Set(c);if(!c.some(l=>S.has(-l)))D.set(key(c),c)}
  let rows=[...D.values()].sort((a,b)=>a.length-b.length),kept=[],index=new Map();
  B.pay(1+rows.length*Math.ceil(Math.log2(2+rows.length)));
  for(let c of rows){
   let S=new Set(c),drop=index.has('');B.pay(1+c.length);
   // A nonempty subsumer must contain one literal of c. Index each
   // retained clause only by its first literal; every actual candidate
   // is inspected once, not all pairs of unrelated clauses.
   for(let l of c){if(drop)break;for(let p of index.get(l)??[]){B.pay(1+p.length);if(p.every(v=>S.has(v))){drop=true;break}}}
   if(!drop){kept.push(c);let l=c[0]??'';if(!index.has(l))index.set(l,[]);index.get(l).push(c)}
  }
  return kept
 }
 // Maximal autarky contained in a fixed orientation. Every touched
 // clause with no retained true literal forces ALL its domain variables
 // out of any compatible autarky. No existential assignment is guessed.
 function orientedAutarky(n,F,seed,B){
  let live=new Set(F.flat().map(Math.abs));B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));
  let changed=true;
  while(changed){changed=false;
   for(let c of F){B.pay(1+c.length);if(c.some(l=>live.has(Math.abs(l))&&Boolean(seed&bit(Math.abs(l)))===(l>0)))continue;
    for(let l of c)if(live.delete(Math.abs(l)))changed=true
   }
  }
  let fixed=[...live].sort((a,b)=>a-b).map(i=>[i-1,Number(Boolean(seed&bit(i)))]),residual=[];
  for(let c of F){B.pay(1+c.length);let touch=c.some(l=>live.has(Math.abs(l)));
   if(touch)ck(c.some(l=>live.has(Math.abs(l))&&Boolean(seed&bit(Math.abs(l)))===(l>0)),'original autarky');
   else residual.push(c)}
  return {fixed,residual}
 }
 function jointNormalize(n,input,B){
  // Existing Section103 donor, with the actual current SCC implementation
  // as its binary gauge decision consumer.
  let donor=require('./check_pnp_section103_gauge_autarky_20261202.js')({valid,Refusal},{
   solve(n,F,depth,B){let I=implicationChart(n,F,B);return I.bad?{status:'EMPTY'}:{status:'WITNESS',witness:String(I.x)}}});
  let F=subsumeSource(n,input,B),trace=[],before=F.length;
  if(F.some(c=>!c.length))return {F,trace,before,terminal:'EMPTY'};
  let M=donor.matching(n,F,B);trace.push(M.fixed);F=M.residual;
  // First use existing actual SCC orientation, then its complement.
  let I=implicationChart(n,F,B);
  if(I.bad)return {F,trace,before,terminal:'EMPTY'};
  for(let seed of [I.x,((1n<<BigInt(n))-1n)^I.x]){
   let A=orientedAutarky(n,F,seed,B);trace.push(A.fixed);F=A.residual;
  }
  if(!F.length)return {F,trace,before,terminal:'WITNESS',x:0n};
  let H=donor.gauge(n,F,B);
  if(H.status==='WITNESS')return {F,trace,before,terminal:'WITNESS',x:BigInt(H.witness)};
  if(H.status==='HORN_EMPTY')return {F,trace,before,terminal:'EMPTY'};
  ck(H.status==='NONHORN','gauge status');
  return {F,trace,before,terminal:'RESIDUAL'}
 }
 function jointReopen(n,input,z,x,B){
  for(let i=z.trace.length-1;i>=0;i--)for(let [j,b] of z.trace[i]){B.pay(1+n);x=b?x|bit(j+1):x&~bit(j+1)}
  B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),'joint original reopen');return x
 }
 function jointSolve(n,input,cap){
  let B=new Work(cap),stats={};
  try{
   let z=jointNormalize(n,input,B);stats={normalized:z.before,remaining:z.F.length,fixed:z.trace.reduce((s,t)=>s+t.length,0),terminal:z.terminal};
   if(z.terminal==='EMPTY')return {status:'EMPTY',receipt:{kind:'joint-empty'},work:cap-B.left,stats};
   if(z.terminal==='WITNESS'){let x=jointReopen(n,input,z,z.x,B);return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
   let q=globalAcquire(n,z.F,B.left-Math.floor(B.left/4),true);B.pay(q.work);
   if(q.status==='WITNESS'){let x=jointReopen(n,input,z,BigInt(q.witness),B);return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
   if(q.status==='EMPTY')return {status:'EMPTY',receipt:{kind:'joint-empty',inner:q.receipt},work:cap-B.left,stats};
   return {status:'UNKNOWN',work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function jointCampaign(){
  let seed=4321,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},cases=0,autarkyChecks=0,empty=0,stages={};
  for(let n=1;n<=7;n++)for(let t=0;t<48;t++){
   let F=seq(rnd(3*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let word=BigInt(rnd(1<<n)),B=new Work(10000000),A=orientedAutarky(n,F,word,B),got=new Set(A.fixed.map(([i])=>i+1)),used=new Set(F.flat().map(Math.abs));
   for(let m=0;m<1<<n;m++){
    let D=seq(n).map(i=>i+1).filter(i=>m>>(i-1)&1&&used.has(i)),S=new Set(D);
    if(F.every(c=>!c.some(l=>S.has(Math.abs(l)))||c.some(l=>S.has(Math.abs(l))&&Boolean(word&bit(Math.abs(l)))===(l>0)))){
     ck(D.every(i=>got.has(i)),'maximal oriented autarky');autarkyChecks++;
    }
   }
   let q=jointSolve(n,F,10000000),truth=seq(1<<n).some(i=>valid(F,BigInt(i)));
   ck(q.status===(truth?'WITNESS':'EMPTY'),'joint complete fixture');
   if(truth)ck(valid(F,BigInt(q.witness)));else{empty++;ck(verifyUnit(n,F,q.receipt,new Work(10000000)))}
   stages[q.stats.terminal]=(stages[q.stats.terminal]??0)+1;cases++
  }
  ck(jointSolve(1,[[1]],0).status==='UNKNOWN');return {cases,autarkyChecks,empty,stages}
 }


 // Reuse the Section36/38 majority generator and Section56 local
 // gadget-discovery principle. Candidate chart = contiguous triples,
 // last triple is selector. NEVER trust that shape: verify every local
 // fibre on the actual grouped clauses, including all live selector
 // orientations. A failed chart is not a decision.
 function majorityGuardQuotient(n,input,B){
  B.pay();if(n<6||n%3)return null;
  let m=n/3-1,s=3*m+1,pins=[[s,s+1],[s,s+2],[s+1,s+2]];
  let F=source(n,input,B),keys=new Set(F.map(key));
  if(!pins.every(p=>keys.has(key(norm(p)))))return null;
  // A clause containing a positive pin is already entailed. For the
  // remaining guarded clauses, recognize COMPLETE negative-pair copies
  // of a common payload tail. Each live selector has an active pair;
  // the full copy family is therefore equivalent to its unguarded tail.
  let tails=new Map(),fast=true;
  for(let c of F){
   B.pay(1+c.length);let S=new Set(c);
   if(pins.some(p=>p.every(l=>S.has(l)))||c.some(l=>S.has(-l)))continue;
   let guards=c.filter(l=>Math.abs(l)>=s),tail=c.filter(l=>Math.abs(l)<s);
   let id=pins.findIndex(p=>guards.length===2&&p.every(l=>guards.includes(-l)));
   if(id<0){fast=false;break}
   let k=key(tail),q=tails.get(k)??{tail,mask:0};q.mask|=1<<id;tails.set(k,q)
  }
  fast=fast&&[...tails.values()].every(q=>q.mask===7);
  let G=new Map();
  for(let c of fast?[...tails.values()].map(q=>q.tail):F){
   B.pay(1+c.length);
   let ids=[...new Set(c.filter(l=>Math.abs(l)<s).map(l=>Math.floor((Math.abs(l)-1)/3)))].sort((a,b)=>a-b);
   if(ids.length>3)return null;
   let k=ids.join(','),g=G.get(k);if(!g){g={ids,clauses:[],seen:new Set()};G.set(k,g)}
   let h=key(c);if(!g.seen.has(h)){g.seen.add(h);g.clauses.push(c)}
  }
  let residual=[],checks=0;
  for(let {ids,clauses:C} of G.values()){
   let values=new Map();
   for(let p=0;p<1<<(3*ids.length);p++){
    let x=0n,y=0;
    for(let j=0;j<ids.length;j++){let t=p>>(3*j)&7;x|=BigInt(t)<<BigInt(3*ids[j]);if(t===3||t===5||t===6||t===7)y|=1<<j}
    for(let z of fast?[7]:[3,5,6,7]){
     B.pay(1+n+ids.length);let v=x|(BigInt(z)<<BigInt(3*m)),ok=true;
     for(let c of C){B.pay(1+c.length);if(!valid([c],v)){ok=false;break}}
     if(values.has(y)&&values.get(y)!==ok)return null;
     values.set(y,ok);checks++
    }
   }
   for(let [y,ok] of values)if(!ok){B.pay(1+ids.length);residual.push(ids.map((i,j)=>y>>j&1?-i-1:i+1))}
  }
  return {n:m,F:residual,checks,groups:G.size,fast}
 }
 function majorityGuardReopen(n,input,z,y,B){
  let x=7n<<BigInt(3*z.n);
  for(let i=0;i<z.n;i++){B.pay(1+n);if(y&bit(i+1))x|=7n<<BigInt(3*i)}
  B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),'majority chart original witness');return x
 }
 function quotientJointSolve(n,input,cap){
  let B=new Work(cap),A=new Work(Math.floor(cap/3)),z=null;
  try{z=majorityGuardQuotient(n,input,A)}
  catch(e){if(!(e instanceof Refusal)&&!(e instanceof RangeError))throw e}
  finally{B.pay(A.cap-A.left)}
  if(!z){let q=jointSolve(n,input,B.left);B.pay(q.work);return {...q,work:cap-B.left,chart:false}}
  try{
   let q=jointSolve(z.n,z.F,Math.floor(B.left/2));B.pay(q.work);
   let stats={chart:true,original:n,reduced:z.n,groups:z.groups,checks:z.checks,reducedClauses:z.F.length,fast:z.fast};
   if(q.status==='WITNESS'){let x=majorityGuardReopen(n,input,z,BigInt(q.witness),B);return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
   if(q.status==='EMPTY'&&verifyUnit(z.n,z.F,q.receipt,B))return {status:'EMPTY',receipt:{kind:'majority-joint-empty',inner:q.receipt},work:cap-B.left,stats};
   return {status:'UNKNOWN',work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,chart:true};throw e}
 }


 // Direct original nonlinear-core witness acquisition. Classical focused
 // WalkSAT/GSAT make-break geometry with deterministic fixed restarts.
 // Every candidate probe and changed occurrence is charged; no
 // failure to find a witness is treated as a refutation.
 function signedCoreWalk(n,input,cap,opts={}){
  let B=new Work(cap),stats={flips:0,probes:0,restarts:0,best:null,deltaChecks:0,noise:0};
  try{
   let F=source(n,input,B).filter(c=>!c.some(l=>c.includes(-l)));
   if(F.some(c=>!c.length))return {status:'UNKNOWN',work:cap-B.left,stats};
   let occ=seq(n+1).map(()=>[]),V=1+n+input.reduce((s,c)=>s+1+c.length,0);
   for(let j=0;j<F.length;j++)for(let l of F[j]){B.pay();occ[Math.abs(l)].push([j,l>0])}
   // Seed is fixed from original literal source, not a witness.
   let state=440369;for(let c of F)for(let l of c){B.pay();state=(Math.imul(state^l,1664525)+1013904223)>>>0}
   function rnd(k){B.pay();state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*k)}
   let starts=opts.starts??8,limit=(opts.limit??16)*(n+F.length+1);
   for(let r=0;r<starts;r++){
    B.pay(1+n+F.length);stats.restarts++;
    let x=new Uint8Array(n+1);
    for(let i=1;i<=n;i++)x[i]=r<2?r:rnd(2);
    let count=new Int32Array(F.length),bad=[],index=new Int32Array(F.length).fill(-1);
    function add(j){ck(index[j]===-1);index[j]=bad.length;bad.push(j)}
    function del(j){let k=index[j];ck(k>=0);let t=bad.pop();if(k<bad.length){bad[k]=t;index[t]=k}index[j]=-1}
    for(let j=0;j<F.length;j++){B.pay(1+F[j].length);for(let l of F[j])if(Boolean(x[Math.abs(l)])===(l>0))count[j]++;if(count[j]===0)add(j)}
    for(let t=0;t<=limit;t++){
     B.pay();stats.best=Math.min(stats.best??bad.length,bad.length);
     if(!bad.length){
      let w=0n;for(let i=1;i<=n;i++){B.pay(1+n);if(x[i])w|=bit(i)}
      B.pay(V);ck(valid(input,w),'original signed walk witness');
      return {status:'WITNESS',witness:String(w),work:cap-B.left,stats}
     }
     if(t===limit)break;
     let C=F[bad[rnd(bad.length)]],cands=[],best=Infinity,deltaMap=new Map();
     for(let l of C){let i=Math.abs(l),d=0,br=0;stats.probes++;B.pay();
      for(let [j,pos] of occ[i]){B.pay();let old=count[j],next=old+(Boolean(x[i])===pos?-1:1);d+=Number(next===0)-Number(old===0);br+=Number(old>0&&next===0)}
      deltaMap.set(i,d);let score=opts.breakOnly?br:d;if(score<best){best=score;cands=[i]}else if(score===best)cands.push(i)
     }
     let escape=(opts.breakOnly?best>0:best>=0)&&rnd(10)<(opts.noise??4),v=escape?Math.abs(C[rnd(C.length)]):cands[rnd(cands.length)];
     if(escape)stats.noise++;let before=bad.length;
     for(let [j,pos] of occ[v]){B.pay();let old=count[j],next=old+(Boolean(x[v])===pos?-1:1);ck(next>=0);count[j]=next;
      if(old===0&&next>0)del(j);if(old>0&&next===0)add(j)}
     x[v]^=1;stats.flips++;ck(bad.length-before===deltaMap.get(v),'exact signed defect delta');stats.deltaChecks++;
     // Expensive independent replay enabled only in retained controls.
     if(opts.audit){for(let j=0;j<F.length;j++){B.pay(1+F[j].length);let k=F[j].filter(l=>Boolean(x[Math.abs(l)])===(l>0)).length;ck(k===count[j]&&(index[j]>=0)===(k===0),'independent occurrence replay')}}
    }
   }
   return {status:'UNKNOWN',work:cap-B.left,stats};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function coreAcquire(n,input,cap){
  let B=new Work(cap),A=new Work(Math.floor(cap/4)),q=signedCoreWalk(n,input,A.left);A.pay(q.work);B.pay(A.cap-A.left);
  if(q.status==='WITNESS')return {...q,work:cap-B.left,arm:'signed-core'};
  let z=quotientJointSolve(n,input,B.left);B.pay(z.work);return {...z,work:cap-B.left,arm:'exact-residual',walk:q.stats,walkWork:q.work}
 }

 // §58: classical WalkSAT/SKC break-count selection in signedCoreWalk
 // (Selman, Kautz, Cohen, AAAI 1994). Original make/break audit and
 // exact source witness verifier retained; no seed uses the plant.

 // §59: exact collective zero-break corridor using the existing SCC
 // receiver. Each satisfied occurrence is strengthened to a binary
 // clause containing a true incumbent anchor. Refusal is not UNSAT.
 function safeCorridor(n,F,x,B,policy=0){
  const H=[],bad=[],truth=l=>Boolean(x&bit(Math.abs(l)))===(l>0);
  const units=new Set();
  for(let c of F){B.pay(1+c.length);if(c.length===1&&truth(c[0]))units.add(c[0])}
  for(let j=0;j<F.length;j++){
   let c=F[j];B.pay(1+c.length*(n+1));let T=c.filter(truth);
   if(!T.length){bad.push(j);continue}
   if(c.length<=2){H.push(c);continue}
   const a=T[policy%T.length],U=c.filter(l=>l!==a&&!units.has(-l));
   B.pay(1+c.length);
   H.push(U.length?[a,U[policy%U.length]]:[a]);
  }
  if(!bad.length)return {y:x,before:0,after:0,moved:0};
  const tested=new Set();
  for(let j of bad)for(let l of F[j]){
   B.pay();if(tested.has(l))continue;tested.add(l);
   const I=implicationChart(n,H.concat([[l]]),B);
   if(I.bad)continue;
   B.pay(1+n+F.reduce((a,c)=>a+1+c.length*(n+1),0));
   let after=0,made=0,broken=0,moved=0;
   for(let c of F){let p=valid([c],x),q=valid([c],I.x);after+=Number(!q);made+=Number(!p&&q);broken+=Number(p&&!q)}
   for(let d=x^I.x;d;d&=d-1n){B.pay(n+1);moved++}
   ck(broken===0&&made>0&&after+made===bad.length,'checked collective zero-break');
   return {y:I.x,before:bad.length,after,moved,made,broken}
  }
  return null
 }
 function corridorAcquire(n,input,cap,initial=0n){
  let B=new Work(cap),stats={moves:0,attempts:0,maxMove:0,initial:null,remaining:null};
  try{
   let F=source(n,input,B).filter(c=>{B.pay(1+c.length*c.length);return !c.some(l=>c.includes(-l))}),x=initial;
   let V=1+n+input.reduce((a,c)=>a+1+c.length*(n+1),0);
   B.pay(V);stats.initial=stats.remaining=F.filter(c=>!valid([c],x)).length;
   while(stats.remaining){
    let q=null;
    for(let p=0;p<3&&!q;p++){B.pay();stats.attempts++;q=safeCorridor(n,F,x,B,p)}
    if(!q)return {status:'UNKNOWN',work:cap-B.left,stats,incumbent:String(x)};
    ck(q.before===stats.remaining&&q.after<q.before);x=q.y;stats.remaining=q.after;stats.moves++;stats.maxMove=Math.max(stats.maxMove,q.moved);
   }
   B.pay(V);ck(valid(input,x),'original corridor witness');
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }

 // Reverse weld: arbitrary width<=3 CNF becomes ONE initial defect.
 // Gate each clause by fresh s. Split a width-four gate with a fresh
 // auxiliary t initialized false: (!s or a or t) & (!t or b or c).

 // §60: exact whole-source productive relation, no binary-profile
 // enumeration. Keep satisfied clauses, OR all literals of false
 // clauses. A model preserves ALL old successes and makes at least
 // one new success. This is one SAT query, not an assumed cheap move.
 function productiveSource(n,F,x,B){
  let H=[],R=new Set(),defect=0;
  for(let c of F){B.pay(1+c.length*(n+1));if(valid([c],x))H.push(c);
   else{defect++;for(let l of c){B.pay();R.add(l)}}}
  const repair=[...R];B.pay(1+repair.length);
  return {F:defect?H.concat([repair]):H,defect,repair}
 }

// §78: actual productive-move cube. Source-bound original ordered
// occurrence ledger; do not mistake commutation for acquisition.
// Johl Brown / DASHI, agent-assisted; governed cube #1559 0c1ec49b,
// pointed weighted reindex #1559 e6d5ff55 (conceptual donor).
function repairCubeLedger(n,F,x,y,masks,B){
 const all=(1n<<BigInt(n))-1n,changed=x^y;
 ck(x>=0n&&y>=0n&&((x|y)&~all)===0n,"cube source");
 let covered=0n,owner=Array(n+1).fill(-1);
 for(let j=0;j<masks.length;j++){
  let a=masks[j];B.pay(1+n);ck(a>0n&&(a&~changed)===0n&&(a&covered)===0n,"cube partition");
  covered|=a;for(let v=1;v<=n;v++){B.pay(n+1);if(a&bit(v))owner[v]=j}
 }
 ck(covered===changed,"cube covers endpoint");
 let retained=[],repair=[],unrepairable=[],obstruction=null;
 for(let j=0;j<F.length;j++){
  let c=F[j],old=new Map(),next=new Map();
  B.pay(1+c.length*(n+1));
  for(let l of c){
   let v=Math.abs(l);ck(Number.isInteger(v)&&v>0&&v<=n,"cube literal");
   let a=owner[v],pos=l>0;
   if(Boolean(x&bit(v))===pos)old.set(a,l);
   if(Boolean(y&bit(v))===pos)next.set(a,l)
  }
  if(old.size){
   let stable=null;
   for(let [a,l] of old){B.pay();if(next.has(a)){stable=[a,l,next.get(a)];break}}
   if(stable===null){
    // All old-supporting sheets choose the new endpoint; all other
    // sheets choose the old endpoint. A retained clause is false.
    let subset=0n;for(let a of old.keys()){B.pay(1+n);if(a>=0)subset|=bit(a+1)}
    ck(!old.has(-1),"fixed support");obstruction={clause:j,subset:String(subset)};break
   }
   retained.push({clause:j,axis:stable[0],old:stable[1],next:stable[2]})
  }else if(next.size){
   const axes=[...next.keys()].sort((a,b)=>a-b);B.pay(1+axes.length*axes.length);
   ck(!axes.includes(-1),"unchanged false");repair.push({clause:j,axes})
  }else unrepairable.push(j)
 }
 return {retained,repair,unrepairable,obstruction}
}
function coarsenRepairCube(n,F,x,y,B){
 const parent=seq(n+1);let joins=0;
 function root(v){while(parent[v]!==v){B.pay();v=parent[v]}B.pay();return v}
 for(let c of F){
  let a=[],z=[];B.pay(1+c.length*(n+1));
  for(let l of c){let v=Math.abs(l),p=l>0;if(Boolean(x&bit(v))===p)a.push(v);if(Boolean(y&bit(v))===p)z.push(v)}
  if(!a.length)continue;
  if(!z.length)return null; // actual endpoint breaks a clause
  const A=new Set(a.map(root));if(z.some(v=>A.has(root(v))))continue;
  let u=root(a[0]),v=root(z[0]);ck(u!==v,"coarsen join");parent[v]=u;joins++;B.pay()
 }
 let M=new Map();
 for(let i=1;i<=n;i++){B.pay(n+1);if((x^y)&bit(i)){let j=root(i);M.set(j,(M.get(j)??0n)|bit(i))}}
 let masks=[...M.values()],ledger=repairCubeLedger(n,F,x,y,masks,B);
 ck(ledger.obstruction===null,"coarsened cube");
 return {masks,joins,...ledger}
}
function cubeVertex(x,masks,subset){for(let j=0;j<masks.length;j++)if(subset&bit(j+1))x^=masks[j];return x}
function repairCubeCampaign(){
 let seed=78123,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
 let cases=0,vertices=0,edges=0,obstructions=0,coarsened=0,productive=0,coarsenedVertices=0,mixed=0;
 const E=(F,x)=>F.filter(c=>!valid([c],x)).length;
 const checkCube=(F,x,y,masks,L,enumerate)=> {
  let d=masks.length,cap=1<<d,base=E(F,x),vals=[];
  for(let z=0;z<cap;z++){
   let u=cubeVertex(x,masks,BigInt(z));
   let preserves=F.every(c=>!valid([c],x)||valid([c],u));
   if(L.obstruction===null){
    ck(preserves,"all retained");let made=L.repair.filter(r=>r.axes.some(a=>z>>a&1)).length;
    ck(base-E(F,u)===made,"original weighted coverage");vals[z]=made
   }
   if(enumerate)vertices++;else coarsenedVertices++
  }
  if(L.obstruction){
   let w=cubeVertex(x,masks,BigInt(L.obstruction.subset)),c=F[L.obstruction.clause];
   ck(valid([c],x)&&!valid([c],w),"literal obstruction");obstructions++;return
  }
  for(let z=0;z<cap;z++)for(let j=0;j<d;j++)if(!(z>>j&1)){
   ck(vals[z]<=vals[z|1<<j],"monotone edge");edges++
  }
  // Boolean-lattice Mobius transform: exact multiplicity of overlap
  // in repair-axis supports, not an unsigned spectral approximation.
  for(let j=0;j<d;j++)for(let z=0;z<cap;z++)if(z>>j&1)vals[z]-=vals[z^(1<<j)];
  for(let z=1;z<cap;z++){
   let I=seq(d).filter(j=>z>>j&1),count=L.repair.filter(r=>I.every(j=>r.axes.includes(j))).length;
   ck(vals[z]===(I.length%2?count:-count),"higher-order signed multiplicity");mixed++
  }
 };
 for(let n=1;n<=8;n++)for(let t=0;t<80;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  if(t%5===0&&F.length)F.push([...F[0]]); // preserve occurrence mass
  let x=BigInt(rnd(1<<n)),y=BigInt(rnd(1<<n)),masks=seq(n).filter(i=>(x^y)&bit(i+1)).map(i=>bit(i+1));
  let B=new Work(100000000),L=repairCubeLedger(n,F,x,y,masks,B);
  let exhaustive=seq(1<<masks.length).every(z=>F.every(c=>!valid([c],x)||valid([c],cubeVertex(x,masks,BigInt(z)))));
  ck(exhaustive===(L.obstruction===null),"stable iff all cube vertices");checkCube(F,x,y,masks,L,true);
  let C=coarsenRepairCube(n,F,x,y,B),safe=F.every(c=>!valid([c],x)||valid([c],y));
  ck(Boolean(C)===safe,"coarsen iff endpoint safe");
  if(C){coarsened++;productive+=Number(C.repair.length>0);checkCube(F,x,y,C.masks,C,false)}
  cases++
 }
 // Three-way coverage: every nonempty subset repairs the same two
 // repeated clauses, so the cubic coefficient is +2, not zero.
 let F=[[1,2,3],[1,2,3]],B=new Work(1000000),C=coarsenRepairCube(3,F,0n,7n,B);
 ck(C.masks.length===3&&C.repair.length===2,"cubic occurrence control");checkCube(F,0n,7n,C.masks,C,false);
 // Pure 3-way breaking at base: all singleton and pair vertices safe.
 let D=[[-1,-2,-3]],R=repairCubeLedger(3,D,0n,7n,[1n,2n,4n],B);
 ck(R.obstruction&&R.obstruction.subset==="7"&&seq(7).every(z=>valid(D,BigInt(z))),"higher obstruction");
 let traps=[];
 for(let n of [4,16,64,128,256]){
  let F=[[1]];for(let i=1;i<n;i++)F.push([-i,i+1],[i,-i-1],[-i,i+1],[i,-i-1]);
  let B=new Work(100000000),C=coarsenRepairCube(n,F,0n,(1n<<BigInt(n))-1n,B);
  ck(C.masks.length===1&&C.repair.length===1&&C.joins===n-1,"equality trap");
  traps.push({n,axes:C.masks.length,joins:C.joins,work:B.cap-B.left})
 }
 let policy=[];
 for(let n of [4,16,64]){
  let F=[[1]];for(let i=1;i<n;i++)F.push([-i,i+1],[i,-i-1]);
  let z=exactProductiveAcquire(n,F,100000000,0n,true);
  ck(z.status==="WITNESS"&&valid(F,BigInt(z.witness))&&z.stats.cubes>0,"actual cube policy");policy.push({n,...z})
 }
 ck(exactProductiveAcquire(1,[[1]],0,0n,true).status==="UNKNOWN","budget refusal");
 return {cases,vertices,edges,obstructions,coarsened,productive,coarsenedVertices,mixed,traps,policy}
}


// §78: exact partition of incumbent-satisfied constraints. Only the
// disjunction of currently false clause literals may cross components.
// No target endpoint supplied. Uses the original watched solver/replay.
// Source-bound monotone satisfied incidence; preserve ordered occurrence
// identity. No cost-free acquisition or changed solver.
function retainedSatisfiedComponentIndex(n,B){
 const parent=seq(n+1),size=parent.map(()=>1),seen=new Set(),kept=new Set();
 B.pay(2*n+2);
 let ingressed=0,joins=0,observations=0;
 const root=v=>{while(parent[v]!==v){B.pay();v=parent[v]}B.pay();return v};
 function join(a,b){a=root(a);b=root(b);if(a===b)return;if(size[a]<size[b])[a,b]=[b,a];parent[b]=a;size[a]+=size[b];joins++;B.pay(2)}
 function observe(raw){
  const prior=seen.size,now=new Set(),H=[];let retained=0;
  observations++;
  for(let c of raw){
   B.pay(2);ck(!now.has(c),"repeated occurrence identity");now.add(c);
   if(seen.has(c))retained++;
   else{
    seen.add(c);ingressed++;B.pay(1+c.length*c.length);
    if(!c.some(l=>c.includes(-l))){
     ck(c.length>0,"retained nonempty");kept.add(c);
     for(let l of c){B.pay();join(Math.abs(c[0]),Math.abs(l))}
    }
   }
   if(kept.has(c)){B.pay();H.push(c)}
  }
  ck(retained===prior,"nonmonotone retained satisfied occurrence index");
  ck(joins<=Math.max(0,n-1),"partition join budget");
  return {root,H};
 }
 return {observe,stats:()=>({partitionIngress:ingressed,partitionJoins:joins,partitionObservations:observations})};
}
function componentProductive(n,Q,x,B,index=null){
 ck(Q.defect>0,"nonterminal query");
 let root,H;
 if(index){({root,H}=index.observe(Q.F.slice(0,-1)))}
 else{
  const parent=seq(n+1),size=parent.map(()=>1);root=v=>{while(parent[v]!==v){B.pay();v=parent[v]}B.pay();return v};
  const join=(a,b)=>{a=root(a);b=root(b);if(a===b)return;if(size[a]<size[b])[a,b]=[b,a];parent[b]=a;size[a]+=size[b];B.pay(2)};
  B.pay(2*n+2);
  H=Q.F.slice(0,-1).filter(c=>{B.pay(1+c.length*c.length);return !c.some(l=>c.includes(-l))});
  for(let c of H){ck(c.length>0,"retained nonempty");for(let l of c){B.pay();join(Math.abs(c[0]),Math.abs(l))}}
 }
 let blocks=new Map();
 for(let i=1;i<=n;i++){B.pay();let r=root(i);if(!blocks.has(r))blocks.set(r,{vars:[],clauses:[],repair:[]});blocks.get(r).vars.push(i)}
 for(let c of H){B.pay();blocks.get(root(Math.abs(c[0]))).clauses.push(c)}
 for(let l of Q.repair){B.pay();blocks.get(root(Math.abs(l))).repair.push(l)}
 let calls=0,empties=0,unknown=0,maxWidth=0,components=blocks.size,repairComponents=0,partitionWidth=0;
 for(let C of blocks.values()){B.pay();if(C.repair.length)repairComponents++;partitionWidth=Math.max(partitionWidth,C.vars.length)}
 const result=(status,extra={})=>({status,components,repairComponents,calls,empties,unknown,maxWidth,partitionWidth,...extra});
 for(let C of blocks.values()){
  if(!C.repair.length)continue;
  let ids=new Map(C.vars.map((v,i)=>[v,i+1])),G=C.clauses.concat([C.repair]).map(c=>c.map(l=>Math.sign(l)*ids.get(Math.abs(l))));
  B.pay(1+C.vars.length+G.reduce((a,c)=>a+1+c.length,0));
  calls++;maxWidth=Math.max(maxWidth,C.vars.length);
  let z=unitGeometrySolve(C.vars.length,G,Math.floor(B.left/2),"watched");B.pay(z.work);
  if(z.status==="EMPTY"){ck(verifyUnit(C.vars.length,G,z.receipt,B),"component empty replay");empties++;continue}
  if(z.status!=="WITNESS"){unknown++;continue}
  let w=BigInt(z.witness),y=x;for(let j=0;j<C.vars.length;j++){B.pay(n+1);let v=bit(C.vars[j]);y=w&bit(j+1)?y|v:y&~v}
  B.pay(1+n+Q.F.reduce((a,c)=>a+1+c.length*(n+1),0));
  ck(valid(Q.F,y),"component original productive reopening");
  return result("WITNESS",{witness:String(y)})
 }
 return result(unknown?"UNKNOWN":"NO_PRODUCTIVE")
}
function componentIncrementalCampaign(){
 let seed=20261207,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 let cases=0,positive=0,unknown=0,cohorts=[];
 for(let n=1;n<=7;n++)for(let t=0;t<40;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
  if(t%5===0)F.push([1,-1],[1,-1]);
  let x=BigInt(rnd(1<<n)),a=exactProductiveAcquire(n,F,20000000,x,"component"),b=exactProductiveAcquire(n,F,20000000,x,"component-incremental");
  ck(a.status===b.status&&a.witness===b.witness,"same productive acquisition");
  ck(a.stats.moves===b.stats.moves&&a.stats.maxPartitionWidth===b.stats.maxPartitionWidth,"same component geometry");
  if(b.status==="WITNESS"){ck(valid(F,BigInt(b.witness)));positive++}else unknown++;
  ck((b.stats.partitionIngress??0)<=F.length&&(b.stats.partitionJoins??0)<=n-1,"monotone occurrence budget");cases++;
 }
 for(let k of [4,16])for(let bridged of [false,true]){
  let n=4*k,F=[];
  for(let j=0;j<k;j++){let a=4*j+1;for(let i=a;i<a+3;i++)F.push([-i,i+1],[i,-i-1]);F.push(bridged?[a,4*((j+1)%k)+1]:[a])}
  let a=exactProductiveAcquire(n,F,100000000,0n,"component"),b=exactProductiveAcquire(n,F,100000000,0n,"component-incremental");
  ck(a.status==="WITNESS"&&b.status==="WITNESS"&&a.witness===b.witness,"actual component cohort");
  ck(a.stats.maxPartitionWidth===b.stats.maxPartitionWidth&&b.stats.partitionJoins<=n-1,"same cohort geometry");
  cohorts.push({k,n,bridged,baselineWork:a.work,indexedWork:b.work,ingress:b.stats.partitionIngress,joins:b.stats.partitionJoins,moves:b.stats.moves,width:b.stats.maxPartitionWidth});
 }
 let B=new Work(1000),I=retainedSatisfiedComponentIndex(2,B),a=[1],b=[2];I.observe([a,b]);let refused=false;
 try{I.observe([a])}catch(e){refused=String(e).includes("nonmonotone")}
 ck(refused,"nonmonotone stale index refused");
 ck(exactProductiveAcquire(1,[[1]],0,0n,"component-incremental").status==="UNKNOWN","meter refusal");
 return {cases,positive,unknown,cohorts,refused};
}
function componentProductiveCampaign(){
 let seed=78817,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,found=0,empty=0,points=0,splits=0;
 for(let n=1;n<=7;n++)for(let t=0;t<80;t++){
  let B=new Work(100000000),F=source(n,seq(rnd(4*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B),x=BigInt(rnd(1<<n)),Q=productiveSource(n,F,x,B);
  if(!Q.defect)continue;
  let z=componentProductive(n,Q,x,B),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++){points++;exists||=valid(Q.F,y)}
  ck(z.status===(exists?"WITNESS":"NO_PRODUCTIVE"),"component iff original productive query");
  if(exists){found++;ck(valid(Q.F,BigInt(z.witness)))}else empty++;
  cases++;splits+=Number(z.repairComponents>1)
 }
 let cohorts=[];
 for(let bridged of [false,true])for(let k of [4,16,64]){
  const n=4*k,F=[];
  for(let j=0;j<k;j++){let a=4*j+1;for(let i=a;i<a+3;i++)F.push([-i,i+1],[i,-i-1]);F.push(bridged?[a,4*((j+1)%k)+1]:[a])}
  let B=new Work(100000000),Q=productiveSource(n,F,0n,B),initial=componentProductive(n,Q,0n,B);
  ck(initial.status==="WITNESS"&&initial.partitionWidth===4&&initial.repairComponents===k,"initial source-only partition");
  let z=exactProductiveAcquire(n,F,100000000,0n,"component");
  ck(z.status==="WITNESS"&&valid(F,BigInt(z.witness)),"component acquisition "+JSON.stringify({k,bridged,z}));
  ck(bridged?z.stats.maxPartitionWidth>4:z.stats.maxPartitionWidth===4,"dynamic interaction control");
  cohorts.push({k,n,bridged,initialWidth:initial.partitionWidth,work:z.work,stats:z.stats})
 }
 ck(exactProductiveAcquire(1,[[1]],0,0n,"component").status==="UNKNOWN","meter refusal");
 return {cases,found,empty,points,splits,cohorts}
}


// §79: incumbent-relative demand closure; no target assignment supplied.
// In flip coordinates, true literals become negative, false positive.
// A broken retained clause demands at least one additional flip. Keep
// every alternative, and only expand actually broken occurrences.
// Horn closure is classical; DASHI integration with original query and
// source-bound negative certificate. No uniform bound on branching.

// §80: checked upward obstruction transport on immutable retained H.
// Reuse original binary conflict and factored replay. Classical
// resolution/subsumption; Johl Brown / DASHI integration.

// A partial negative DAG from a successful search proves each of
// its nodes, NOT the complete query. Original signed clauses survive
// monotone retained-source growth; relative masks do not.
function supportGuardPublish(n,Q,x,P,B){
 ck(P&&P.learned===true&&P.roots.length===0&&verifySupportDemand(n,Q,x,P,B,true),"partial core replay");
 let out=[];
 for(let a of P.nodes){let c=[],k=BigInt(a.core);for(let i=1;i<=n;i++){B.pay(n+1);if(k&bit(i))c.push(x&bit(i)?i:-i)}ck(valid([c],x),"guard holds at incumbent");out.push(c)}
 return out
}
function supportArchiveQuery(n,F,x,guards,B){
 let Q=productiveSource(n,F,x,B);if(!Q.defect)return Q;
 for(let c of guards){B.pay(1+c.length*(n+1));ck(valid([c],x),"retained guard at rechart")}
 return {...Q,F:Q.F.slice(0,-1).concat(guards,[Q.F.at(-1)])}
}
function supportArchiveAppend(n,Q,x,P,guards,B){
 if(!P)return [];
 let known=new Set(Q.F.slice(0,-1).map(c=>{B.pay(1+c.length*c.length);return key(c)})),newGuards=[];
 for(let c of supportGuardPublish(n,Q,x,P,B)){B.pay(1+c.length*c.length);let k=key(c);if(!known.has(k)){known.add(k);newGuards.push(c)}}
 return newGuards
}
function replaySupportArchive(n,input,initial,ledger,B){
 let F=source(n,input,B),x=initial,guards=[];
 for(let e of ledger){
  B.pay(n+1);if(!e||e.x!==String(x)||typeof e.y!=="string"||!/^\d+$/.test(e.y)||e.y.length>n+1)return null;
  let y=BigInt(e.y);if(y>>BigInt(n))return null;
  let Q=supportArchiveQuery(n,F,x,guards,B);if(!Q.defect||!valid(Q.F,y))return null;
  if(e.proof!==null&&(!e.proof||e.proof.learned!==true||!Array.isArray(e.proof.roots)||e.proof.roots.length||!verifySupportDemand(n,Q,x,e.proof,B,true)))return null;
  let next=supportArchiveAppend(n,Q,x,e.proof,guards,B);
  if(JSON.stringify(next)!==JSON.stringify(e.guards)||!valid(next,y))return null;
  B.pay(1+F.reduce((a,c)=>a+1+c.length*(n+1),0));guards.push(...next);x=y
 }
 return {x:String(x),guards,complete:valid(F,x)}
}
function supportArchiveCampaign(){
 const F=[[1],[5],[-1,2,3],[-2,4],[-4],[-5,2,6]],n=6;
 let a=exactProductiveAcquire(n,F,10000000,0n,"support-learn"),z=exactProductiveAcquire(n,F,10000000,0n,"support-archive"),B=new Work(10000000);
 ck(a.status==="WITNESS"&&z.status==="WITNESS"&&z.ledger.length>=2,"multi-incumbent");
 let replay=replaySupportArchive(n,F,0n,z.ledger,B);ck(replay&&replay.complete&&replay.x===z.witness&&z.stats.retainedGuards>0,"original cross-incumbent replay");
 let P=JSON.parse(JSON.stringify(z.ledger)),i=P.findIndex(e=>e.guards.length);ck(i>=0);P[i].guards[0]=[1];ck(replaySupportArchive(n,F,0n,P,B)===null,"signed guard tamper");
 let seed=89123,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,positive=0,multi=0,learned=0;
 for(let n=1;n<=7;n++)for(let t=0;t<40;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n)),z=exactProductiveAcquire(n,F,10000000,x,"support-archive"),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++)exists||=valid(F,y);
  ck((z.status==="WITNESS")===exists,"original full acquisition");
  if(exists){let r=replaySupportArchive(n,F,x,z.ledger,new Work(10000000));ck(r&&r.complete&&r.x===z.witness,"independent archive replay");positive++;multi+=Number(z.ledger.length>1);learned+=z.stats.retainedGuards??0}cases++
 }
 return {cases,positive,multi,learned,fixture:{baseline:a,retained:z,replay},tamper:1}
}

function supportBinaryCore(n,H,x,mask,B){
 const G=[],orig=[],y=x^mask;
 for(let j=0;j<H.length;j++){
  let c=H[j],r=[],pass=false;B.pay(1+c.length*(n+1));
  for(let l of c){if(mask&bit(Math.abs(l))){if(valid([[l]],y)){pass=true;break}}else r.push(l)}
  if(!pass&&r.length<=2){G.push(r);orig.push(j)}
 }
 const I=implicationChart(n,G,B);if(!I.bad)return null;
 const proof=binaryConflict(H,G,orig,I.conflict??0,B);
 ck(verifyBinaryConflict(n,H,proof,B),"original binary conflict");
 const factored=factorConflict(proof,B);
 if(factored){const v=replayFactoredCompact(n,H,factored,B);ck(v&&key(v.view(-1))===key(proof.clause),"original compact factored root")}
 let core=0n;
 for(let l of proof.clause){B.pay(n+1);let b=bit(Math.abs(l));ck((mask&b)!==0n&&!valid([[l]],y),"guard is activated false");core|=b}
 return {core,proof,factored}
}
function supportCoreCampaign(){
 let seed=87369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
 let cases=0,points=0,witnesses=0,empty=0,coreHits=0,binaryNodes=0,baselineWork=0,learnedWork=0,tamper=0,baselineCalls=0,learnedCalls=0;
 for(let n=1;n<=7;n++)for(let t=0;t<80;t++){
  let B=new Work(100000000),F=source(n,seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B),x=BigInt(rnd(1<<n)),Q=productiveSource(n,F,x,B);
  if(!Q.defect)continue;
  let A=new Work(100000000),L=new Work(100000000),a=supportDemand(n,Q,x,A,4096,true),z=supportDemand(n,Q,x,L,4096,true,"binary"),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++){points++;exists||=valid(Q.F,y)}
  ck(a.status===z.status&&z.status===(exists?"WITNESS":"EMPTY"),"learned exact relation");
  if(exists){witnesses++;ck(valid(Q.F,BigInt(z.witness)))}else{empty++;ck(verifySupportDemand(n,Q,x,z.receipt,B),"learned negative replay")}
  cases++;coreHits+=z.stats.coreHits;binaryNodes+=z.stats.binaryNodes;baselineWork+=A.cap-A.left;learnedWork+=L.cap-L.left;baselineCalls+=a.stats.calls;learnedCalls+=z.stats.calls
 }
 let B=new Work(10000000),F=[[1],[-1,2,3],[-2,4],[-3,4],[-4]],Q=productiveSource(5,F,0n,B);
 let a=supportDemand(5,Q,0n,B,4096,true),z=supportDemand(5,Q,0n,B,4096,true,"core");
 ck(z.status==="EMPTY"&&z.stats.coreHits>0&&verifySupportDemand(5,Q,0n,z.receipt,B),"strict subset reuse");
 const P=JSON.parse(JSON.stringify(z.receipt));let j=P.nodes.findIndex(v=>v.core!==v.mask);ck(j>=0,"strict core");P.nodes[j].core="0";ck(!verifySupportDemand(5,Q,0n,P,B),"tampered core");tamper++;
 let J=[[1],[-1,2,3],[-1,2,-3],[-1,-2,3],[-1,-2,-3]],K=productiveSource(3,J,0n,B),q=supportDemand(3,K,0n,B,4096,true,"binary");
 ck(q.status==="EMPTY"&&q.stats.binaryNodes>0&&q.receipt.nodes.some(v=>v.binary?.factored)&&verifySupportDemand(3,K,0n,q.receipt,B),"actual opposing paths");
 let R=JSON.parse(JSON.stringify(q.receipt)),i=R.nodes.findIndex(v=>v.binary?.factored);R.nodes[i].binary.factored.roots=[0,0];ck(!verifySupportDemand(3,K,0n,R,B),"factored guard tamper");tamper++;
 let U=productiveSource(3,[[1],[-1,2,3],[-2]],0n,B),w=supportDemand(3,U,0n,B,4096,true,"binary");ck(w.status==="WITNESS"&&valid(U.F,BigInt(w.witness)),"repairable obstruction");
 let policy=exactProductiveAcquire(3,[[1],[-1,2,3],[-2]],10000000,0n,"support-learn");ck(policy.status==="WITNESS","policy integration");
 ck(supportDemand(3,U,0n,B,0,true,"binary").status==="UNKNOWN","budget refusal");
 return {cases,points,witnesses,empty,coreHits,binaryNodes,baselineWork,learnedWork,baselineCalls,learnedCalls,tamper,strictReuse:{baseline:a.stats,learned:z.stats,receipt:z.receipt},opposingPaths:q.stats,policy}
}

// Source-local lookup antichain; proof node IDs and old DAGs never deleted.
// Reuse subsumeSource's first-literal indexing on relative support masks.
function supportCoreIndex(n,cores,B,packed=false,publicationWindow=0,sparse=false,grouped=false,frontierLimit=0){
 const active=new Set(),pivot=new Map(),inc=new Map(),bits=new Map();
 const stats={coreLookups:0,coreTests:0,coreInsertions:0,coreSubsumed:0,coreRetired:0,maxCoreFrontier:0};
 const unit=packed?1+Math.ceil(n/32):n+1,pay=()=>B.pay(unit);
 let stamped=false,generation=0;const cleanTokens=new WeakMap();
 ck(Number.isSafeInteger(publicationWindow)&&publicationWindow>=0&&publicationWindow<=2048,"publication window");
 const journal=[],published=new Map(),chunks=new Map(),groups=new Map();
 ck(Number.isSafeInteger(frontierLimit)&&frontierLimit>=0,"frontier limit");
 if(frontierLimit)Object.assign(stats,{coreEvictions:0,coreSlotReuse:0});
 if(grouped)Object.assign(stats,{coreGroupQueries:0,coreGroupVisits:0,coreGroupTests:0});
 if(sparse)Object.assign(stats,{coreSparseQueries:0,coreSparseWords:0});
 if(publicationWindow){B.pay(1+publicationWindow);Object.assign(stats,{corePublicationQueries:0,corePublicationTests:0,corePublicationRetired:0,corePublicationOverflow:0})}
 function members(k){let a=[];while(k){pay();let b=k&-k;a.push(b);k^=b}return a}
 function add(M,b,i){pay();if(!M.has(b))M.set(b,new Set());M.get(b).add(i)}
 function remove(M,b,i){pay();let z=M.get(b);ck(z&&z.delete(i),"core posting");if(!z.size)M.delete(b)}
 // A fixed-width packed mask is decoded once per query. Core rows retain
 // only nonzero words. Inclusion tests stop at the first missing word.
 // Meter conversion, words examined and per-candidate dispatch.
 function words(k){
  B.pay(unit);let hex=k.toString(16),a=[];
  for(let end=hex.length;end>0;end-=8){B.pay();a.push(parseInt(hex.slice(Math.max(0,end-8),end),16)>>>0)}
  return a
 }
 function queryContains(k){
  if(!sparse)return i=>{pay();return (cores[i]&k)===cores[i]};
  let a=null;
  return i=>{B.pay();if(a===null){a=words(k);stats.coreSparseQueries++}
   let z=chunks.get(i);ck(z!==undefined,"sparse core");
   for(let [j,b] of z){B.pay();stats.coreSparseWords++;if(((a[j]??0)&b)>>>0!==b)return false}
   return true
  }
 }
 function find(k){
  stats.coreLookups++;pay();
  const z=pivot.get(0n);if(z&&z.size){stats.coreTests++;return z.values().next().value}
  const contains=queryContains(k);for(let b of members(k))for(let i of pivot.get(b)??[]){stats.coreTests++;if(contains(i))return i}
  return null
 }
 // Exact extension query: a clean parent at the same publication
 // generation excludes old cores. Any new hit must contain added.
 // Tokens are issued only after a complete negative query.
 function probe(k,prior=null,added=0n){
  if(!stamped){stamped=true;Object.assign(stats,{coreDeltaLookups:0,coreDeltaFallbacks:0,coreDeltaTests:0})}
  pay();let p=prior&&cleanTokens.get(prior),hit=null,best=null;
  const extendsOne=p&&typeof added==="bigint"&&added>0n&&!(added&(added-1n))&&!(p.mask&added)&&(p.mask|added)===k;
  const age=p?generation-p.generation:Infinity;
  if(extendsOne&&(age===0||publicationWindow&&age<=publicationWindow)){
   stats.coreLookups++;stats.coreDeltaLookups++;const contains=queryContains(k);
   if(grouped){
    stats.coreGroupQueries++;pay();let group=groups.get(added),t=(group?.mask??0n)&k;
    // Ascending pivots and insertion order within each pivot exactly
    // match find(). Pivots absent from k cannot have a contained core.
    outer:while(t){pay();let b=t&-t;t^=b;stats.coreGroupVisits++;
     for(let i of group.by.get(b)){stats.coreTests++;stats.coreDeltaTests++;stats.coreGroupTests++;
      if(contains(i)){hit=i;best=b;break outer}
     }
    }
   }else for(let i of inc.get(added)??[]){stats.coreTests++;stats.coreDeltaTests++;
    if(!contains(i))continue;let b=bits.get(i)[0]??0n;
    // Both posting sets preserve insertion order on shared IDs.
    if(hit===null||b<best){hit=i;best=b}
   }
   // Old surviving cores without added were excluded by the token.
   // Only the bounded publication delta may introduce another hit.
   if(age>0){
    stats.corePublicationQueries++;
    for(let g=p.generation+1;g<=generation;g++){
     pay();let entry=journal[(g-1)%publicationWindow];
     ck(entry&&entry.g===g,"publication journal generation");
     let i=entry.i;
     if(!active.has(i)||published.get(i)!==g){stats.corePublicationRetired++;continue}
     if(cores[i]&added)continue; // already checked in incidence posting
     stats.corePublicationTests++;stats.coreTests++;
     if(!contains(i))continue;
     let b=bits.get(i)[0]??0n;
     if(hit===null||b<best||b===best&&g<(published.get(hit)??0)){hit=i;best=b}
    }
   }
  }else{if(publicationWindow&&extendsOne&&age>publicationWindow)stats.corePublicationOverflow++;stats.coreDeltaFallbacks++;hit=find(k)}
  let token=null;
  if(hit===null){B.pay();token={};cleanTokens.set(token,{mask:k,generation})}
  return {hit,token}
 }
 // Plan and meter before publishing any posting change. Refusal
 // preserves the active frontier and proof IDs; meter is NOT refunded.
 function groupPut(b,p,i){let g=groups.get(b);if(!g){g={mask:0n,by:new Map()};groups.set(b,g)}
  let s=g.by.get(p);if(!s){s=new Set();g.by.set(p,s);g.mask|=p}s.add(i)}
 function groupDrop(b,p,i){let g=groups.get(b),s=g?.by.get(p);ck(s&&s.delete(i),"group retirement");
  if(!s.size){g.by.delete(p);g.mask&=~p}if(!g.by.size)groups.delete(b)}
 function retire(i){let a=bits.get(i);if(grouped)for(let b of a)groupDrop(b,a[0],i);const del=(M,b)=>{let z=M.get(b);ck(z&&z.delete(i),"core posting");if(!z.size)M.delete(b)};del(pivot,a[0]??0n);for(let b of a)del(inc,b);active.delete(i);bits.delete(i);stats.coreRetired++}
 function insert(i){
  ck(Number.isSafeInteger(i)&&i>=0&&i<cores.length&&!active.has(i),"proof id");
  let prior={...stats};
  try{
   let k=cores[i];ck(typeof k==="bigint"&&k>=0n&&(k>>BigInt(n))===0n,"core range");let j=find(k);if(j!==null){stats.coreSubsumed++;return frontierLimit?{accepted:false,retired:[]}:undefined}
   let a=members(k),cand;
   if(packed==="rare"&&a.length){let j=0;for(let i=1;i<a.length;i++){pay();if((pivot.get(a[i])?.size??0)<(pivot.get(a[j])?.size??0))j=i}if(j)[a[0],a[j]]=[a[j],a[0]]}
   if(!a.length)cand=active;else{let b=a[0];for(let c of a){pay();if((inc.get(c)?.size??0)<(inc.get(b)?.size??0))b=c}cand=inc.get(b)??[]}
   let ids=[...cand],drop=[];B.pay(1+ids.length);
   for(let j of ids){pay();stats.coreTests++;if((cores[j]&k)===k)drop.push(j)}
   // Bounded active observer, not a bound on historical proof DAGs.
   // Subsumption is handled first. If still full, retire the oldest
   // surviving active entry. A retirement can only remove possible hits.
   let evicted=0;
   if(frontierLimit&&active.size-drop.length>=frontierLimit){
    const gone=new Set(drop);B.pay(1+drop.length);
    for(let j of active){B.pay();if(!gone.has(j)){drop.push(j);evicted=1;break}}
    ck(evicted===1,"bounded frontier victim")
   }
   if(frontierLimit)B.pay(2+drop.length);
   // Precharge all exact retirement and publication operations.
   for(let j of drop){let bs=bits.get(j);ck(active.has(j)&&pivot.get(bs[0]??0n)?.has(j)&&bs.every(b=>inc.get(b)?.has(j)),"retire guard");B.pay(unit*(2*bs.length+3)+(grouped?unit*bs.length:0))}
   let sparseRow=null;
   if(sparse){sparseRow=[];let z=words(k);for(let j=0;j<z.length;j++){B.pay();if(z[j]){B.pay(2);sparseRow.push([j,z[j]])}}B.pay(1+drop.length)}
   B.pay(unit*(2*a.length+3)+(stamped?1:0)+(publicationWindow&&stamped?2+drop.length:0)+(grouped?unit*a.length:0));
   // No meter calls below this point: one synchronous publication.
   for(let j of drop){retire(j);if(publicationWindow)published.delete(j);if(sparse)chunks.delete(j)}
   active.add(i);bits.set(i,a);if(sparse)chunks.set(i,sparseRow);
   const put=(M,b)=>{if(!M.has(b))M.set(b,new Set());M.get(b).add(i)};
   put(pivot,a[0]??0n);for(let b of a){put(inc,b);if(grouped)groupPut(b,a[0],i)}
   stats.coreInsertions++;stats.maxCoreFrontier=Math.max(stats.maxCoreFrontier,active.size);if(stamped){generation++;if(publicationWindow){published.set(i,generation);journal[(generation-1)%publicationWindow]={g:generation,i}}}
   if(frontierLimit){stats.coreEvictions+=evicted;ck(active.size<=frontierLimit,"frontier cap");return {accepted:true,retired:drop}}
  }catch(e){if(e instanceof Refusal){Object.assign(stats,prior)}throw e}
 }
 return {find,probe,insert,stats,frontier:()=>[...active]}
}


// §81: guard-before-write fault tests and semantic exponential
// antichain reverse family on a linear-literal-size retained CNF.

// Exact existential extension projection using the ORIGINAL factorDAG.
// First n variables are activation pins; last n are final assignment.
// The result is a factored obstruction predicate, not an enumerated
// frontier. Failure to finish projection is UNKNOWN.
function supportObstructionProjection(n,H,x,B,order=seq(n).map(i=>i+1),seedDomain=null,bucketed=false){
 ck(order.length===n&&new Set(order).size===n&&order.every(v=>Number.isSafeInteger(v)&&v>=1&&v<=n),"extension elimination order");
 const G=factorDAG(2*n,B),factors=[];
 let allowed=null,allowedMask=0n;
 if(seedDomain!==null){allowed=new Set(seedDomain);B.pay(1+seedDomain.length*(n+1));for(let v of allowed){ck(Number.isSafeInteger(v)&&v>=1&&v<=n,'activation domain');allowedMask|=bit(v)}}
 function admitMask(mask){if(allowed!==null){B.pay(n+1);ck(mask>=0n&&(mask&~allowedMask)===0n,'outside projected activation domain')}}
 for(let c of H){B.pay(1+c.length);factors.push(G.any(c.map(l=>Math.sign(l)*(n+Math.abs(l)+1))))}
 for(let i=1;i<=n;i++){if(allowed!==null){B.pay();if(!allowed.has(i))continue}B.pay(n+1);let y=n+i+1;factors.push(G.or(-(i+1),x&bit(i)?-y:y))}
 const z=(bucketed?G.projectBuckets:G.project)(factors,order.map(v=>n+v)),root=-G.all(z.factors);
 B.pay(2*n+1);ck((G.support[Math.abs(root)]>>BigInt(n))===0n,"only activation coordinates survive");
 return {G,root,peak:z.peak,obstruct:mask=>{admitMask(mask);return G.evaluator(mask)(root)},obstructSeeds:seeds=>{for(let v of seeds)admitMask(bit(v));return G.singletonBatch(root,seeds)},obstructSparse:seeds=>{for(let v of seeds)admitMask(bit(v));return G.singletonSparse(root,seeds,true)},reopen:mask=>{
  admitMask(mask);
  ck(!G.evaluator(mask)(root),"inhabited extension");
  let y=G.reopen(z,mask)>>BigInt(n);
  B.pay(1+n+H.reduce((a,c)=>a+1+c.length*(n+1),0));
  ck(valid(H,y)&&((x^y)&mask)===mask,"original extension reopening");return y
 }}
}


// §82: demand-restricted consumer. The complete obstruction predicate
// is not needed: Q.H AND OR(repair literals) is the exact scalar query.
// Reuse support closure, affine/SCC factor projection and original
// watched solver. Geometric restart schedule charges failed arms and
// negative replay; no oracle for the cheapest successful arm.
function adaptiveProductive(n,Q,x,B,projectionRace=false){
 const start=B.left,attempts=[],arms=projectionRace?["restricted-reverse","bucketed"]:["support","affine","watched"];
 let round=0,quantum=64;
 while(B.left>0){
  let any=false;
  for(let name of arms){
   if(B.left<2)break;
   B.pay();const cap=Math.min(quantum,B.left),A=new Work(cap);let z={status:"UNKNOWN"};
   try{
    if(projectionRace){
     z=projectedProductive(n,Q,x,A,name);
     if(z.status==="NO_PRODUCTIVE")z={...z,status:"EMPTY"};
    }else if(name==="support"){
     z=supportDemand(n,Q,x,A,Number.MAX_SAFE_INTEGER,true,"indexed-core");
     if(z.status==="EMPTY"&&!verifySupportDemand(n,Q,x,z.receipt,A))z={status:"UNKNOWN"}
    }else{
     const q=unitGeometrySolve(n,Q.F,A.left,name==="affine"?"implication-factor":"watched");A.pay(q.work);z=q;
     if(z.status==="EMPTY"&&!verifyUnit(n,Q.F,z.receipt,A))z={status:"UNKNOWN"}
    }
    if(z.status==="WITNESS"){
     A.pay(1+n+Q.F.reduce((a,c)=>a+1+c.length*(n+1),0));ck(valid(Q.F,BigInt(z.witness)),"adaptive original productive witness")
    }
   }catch(e){if(!(e instanceof Refusal)&&!(e instanceof RangeError))throw e;z={status:"UNKNOWN"}}
   B.pay(cap-A.left);attempts.push({round,name,cap,work:cap-A.left,status:z.status});
   any=true;
   if(z.status!=="UNKNOWN")return {status:z.status==="EMPTY"?"NO_PRODUCTIVE":"WITNESS",...(z.status==="WITNESS"?{witness:z.witness}:{}),arm:name,attempts,work:start-B.left};
  }
  if(!any||B.left<2)break;
  // Capped by available budget; no overflow in the doubling schedule.
  quantum=Math.min(B.left,quantum<=Math.floor(Number.MAX_SAFE_INTEGER/2)?2*quantum:Number.MAX_SAFE_INTEGER);
  round++;
 }
 return {status:"UNKNOWN",attempts,work:start-B.left}
}
function adaptiveProductiveCampaign(){
 let seed=93187,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
 let cases=0,positive=0,negative=0,queries=0,armCounts={},work=0,baseline=0,maxRatio=0,refusals=0;
 for(let n=1;n<=7;n++)for(let t=0;t<50;t++){
  let B=new Work(100000000),F=source(n,seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B),x=BigInt(rnd(1<<n)),Q=productiveSource(n,F,x,B);
  if(!Q.defect)continue;
  let A=new Work(10000000),z=adaptiveProductive(n,Q,x,A),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++){queries++;exists||=valid(Q.F,y)}
  ck(z.status===(exists?"WITNESS":"NO_PRODUCTIVE"),"exact adaptive productive query");
  if(exists){positive++;ck(valid(Q.F,BigInt(z.witness)))}else negative++;
  // Measure the old full-predicate projection, including reverse
  // negative replay, on the identical query.
  let P=new Work(10000000),p=projectedProductive(n,Q,x,P);ck(p.status===z.status,"full projection parity");
  baseline+=P.cap-P.left;work+=z.work;maxRatio=Math.max(maxRatio,z.work/Math.max(1,P.cap-P.left));
  armCounts[z.arm]=(armCounts[z.arm]??0)+1;cases++;
 }
 let fixtures=[];
 for(let k of [2,4,8,16,32])for(let blocked of [false,true]){
  let n=3*k+1,F=[[n]],groups=seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);
  for(let [a,b,t] of groups)F.push([-a,t],[-b,t],[-n,a,b,t]);if(blocked)F.push(groups.map(g=>-g[2]));
  let z=exactProductiveAcquire(n,F,100000000,0n,"support-adaptive");
  ck(blocked?z.status==="UNKNOWN"&&z.stats.empty:z.status==="WITNESS"&&valid(F,BigInt(z.witness)),"gated adaptive");
  fixtures.push({k,blocked,work:z.work,status:z.status,stats:z.stats});
 }
 // Original width-three one-defect reverse, not just the factorable
 // triple family. No supplied witness. Exhaustive reference on small F.
 let lifted=0;
 for(let n=1;n<=4;n++)for(let t=0;t<30;t++){
  let B=new Work(1000000),F=seq(rnd(5*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),L=oneDefectLift(n,F,B);
  let z=exactProductiveAcquire(L.N,L.G,20000000,0n,"support-adaptive"),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++)exists||=valid(F,y);
  ck((z.status==="WITNESS")===exists,"one defect reverse");
  if(exists)ck(valid(F,BigInt(z.witness)&((1n<<BigInt(n))-1n)),"reverse original witness");else ck(z.stats.empty);
  lifted++
 }
 let F=[[1],[-1,2,3],[-2]],B=new Work(10000),Q=productiveSource(3,F,0n,B);
 for(let c=0;c<64;c++){let A=new Work(c),z=adaptiveProductive(3,Q,0n,A);ck(z.status==="UNKNOWN"&&A.left>=0&&z.work===c-A.left,"bounded refusal");refusals++}
 return {cases,positive,negative,queries,armCounts,work,baseline,maxRatio,refusals,lifted,fixtures}
}

function projectedProductive(n,Q,x,B,packed=false){
 const H=Q.F.slice(0,-1),bulkReverse=packed==='bucketed-sparse-reverse',bucketed=packed==='bucketed'||bulkReverse,restricted=packed==='restricted'||packed==='restricted-reverse'||bucketed,domain=restricted?Q.repair.map(Math.abs):null,P=supportObstructionProjection(n,H,x,B,seq(n).map(i=>i+1),domain,bucketed);let seeds=0;
 const sparse=(packed==='sparse'||restricted)?P.obstructSparse(Q.repair.map(Math.abs)):null;
 const packedDead=packed===true?P.obstructSeeds(Q.repair.map(Math.abs)):null;
 for(let l of Q.repair){B.pay(n+1);ck(!valid([[l]],x),"repair seed");let j=seeds++;let k=bit(Math.abs(l));if(!(sparse?sparse(Math.abs(l)):packed?Boolean(packedDead&(1n<<BigInt(j))):P.obstruct(k))){
  let y=P.reopen(k);ck(valid(Q.F,y),"projected original productive query");
  return {status:"WITNESS",witness:String(y),seeds,peak:P.peak}
 }}
 // Negative replay recomputes the source projection with reverse
 // elimination order, not producer-supplied factors or a bare flag.
 const R=supportObstructionProjection(n,H,x,B,seq(n).map(i=>n-i),(packed==='restricted-reverse'||bucketed)?domain:null,bucketed);
 const reverseSparse=bulkReverse?R.obstructSparse(Q.repair.map(Math.abs)):null;
 for(let l of Q.repair){B.pay(n+1);ck(reverseSparse?reverseSparse(Math.abs(l)):R.obstruct(bit(Math.abs(l))),"independent reverse elimination")}
 return {status:"NO_PRODUCTIVE",seeds,peak:Math.max(P.peak,R.peak)}
}
function adaptiveProjectionRaceCampaign(){
 let seed=369157,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 let cases=0,positive=0,negative=0,points=0,work={restricted:0,bucketed:0,race:0},witnessDifferences=0;
 for(let n=1;n<=6;n++)for(let t=0;t<40;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=>(rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n));
  let R=exactProductiveAcquire(n,F,10000000,x,"support-projected-restricted-reverse"),K=exactProductiveAcquire(n,F,10000000,x,"support-projected-bucketed"),A=exactProductiveAcquire(n,F,10000000,x,"support-adaptive-projections");
  let exists=false;for(let y=0n;y<1n<<BigInt(n);y++){exists||=valid(F,y);points++}
  for(let z of [R,K,A]){ck((z.status==="WITNESS")===exists,"projection race oracle");if(exists)ck(valid(F,BigInt(z.witness)));else ck(z.stats.empty,"checked negative, not refusal");ck(z.work<=10000000)}
  if(exists){positive++;witnessDifferences+=Number(R.witness!==A.witness)}else negative++;
  work.restricted+=R.work;work.bucketed+=K.work;work.race+=A.work;cases++;
 }
 let fixtures=[];for(let k of [2,4,8,16,32])for(let blocked of [false,true]){
  let n=3*k+1,F=[[n]],groups=seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);
  for(let [a,b,t] of groups)F.push([-a,t],[-b,t],[-n,a,b,t]);if(blocked)F.push(groups.map(g=>-g[2]));
  let rs=["support-projected-restricted-reverse","support-projected-bucketed","support-adaptive-projections"].map(mode=>exactProductiveAcquire(n,F,100000000,0n,mode));
  for(let z of rs)ck(blocked?z.status==="UNKNOWN"&&z.stats.empty:z.status==="WITNESS"&&valid(F,BigInt(z.witness)),"projection race wide");
  fixtures.push({k,blocked,work:rs.map(z=>z.work)});
 }
 let refusal=0;
 for(let cap=0;cap<128;cap++){let z=exactProductiveAcquire(3,[[1],[-1,2,3],[-2]],cap,0n,"support-adaptive-projections");ck(z.work<=cap);ck(z.status==="UNKNOWN"&&!z.stats.empty,"bounded race refusal");refusal++}
 return {cases,positive,negative,points,work,witnessDifferences,fixtures,refusal};
}

function projectedProductiveCampaign(){
 let seed=96321,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,positive=0,negative=0,multi=0,work=0;
 for(let n=1;n<=6;n++)for(let t=0;t<50;t++){
  let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n)),z=exactProductiveAcquire(n,F,10000000,x,"support-projected"),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++)exists||=valid(F,y);
  ck((z.status==="WITNESS")===exists,"projected original recovery");
  if(exists){ck(valid(F,BigInt(z.witness)));positive++;multi+=Number(z.stats.moves>1)}
  else{ck(z.stats.empty,"negative projection replay");negative++}
  cases++;work+=z.work
 }
 let fixtures=[];
 for(let k=1;k<=6;k++)for(let blocked of [false,true]){
  let n=3*k+1,F=[[n]],groups=seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);
  for(let [a,b,t] of groups)F.push([-a,t],[-b,t],[-n,a,b,t]);if(blocked)F.push(groups.map(g=>-g[2]));
  let z=exactProductiveAcquire(n,F,100000000,0n,"support-projected");
  ck(blocked?z.status==="UNKNOWN"&&z.stats.empty:z.status==="WITNESS"&&valid(F,BigInt(z.witness)),"gated factor family");
  fixtures.push({k,blocked,status:z.status,work:z.work,stats:z.stats})
 }
 ck(exactProductiveAcquire(1,[[1]],0,0n,"support-projected").status==="UNKNOWN","budget refusal");
 return {cases,positive,negative,multi,work,fixtures}
}

function packedSeedCampaign(){
 let seed=368291,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 let cases=0,lanes=0,positive=0,negative=0,scalarWork=0,packedWork=0,policy=0;
 for(let n=1;n<=7;n++)for(let t=0;t<36;t++){
  let F=source(n,seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),new Work(10000000)),x=BigInt(rnd(1<<n)),B=new Work(100000000),Q=productiveSource(n,F,x,B),H=F.filter(c=>valid([c],x)),P=supportObstructionProjection(n,H,x,B);
  let S=seq(n).map(i=>i+1).concat(seq(3).map(()=>1+rnd(n))),q=B.left;
  let expected=S.map(v=>P.obstruct(bit(v)));scalarWork+=q-B.left;q=B.left;
  let mask=P.obstructSeeds(S);packedWork+=q-B.left;
  ck(P.obstructSeeds([])===0n,"empty lanes");
  for(let j=0;j<S.length;j++){let dead=Boolean(mask&(1n<<BigInt(j)));ck(dead===expected[j],"packed scalar parity");
   let exists=false;for(let y=0n;y<(1n<<BigInt(n));y++)if(((x^y)&bit(S[j]))&&valid(H,y)){exists=true;break}ck(dead===!exists,"packed original extension");lanes++}
  if(Q.defect){let a=projectedProductive(n,Q,x,new Work(100000000)),b=projectedProductive(n,Q,x,new Work(100000000),true);ck(a.status===b.status&&a.witness===b.witness&&a.seeds===b.seeds,"packed original policy");policy++;if(a.status==="WITNESS")positive++;else negative++}
  cases++;
 }
 let wide=[];
 for(let k of [2,8,32,64]){
  let n=3*k,H=[],groups=seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);for(let [a,b,t] of groups)H.push([-a,t],[-b,t]);H.push(groups.map(g=>-g[2]));
  let B=new Work(1000000000),P=supportObstructionProjection(n,H,0n,B),S=seq(n).map(i=>i+1),q=B.left,truth=S.map(v=>P.obstruct(bit(v))),sw=q-B.left;q=B.left;let mask=P.obstructSeeds(S),pw=q-B.left;
  ck(S.every((v,i)=>truth[i]===Boolean(mask&(1n<<BigInt(i)))),"wide packed parity");
  wide.push({k,n,scalarWork:sw,packedWork:pw,peak:P.peak});
 }
 let F=[[1],[-1,2,3],[-2]],a=exactProductiveAcquire(3,F,1000000,0n,"support-projected"),b=exactProductiveAcquire(3,F,1000000,0n,"support-projected-packed");ck(a.status===b.status&&a.witness===b.witness,"whole original policy");ck(exactProductiveAcquire(3,F,0,0n,"support-projected-packed").status==="UNKNOWN","budget refusal");
 return {cases,lanes,policy,positive,negative,scalarWork,packedWork,wide};
}

function supportProjectionCampaign(){
 let seed=91471,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,queries=0,witnesses=0,dead=0,refusals=0,peak=0;
 for(let n=1;n<=6;n++)for(let t=0;t<40;t++){
  let B=new Work(100000000),F=source(n,seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B),x=BigInt(rnd(1<<n)),H=F.filter(c=>valid([c],x)),P=supportObstructionProjection(n,H,x,B);
  for(let k=0n;k<1n<<BigInt(n);k++){
   let exists=false;for(let y=0n;y<1n<<BigInt(n);y++)if(((x^y)&k)===k&&valid(H,y)){exists=true;break}
   ck(P.obstruct(k)===!exists,"source derived obstruction projection");
   if(exists){let y=P.reopen(k);ck(valid(H,y)&&((x^y)&k)===k);witnesses++}else dead++;queries++
  }cases++;peak=Math.max(peak,P.peak)
 }
 let families=[];
 for(let k of [1,2,3,4,5,8,16,32]){
  let n=3*k,H=[],groups=seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);
  for(let [a,b,t] of groups)H.push([-a,t],[-b,t]);H.push(groups.map(g=>-g[2]));
  // Local elimination of each pair before its terminal.
  let B=new Work(100000000),P=supportObstructionProjection(n,H,0n,B),all=groups.reduce((m,g)=>m|bit(g[0]),0n),points=0;
  ck(P.obstruct(all),"full hit");
  for(let g of groups){let q=all&~bit(g[0]);ck(!P.obstruct(q)&&valid(H,P.reopen(q)),"source projected missing group");points++}
  for(let j=0;j<64;j++){
   let m=0n;for(let i=1;i<=n;i++)if(rnd(2))m|=bit(i);
   let expected=groups.every(g=>g.some(v=>m&bit(v)));ck(P.obstruct(m)===expected,"independent factor family");
   if(!expected)P.reopen(m);points++
  }
  families.push({k,n,minimalCores:String(3n**BigInt(k)),nodes:P.G.nodes.length-2-2*n,peak:P.peak,points,work:B.cap-B.left})
 }
 try{supportObstructionProjection(2,[[-1,2]],0n,new Work(0));ck(false,"budget")}catch(e){ck(e instanceof Refusal);refusals++}
 return {cases,queries,witnesses,dead,peak,refusals,families}
}

function supportAntichainReverseCampaign(){
 let refusals=0,successes=0,queries=0;
 for(let cap=0;cap<240;cap++){
  let B=new Work(10000000),C=[7n,11n,12n],I=supportCoreIndex(4,C,B);
  for(let i=0;i<C.length;i++)I.insert(i);
  const prior=I.frontier(),stats=JSON.stringify(I.stats);C.push(1n);B.left=cap;
  let refused=false;try{I.insert(3)}catch(e){if(!(e instanceof Refusal))throw e;refused=true}
  if(refused){ck(JSON.stringify(I.frontier())===JSON.stringify(prior)&&JSON.stringify(I.stats)===stats,"fault atomic frontier");refusals++;C.pop()}
  else{ck(I.frontier().length===2&&I.frontier().includes(3)&&I.frontier().includes(2),"successful retirement");successes++}
  B.left=1000000;for(let q=0n;q<16n;q++){let i=I.find(q);ck((i!==null)===C.some(k=>(q&k)===k),"postfault complete lookup");queries++}
 }
 let families=[];
 for(let k=1;k<=7;k++){
  const n=3*k,F=[],groups=seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);
  for(let [a,b,t] of groups)F.push([-a,t],[-b,t]);F.push(groups.map(g=>-g[2]));
  let B=new Work(1000000000),G=factorDAG(n,B),root=G.all(groups.map(g=>G.any(g.map(v=>v+1))));
  let C=[],I=supportCoreIndex(n,C,B);
  function enumerate(i,mask){if(i===k){C.push(mask);I.insert(C.length-1);return}for(let v of groups[i])enumerate(i+1,mask|bit(v))}
  enumerate(0,0n);ck(C.length===3**k&&I.frontier().length===C.length&&I.stats.coreRetired===0,"incomparable core count");
  let checks=0,minimal=0;
  // A mask has an extension iff a group is untouched. Complete by
  // setting every touched group's terminal, leave untouched group zero.
  function check(mask,explicit){
   let completion=mask,all=true;
   for(let g of groups){let hit=g.some(v=>mask&bit(v));all&&=hit;if(hit)completion|=bit(g[2])}
   ck(valid(F,completion)===!all&&G.evaluator(mask)(root)===all,"factored obstruction and constructive extension");
   if(explicit){let j=I.find(mask);ck((j!==null)===all,"explicit frontier parity")}
   if(k<=3){let model=false;for(let y=mask;y<(1n<<BigInt(n));y++){if((y&mask)===mask&&valid(F,y)){model=true;break}}ck(model===!all,"literal semantic extension")}
   checks++
  }
  for(let mask of C){check(mask,true);for(let g of groups){let v=g.find(v=>mask&bit(v));let q=mask&~bit(v);ck(!G.evaluator(q)(root),"minimal semantic core");minimal++}}
  if(k<=4)for(let q=0n;q<(1n<<BigInt(n));q++)check(q,true);
  families.push({k,n,clauses:F.length,literalOccurrences:F.reduce((a,c)=>a+c.length,0),minimalCores:C.length,factorNodes:G.nodes.length-2-n,checks,minimal,work:B.cap-B.left})
 }
 return {refusals,successes,queries,families}
}

function supportCoreIndexCampaign(){
 let seed=99173,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
 let queries=0,insertions=0,retired=0,subsumed=0,cases=0,witnesses=0,empty=0,linearWork=0,indexedWork=0,linearCalls=0,indexedCalls=0;
 for(let n=1;n<=8;n++)for(let t=0;t<20;t++){
  let cores=[],B=new Work(100000000),I=supportCoreIndex(n,cores,B);
  for(let j=0;j<24;j++){
   let k=BigInt(rnd(1<<n));cores.push(k);I.insert(j);insertions++;
   for(let q=0n;q<1n<<BigInt(n);q++){
    let i=I.find(q);ck((i!==null)===cores.some(c=>(c&q)===c),"all-core lookup parity");
    if(i!==null)ck((cores[i]&q)===cores[i],"original proof id");queries++
   }
   let a=I.frontier();for(let i of a)for(let j of a)if(i!==j)ck((cores[i]&cores[j])!==cores[i],"minimal frontier");
  }
  retired+=I.stats.coreRetired;subsumed+=I.stats.coreSubsumed;
 }
 for(let n=1;n<=7;n++)for(let t=0;t<80;t++){
  let B=new Work(100000000),F=source(n,seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B),x=BigInt(rnd(1<<n)),Q=productiveSource(n,F,x,B);
  if(!Q.defect)continue;
  let A=new Work(100000000),L=new Work(100000000),a=supportDemand(n,Q,x,A,4096,true,"binary"),z=supportDemand(n,Q,x,L,4096,true,"indexed-core");
  ck(a.status===z.status,"original indexed relation");
  if(z.status==="WITNESS"){ck(valid(Q.F,BigInt(z.witness)),"original witness");witnesses++}
  else{ck(z.status==="EMPTY"&&verifySupportDemand(n,Q,x,z.receipt,B),"original negative replay");empty++}
  cases++;linearWork+=A.cap-A.left;indexedWork+=L.cap-L.left;linearCalls+=a.stats.calls;indexedCalls+=z.stats.calls
 }
 // Same proof survives removal from the active frontier.
 let B=new Work(100000),C=[7n,3n,1n],I=supportCoreIndex(3,C,B);I.insert(0);I.insert(1);I.insert(2);ck(I.find(7n)===2&&C[0]===7n&&I.frontier().length===1,"stable proof owner");
 let F=[[1],[5],[-1,2,3],[-2,4],[-4],[-5,2,6]],z=exactProductiveAcquire(6,F,10000000,0n,"support-archive-indexed");
 ck(z.status==="WITNESS"&&replaySupportArchive(6,F,0n,z.ledger,B)?.complete,"indexed signed archive");
 return {queries,insertions,retired,subsumed,cases,witnesses,empty,linearWork,indexedWork,linearCalls,indexedCalls,archiveWork:z.work,archiveGuards:z.stats.retainedGuards}
}

function supportDemand(n,Q,x,B,maxNodes=4096,indexed=true,learning=false){
 ck(Q.defect>0&&Number.isSafeInteger(maxNodes)&&maxNodes>=0,"support demand");
 const H=Q.F.slice(0,-1),roots=[],dead=new Map(),nodes=[],cores=[];
 const coreIndex=learning==='indexed-core'?supportCoreIndex(n,cores,B):null;
 function publishCore(k){cores.push(k);try{if(coreIndex)coreIndex.insert(cores.length-1)}catch(e){cores.pop();throw e}}
 // Reuse the signed-walk occurrence-count discipline; only changed
 // incidences are updated, with exact rollback after every child.
 const inc=seq(n+1).map(()=>[]),counts=new Int32Array(H.length),broken=new Set(),alternatives=[];
 if(indexed){B.pay(1+n+H.length);for(let j=0;j<H.length;j++){
  let c=H[j],a=[];B.pay(1+c.length*(n+1)+c.length*c.length);
  for(let l of c){let v=Math.abs(l),t=valid([[l]],x);counts[j]+=Number(t);inc[v].push([j,t?-1:1]);if(!t&&!a.includes(v))a.push(v)}
  ck(counts[j]>0,"retained original clause");alternatives.push(a)
 }}
 function flip(v,d){if(!indexed)return;for(let [j,a] of inc[v]){B.pay(3);counts[j]+=d*a;ck(counts[j]>=0,"signed incidence");if(counts[j]===0)broken.add(j);else broken.delete(j)}}
 const stats={visited:0,forced:0,branched:0,cacheHits:0,maxActive:0,roots:0,maxBranchDepth:0,maxBranchProduct:"1",calls:0,...(learning?{coreHits:0,binaryNodes:0}: {})};
 const pop=a=>{let k=0;for(;a;a&=a-1n){B.pay(n+1);k++}return k};
 function visit(mask,depth=0,product=1n){
  B.pay(n+1+product.toString(2).length);stats.calls++;
  stats.maxBranchDepth=Math.max(stats.maxBranchDepth,depth);
  if(product>BigInt(stats.maxBranchProduct))stats.maxBranchProduct=String(product);
  let k=String(mask);
  if(dead.has(k)){stats.cacheHits++;return {status:"EMPTY",id:dead.get(k)}}
  if(coreIndex){let i=coreIndex.find(mask);if(i!==null){stats.coreHits++;return {status:"EMPTY",id:i}}}
  else if(learning)for(let i=0;i<cores.length;i++){B.pay(n+1);if((cores[i]&mask)===cores[i]){stats.coreHits++;return {status:"EMPTY",id:i}}}
  if(stats.visited>=maxNodes)return {status:"UNKNOWN"};
  stats.visited++;stats.maxActive=Math.max(stats.maxActive,pop(mask));
  let y=x^mask,bad=-1,opts=null;
  if(indexed){for(let j of broken){B.pay();let a=alternatives[j];if(opts===null||a.length<opts.length||a.length===opts.length&&j<bad){bad=j;opts=a}}}
  else for(let j=0;j<H.length;j++){
   let c=H[j];B.pay(1+c.length*(n+1));if(valid([c],y))continue;
   let a=[...new Set(c.filter(l=>!valid([[l]],x)).map(l=>Math.abs(l)))];
   B.pay(1+c.length*c.length);
   ck(a.every(v=>!(mask&bit(v))),"broken demand alternatives");
   if(opts===null||a.length<opts.length){bad=j;opts=a}
   if(!a.length)break
  }
  if(bad<0){B.pay(1+n+Q.F.reduce((a,c)=>a+1+c.length*(n+1),0));ck(valid(Q.F,y),"original support reopen");return {status:"WITNESS",witness:String(y)}}
  ck(opts.every(v=>!(mask&bit(v))),"indexed broken demand");B.pay(1+opts.length*(n+1));
  if((learning==="binary"||coreIndex)&&opts.length>1){let z=supportBinaryCore(n,H,x,mask,B);if(z){let id=nodes.length;B.pay(n+1);nodes.push({mask:k,core:String(z.core),binary:{proof:z.proof,factored:z.factored}});publishCore(z.core);dead.set(k,id);stats.binaryNodes++;return {status:"EMPTY",id}}}
  if(opts.length===1)stats.forced++;if(opts.length>1)stats.branched++;
  let children=[];
  const nextDepth=depth+Number(opts.length>1),nextProduct=product*BigInt(Math.max(1,opts.length));
  B.pay(1+product.toString(2).length*Math.max(1,Math.ceil(Math.log2(opts.length+1))));
  for(let v of opts){B.pay(n+1);flip(v,1);let z=visit(mask|bit(v),nextDepth,nextProduct);flip(v,-1);if(z.status!=="EMPTY")return z;children.push({v,id:z.id})}
  const id=nodes.length;B.pay(1+children.length*(n+1));let node={mask:k,clause:bad,children};
  if(learning){let core=0n;for(let l of H[bad]){B.pay(n+1);if(valid([[l]],x))core|=bit(Math.abs(l))}for(let e of children){B.pay(n+1);core|=cores[e.id]&~bit(e.v)}ck((core&mask)===core,"derived core subset");node.core=String(core);publishCore(core)}
  nodes.push(node);dead.set(k,id);return {status:"EMPTY",id}
 }
 for(let l of Q.repair){
  B.pay(n+1);ck(!valid([[l]],x),"initial false repair seed");
  stats.roots++;let v=Math.abs(l);flip(v,1);let z=visit(bit(v));flip(v,-1);
  if(z.status!=="EMPTY")return {...z,stats:{...stats,...(coreIndex?coreIndex.stats:{})},...(learning&&z.status==="WITNESS"?{partial:{nodes,roots:[],learned:true}}:{})};
  roots.push({v,id:z.id})
 }
 return {status:"EMPTY",receipt:{nodes,roots,...(learning?{learned:true}:{})},stats:{...stats,...(coreIndex?coreIndex.stats:{})}}
}
function verifySupportDemand(n,Q,x,P,B,partial=false){
 if(!P||!Array.isArray(P.nodes)||!Array.isArray(P.roots)||(partial?P.learned!==true||P.roots.length!==0:P.roots.length!==Q.repair.length))return false;
 const H=Q.F.slice(0,-1),masks=[],cores=[],all=(1n<<BigInt(n))-1n,learned=P.learned===true;
 for(let i=0;i<P.nodes.length;i++){
  let z=P.nodes[i];B.pay(n+1);
  if(!z||typeof z.mask!=="string"||!/^\d+$/.test(z.mask)||z.mask.length>n+1)return false;
  let mask0=BigInt(z.mask);if(!mask0||(mask0&~all)!==0n)return false;
  if(learned&&(typeof z.core!=="string"||!/^\d+$/.test(z.core)||z.core.length>n+1))return false;
  if(learned&&z.binary){let p=z.binary.proof;if(!verifyBinaryConflict(n,H,p,B))return false;
   if(p.paths){const v=replayFactoredCompact(n,H,z.binary.factored,B);if(!v||key(v.view(-1))!==key(p.clause))return false}else if(z.binary.factored!==null)return false;
   let core=0n;for(let l of p.clause){B.pay(n+1);let b=bit(Math.abs(l));if(!(mask0&b)||valid([[l]],x^mask0))return false;core|=b}
   if(String(core)!==z.core)return false;cores.push(core);masks.push(mask0);continue
  }
  if(!Number.isSafeInteger(z.clause)||z.clause<0||z.clause>=H.length||!Array.isArray(z.children))return false;
  let mask=BigInt(z.mask),c=H[z.clause];B.pay(1+c.length*(n+1)+c.length*c.length);
  if(!mask||(mask&~all)!==0n||valid([c],x^mask)||!valid([c],x))return false;
  let opts=[...new Set(c.filter(l=>!valid([[l]],x)).map(l=>Math.abs(l)))];
  if(opts.length!==z.children.length)return false;
  for(let j=0;j<opts.length;j++){
   let v=opts[j],e=z.children[j];B.pay(n+1);
   if(mask&bit(v)||!e||e.v!==v||!Number.isSafeInteger(e.id)||e.id<0||e.id>=i||(learned?(cores[e.id]&(mask|bit(v)))!==cores[e.id]:masks[e.id]!== (mask|bit(v))))return false
  }
  if(learned){let core=0n;for(let l of c){B.pay(n+1);if(valid([[l]],x))core|=bit(Math.abs(l))}for(let e of z.children){B.pay(n+1);core|=cores[e.id]&~bit(e.v)}if((core&mask)!==core||String(core)!==z.core)return false;cores.push(core)}
  masks.push(mask)
 }
 if(partial)return true;
 for(let j=0;j<Q.repair.length;j++){
  let v=Math.abs(Q.repair[j]),e=P.roots[j];B.pay(n+1);
  if(valid([[Q.repair[j]]],x)||!e||e.v!==v||!Number.isSafeInteger(e.id)||e.id<0||e.id>=masks.length||(learned?(cores[e.id]&bit(v))!==cores[e.id]:masks[e.id]!==bit(v)))return false
 }
 return true
}
function supportDemandCampaign(){
 let seed=79531,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
 let cases=0,points=0,witnesses=0,empty=0,forced=0,branched=0,tamper=0,refusals=0,indexedWork=0,literalWork=0;
 for(let n=1;n<=7;n++)for(let t=0;t<80;t++){
  let B=new Work(100000000),F=source(n,seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B),x=BigInt(rnd(1<<n)),Q=productiveSource(n,F,x,B);
  if(!Q.defect)continue;
  let A=new Work(100000000),L=new Work(100000000),z=supportDemand(n,Q,x,A,4096),literal=supportDemand(n,Q,x,L,4096,false),exists=false;
  ck(JSON.stringify(z)===JSON.stringify(literal),"indexed versus literal exact demand replay");ck(BigInt(z.stats.calls)<=BigInt(z.stats.roots)*BigInt(n)*BigInt(z.stats.maxBranchProduct),"branch product call envelope");indexedWork+=A.cap-A.left;literalWork+=L.cap-L.left;
  for(let y=0n;y<1n<<BigInt(n);y++){points++;exists||=valid(Q.F,y)}
  ck(z.status===(exists?"WITNESS":"EMPTY"),"demand exact productive relation");
  if(exists){witnesses++;ck(valid(Q.F,BigInt(z.witness)))}else{
   empty++;ck(verifySupportDemand(n,Q,x,z.receipt,B),"independent negative replay");
   if(z.receipt.nodes.length){let P=JSON.parse(JSON.stringify(z.receipt));P.nodes[0].clause=-1;ck(!verifySupportDemand(n,Q,x,P,B),"tamper");tamper++}
  }
  forced+=z.stats.forced;branched+=z.stats.branched;cases++
 }
 // Two distinct feasible supports are kept; first alternative fails.
 const F=[[1],[-1,2,3],[-2]],B=new Work(1000000),Q=productiveSource(3,F,0n,B),z=supportDemand(3,Q,0n,B);
 ck(z.status==="WITNESS"&&z.witness==="5"&&z.stats.branched>0&&z.stats.maxBranchProduct==="2"&&z.stats.maxBranchDepth===1,"alternative support");
 ck(supportDemand(3,Q,0n,B,1).status==="UNKNOWN","node refusal");refusals++;
 // Genuine triple obstruction: all three activated, no replacement.
 const J=[[-1,-2,-3],[1],[-1,2],[-2,3]],K=productiveSource(3,J,0n,B),a=supportDemand(3,K,0n,B);
 ck(a.status==="EMPTY"&&verifySupportDemand(3,K,0n,a.receipt,B),"triple negative");
 let P=JSON.parse(JSON.stringify(a.receipt));let i=P.nodes.findIndex(r=>r.children.length);ck(i>=0);P.nodes[i].children=[];ck(!verifySupportDemand(3,K,0n,P,B),"missing alternative refusal");tamper++;
 let cohorts=[];
 for(let k of [4,16,64]){
  const n=4*k,F=[];
  for(let j=0;j<k;j++){let a=4*j+1;for(let i=a;i<a+3;i++)F.push([-i,i+1],[i,-i-1]);F.push([a,4*((j+1)%k)+1])}
  let z=exactProductiveAcquire(n,F,300000000,0n,"support");
  ck(z.status==="WITNESS"&&valid(F,BigInt(z.witness))&&z.stats.maxSupportActive===4&&z.stats.maxSupportBranchProduct==="1","demand activation cohort "+JSON.stringify(z));
  cohorts.push({k,n,work:z.work,stats:z.stats})
 }
 ck(exactProductiveAcquire(1,[[1]],0,0n,"support").status==="UNKNOWN","meter refusal");refusals++;
 return {cases,points,witnesses,empty,forced,branched,tamper,refusals,indexedWork,literalWork,alternative:z.stats,cohorts}
}

 function exactProductiveAcquire(n,input,cap,initial=0n,cube=false){
  let B=new Work(cap),stats={moves:0,queries:0,remaining:null,empty:false,...(cube?{cubes:0,axes:0,joins:0}:{}),...((cube==='component'||cube==='component-incremental')?{componentCalls:0,maxComponentWidth:0,maxPartitionWidth:0,componentEmpty:0}:{}),...(['support','support-learn','support-archive','support-archive-indexed'].includes(cube)?{supportNodes:0,supportForced:0,supportBranches:0,maxSupportActive:0,supportFallbacks:0,maxSupportBranchDepth:0,maxSupportBranchProduct:"1",supportCalls:0}:{})},x=initial;
  try{
   const F=source(n,input,B),V=1+n+F.reduce((a,c)=>a+1+c.length*(n+1),0);
   const componentIndex=cube==='component-incremental'?retainedSatisfiedComponentIndex(n,B):null;
   const guards=[],ledger=[],archive=cube==='support-archive'||cube==='support-archive-indexed';if(archive)stats.retainedGuards=0;
   for(;;){
    let Q=archive?supportArchiveQuery(n,F,x,guards,B):productiveSource(n,F,x,B);stats.remaining=Q.defect;
    if(!Q.defect){B.pay(V);ck(valid(input,x),'original exact productive witness');return {status:'WITNESS',witness:String(x),work:cap-B.left,stats,...(archive?{ledger}:{})}}
    stats.queries++;
    let z,rootedSupport=false;
    if(cube==='support-adaptive'||cube==='support-adaptive-projections'){
     z=adaptiveProductive(n,Q,x,B,cube==='support-adaptive-projections');stats.adaptiveAttempts=(stats.adaptiveAttempts??0)+z.attempts.length;stats.adaptiveWork=(stats.adaptiveWork??0)+z.work;stats.adaptiveArms=stats.adaptiveArms??{};if(z.arm)stats.adaptiveArms[z.arm]=(stats.adaptiveArms[z.arm]??0)+1;
     if(z.status==='NO_PRODUCTIVE'){stats.empty=true;return {status:'UNKNOWN',reason:'checked adaptive no productive extension',work:cap-B.left,stats}}
    }else if(cube==='support-projected'||cube==='support-projected-packed'||cube==='support-projected-sparse'||cube==='support-projected-restricted'||cube==='support-projected-restricted-reverse'||cube==='support-projected-bucketed'||cube==='support-projected-bucketed-sparse-reverse'){
     z=projectedProductive(n,Q,x,B,cube==='support-projected-bucketed-sparse-reverse'?'bucketed-sparse-reverse':cube==='support-projected-bucketed'?'bucketed':cube==='support-projected-restricted-reverse'?'restricted-reverse':cube==='support-projected-restricted'?'restricted':cube==='support-projected-sparse'?'sparse':cube==='support-projected-packed');stats.projectionSeeds=(stats.projectionSeeds??0)+z.seeds;stats.projectionPeak=Math.max(stats.projectionPeak??0,z.peak);
     if(z.status==='NO_PRODUCTIVE'){stats.empty=true;return {status:'UNKNOWN',reason:'checked projected no productive extension',work:cap-B.left,stats}}
    }else if(cube==='component'||cube==='component-incremental'){
     z=componentProductive(n,Q,x,B,componentIndex);if(componentIndex)Object.assign(stats,componentIndex.stats());stats.componentCalls+=z.calls;stats.maxComponentWidth=Math.max(stats.maxComponentWidth,z.maxWidth);stats.maxPartitionWidth=Math.max(stats.maxPartitionWidth,z.partitionWidth);stats.componentEmpty+=z.empties;
     if(z.status==='NO_PRODUCTIVE'){stats.empty=true;return {status:'UNKNOWN',reason:'checked no productive component',work:cap-B.left,stats}}
    }else if(cube==='support'||cube==='support-learn'||archive){
     z=supportDemand(n,Q,x,B,4096,true,cube==='support'?false:cube==='support-archive-indexed'?'indexed-core':'binary');if(cube!=='support'){stats.coreHits=(stats.coreHits??0)+z.stats.coreHits;stats.binaryNodes=(stats.binaryNodes??0)+z.stats.binaryNodes}rootedSupport=z.status==='WITNESS';stats.supportNodes+=z.stats.visited;stats.supportForced+=z.stats.forced;stats.supportBranches+=z.stats.branched;stats.maxSupportActive=Math.max(stats.maxSupportActive,z.stats.maxActive);stats.maxSupportBranchDepth=Math.max(stats.maxSupportBranchDepth,z.stats.maxBranchDepth);if(BigInt(z.stats.maxBranchProduct)>BigInt(stats.maxSupportBranchProduct))stats.maxSupportBranchProduct=z.stats.maxBranchProduct;stats.supportCalls+=z.stats.calls;
     if(z.status==='EMPTY'){ck(verifySupportDemand(n,Q,x,z.receipt,B),'support negative replay');stats.empty=true;return {status:'UNKNOWN',reason:'checked no productive support',work:cap-B.left,stats}}
     if(z.status==='UNKNOWN'){stats.supportFallbacks++;z=unitGeometrySolve(n,Q.F,Math.floor(B.left/2),'watched');B.pay(z.work)}
    }else{z=unitGeometrySolve(n,Q.F,Math.floor(B.left/2),'watched');B.pay(z.work)}
    if(z.status==='EMPTY'){
     ck(verifyUnit(n,Q.F,z.receipt,B),'exact corridor empty replay');
     // A satisfying original source would be a productive continuation.
     stats.empty=true;return {status:'UNKNOWN',reason:'checked no productive continuation',work:cap-B.left,stats}
    }
    if(z.status!=='WITNESS')return {status:'UNKNOWN',work:cap-B.left,stats};
    let y=BigInt(z.witness);B.pay(2*V);ck(valid(Q.F,y),'productive source witness');
    let made=0,broken=0;
    for(let c of F){let a=valid([c],x),b=valid([c],y);made+=Number(!a&&b);broken+=Number(a&&!b)}
    ck(!broken&&made>0,'original strict productive step');
    if(cube){
     // A demand-rooted repair is already one atomic causal block.
     // Check every original occurrence, but do not repartition it.
     let C=rootedSupport?{...repairCubeLedger(n,input,x,y,[x^y],B),masks:[x^y],joins:0}:coarsenRepairCube(n,input,x,y,B);
     ck(C&&C.obstruction===null&&C.repair.length===made,'original occurrence cube');stats.cubes++;stats.axes+=C.masks.length;stats.joins+=C.joins
    }
    if(archive){let proof=z.partial??null,next=supportArchiveAppend(n,Q,x,proof,guards,B);ck(valid(next,y),'published guard at successor');ledger.push({x:String(x),y:String(y),proof,guards:next});guards.push(...next);stats.retainedGuards=guards.length}
    x=y;stats.moves++;
   }
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function exactProductiveCampaign(){
  let seed=59369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,inhabited=0,witnesses=0,comparisons=0,moves=0,empties=0,oldMisses=0,lifted=0;
  for(let n=1;n<=7;n++)for(let t=0;t<64;t++){
   let B=new Work(100000000),F=source(n,seq(rnd(5*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B).filter(c=>!c.some(l=>c.includes(-l)));
   let x=BigInt(rnd(1<<n)),Q=productiveSource(n,F,x,B),has=false;
   for(let y=0n;y<1n<<BigInt(n);y++){
    let made=0,broken=0;for(let c of F){let a=valid([c],x),b=valid([c],y);made+=Number(!a&&b);broken+=Number(a&&!b)}
    ck(valid(Q.F,y)===(!broken&&(!Q.defect||made>0)),'whole productive relation');comparisons++;
    has||=valid(F,y)
   }
   let old=corridorAcquire(n,F,100000000,x),z=exactProductiveAcquire(n,F,100000000,x);
   if(has){ck(z.status==='WITNESS'&&valid(F,BigInt(z.witness)),'inhabited exact corridor');inhabited++;oldMisses+=Number(old.status!=='WITNESS')}
   if(z.status==='WITNESS'){ck(has);witnesses++}else if(z.stats.empty)empties++;
   moves+=z.stats.moves;cases++;
   if(n<=5&&F.every(c=>c.length<=3)){
    let G=oneDefectLift(n,F,B),p=exactProductiveAcquire(G.N,G.G,100000000);
    if(has){ck(p.status==='WITNESS'&&p.stats.moves===1);ck(valid(F,BigInt(p.witness)&((1n<<BigInt(n))-1n)))}
    else ck(p.status!=='WITNESS'&&p.stats.empty);
    lifted++
   }
  }
  return {cases,inhabited,witnesses,comparisons,moves,empties,oldMisses,lifted}
 }

 function oneDefectLift(n,F,B){
  let N=n+1,guard=N,G=[[guard]];
  for(let c of F){B.pay(2+c.length);ck(c.length<=3);
   if(c.length<=2)G.push([-guard,...c]);
   else {let t=++N;G.push([-guard,c[0],t],[-t,c[1],c[2]])}
  }
  return {N,guard,G,initial:0n}
 }

 // §90: source-owned one-defect projection, using the original width-three
 // lift, no existential auxiliary enumeration. Keep original solver and
 // charge original verification and reconstructed productive witness.

 // §91: fixed source-owned strong binary backdoor, not incumbent-
 // dependent pin selection. Every branch has an exact SCC receiver.
 // Classical strong backdoor to 2-SAT (Williams, Gomes, Selman).
 // Johl Brown / DASHI agent-assisted; original SCC and lift reused.
 function strongBinaryPorts(F,B,stats){
   let H=F.map(c=>c.slice()),ports=[],mask=0n;
   for(;;){
    let counts=new Map();
    for(const c of H){B.pay(1+c.length);if(c.length<=2)continue;for(const v of new Set(c.map(Math.abs))){B.pay();counts.set(v,(counts.get(v)||0)+1)}}
    if(!counts.size)break;
    let v=null,best=-1;for(const [p,w] of counts){B.pay();if(w>best||w===best&&p<v){v=p;best=w}}
    ck(v!==null&&(mask&bit(v))===0n,"strong backdoor progress");ports.push(v);mask|=bit(v);stats.width=ports.length;
    H=H.map(c=>{B.pay(1+c.length);return c.filter(l=>Math.abs(l)!==v)})
   }
   return {ports,mask}
 }
 function strongBinaryAcquire(n,input,cap){
  let B=new Work(cap),stats={width:0,candidates:0,exhausted:false};
  try{
   const F=source(n,input,B).filter(c=>{B.pay(1+c.length*c.length);return !c.some(l=>c.includes(-l))});
   const {ports,mask}=strongBinaryPorts(F,B,stats);
   const limit=1n<<BigInt(ports.length);
   for(let key=0n;key<limit;key++){
    B.pay(1+n+ports.length*(n+1));let pins=0n;
    for(let j=0;j<ports.length;j++)if(key&(1n<<BigInt(j)))pins|=bit(ports[j]);
    const R=[];
    for(const c of F){B.pay(1+c.length*(n+1));if(c.some(l=>(mask&bit(Math.abs(l)))!==0n&&Boolean(pins&bit(Math.abs(l)))===(l>0)))continue;
     const d=c.filter(l=>(mask&bit(Math.abs(l)))===0n);ck(d.length<=2,"every fixed branch binary");R.push(d)
    }
    let I=implicationChart(n,R,B);stats.candidates++;
    if(I.bad)continue;
    ck(I.binary,"strong binary receiver");let y=(I.x&~mask)|pins;
    B.pay(1+n+input.reduce((z,c)=>z+1+c.length*(n+1),0));ck(valid(input,y),"strong backdoor original witness");
    return {status:"WITNESS",witness:String(y),work:cap-B.left,stats}
   }
   stats.exhausted=true;return {status:"UNKNOWN",work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",work:cap-B.left,stats};throw e}
 }
 function strongBinaryCampaign(){
  let seed=73911,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},cases=0,positive=0,negative=0,points=0,maxWidth=0,maxCandidates=0,refusals=0,rows=[];
  for(let n=1;n<=7;n++)for(let j=0;j<32;j++){
   let F=seq(rnd(5*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let truth=false;for(let y=0n;y<1n<<BigInt(n);y++){truth||=valid(F,y);points++}
   let z=strongBinaryAcquire(n,F,10000000),p=oneDefectProjected(n,F,10000000,"strong-binary-backdoor");
   ck((z.status==="WITNESS")===truth&&(p.status==="WITNESS")===truth,"backdoor complete bounded fixtures");
   if(truth){positive++;ck(valid(F,BigInt(z.witness))&&valid(F,BigInt(p.originalWitness)))}else{negative++;ck(z.stats.exhausted,"complete finite negative candidate inventory")}
   maxWidth=Math.max(maxWidth,z.stats.width);maxCandidates=Math.max(maxCandidates,z.stats.candidates);cases++;
   ck(strongBinaryAcquire(n,F,1).status==="UNKNOWN","budget refusal");refusals++
  }
  for(const n of [8,16,32,64,128]){
   const F=[[1],[2]];for(let i=2;i<n;i++)F.push([-1,-i,i+1],[-1,i,-(i+1)]);
   let z=strongBinaryAcquire(n,F,10000000),p=oneDefectProjected(n,F,10000000,"strong-binary-backdoor");
   ck(z.status==="WITNESS"&&z.stats.width===1&&z.stats.candidates<=2&&p.status==="WITNESS","hub backdoor interacting core");
   rows.push({n,width:z.stats.width,candidates:z.stats.candidates,work:z.work,liftedWork:p.work})
  }
  return {cases,positive,negative,points,maxWidth,maxCandidates,refusals,rows}
 }


 // §92: exact local existential projection onto a cyclic port graph.
 // Classical cutset conditioning, bucket elimination and 2-SAT.
 // Original SCC/one-defect reopening owners reused. Johl Brown / DASHI.
 // Exact binary closure of the admitted local port truth relation.
 function portBinaryClosure(width,keys,B){
  ck(Number.isSafeInteger(width)&&width>=0&&width<=6,"local closure width");
  const limit=1<<width,allowed=new Set(keys),P=[];
  B.pay(1+keys.length);for(const k of allowed)ck(Number.isSafeInteger(k)&&k>=0&&k<limit);
  if(!allowed.size)return [[]];
  // Every rejected unary or pair assignment is an implicate of the relation.
  for(let i=0;i<width;i++){
   let seen=0;for(const k of allowed){B.pay();seen|=1<<((k>>i)&1)}
   for(let a=0;a<2;a++){B.pay();if(!(seen&(1<<a)))P.push([a?-(i+1):i+1])}
   for(let j=i+1;j<width;j++){
    let pairs=0;for(const k of allowed){B.pay();pairs|=1<<(((k>>i)&1)+2*((k>>j)&1))}
    for(let a=0;a<4;a++){B.pay();if(!(pairs&(1<<a)))P.push([a&1?-(i+1):i+1,a&2?-(j+1):j+1])}
   }
  }
  // Verify the reverse implication on the ENTIRE bounded local table.
  for(let k=0;k<limit;k++){B.pay(1+width+P.reduce((a,c)=>a+1+c.length,0));if(valid(P,BigInt(k))!==allowed.has(k))return null}
  return P
 }
 // Actual projected port formula: replay unit ingress, partition the
 // remaining clause incidence, and use the original bounded frontier.
 // Independent component witnesses share no coordinates. No residual fallback.
 function portFactoredFrontier(n,P,B,stats){
  const ingress=unitIngress(n,P,B),r=replayIngress(n,P,ingress,B);
  ck(r!==null,"port ingress replay");
  stats.portUnits=ingress.trace.length;
  if(r.empty)return {empty:true};
  const F=ingress.F,N=ingress.n;
  // The existing incidence index is used once on the normalized nonempty
  // clause inventory. Its partition depends only on literal incidence,
  // not on whether the clauses are satisfied by any incumbent.
  const index=retainedSatisfiedComponentIndex(N,B),{root,H}=index.observe(F);
  let blocks=new Map();
  for(let i=1;i<=N;i++){B.pay();let k=root(i);if(!blocks.has(k))blocks.set(k,{vars:[],clauses:[]});blocks.get(k).vars.push(i)}
  for(const c of H){B.pay();blocks.get(root(Math.abs(c[0]))).clauses.push(c)}
  stats.portComponents=blocks.size;stats.portMaxComponent=0;stats.frontierPivots=0;stats.frontierMaxScope=0;stats.reverseFrontierPivots=0;
  let seed=0n;
  for(const C of blocks.values()){
   B.pay(1+C.vars.length);if(!C.clauses.length)continue;
   stats.portMaxComponent=Math.max(stats.portMaxComponent,C.vars.length);
   const ids=new Map(C.vars.map((v,i)=>[v,i+1])),G=C.clauses.map(c=>c.map(l=>Math.sign(l)*ids.get(Math.abs(l)))),k=C.vars.length;
   B.pay(1+k+G.reduce((a,c)=>a+1+c.length,0));
   const I=implicationChart(k,G,B);let x;
   if(I.bad)return {empty:true};
   if(I.binary)x=I.x;
   else{
    const z=noGrowthProject(k,G,B,true);
    stats.frontierPivots+=z.trace.length;for(const t of z.stages)stats.frontierMaxScope=Math.max(stats.frontierMaxScope,t.width??0);
    if(z.F.length===1&&!z.F[0].length){
     const R=G.map(c=>c.map(l=>Math.sign(l)*(k+1-Math.abs(l))));B.pay(1+k+G.reduce((a,c)=>a+1+c.length,0));
     const q=noGrowthProject(k,R,B,true);stats.reverseFrontierPivots+=q.trace.length;
     if(!(q.F.length===1&&!q.F[0].length))return {reason:"reverse-frontier-refusal"};
     return {empty:true}
    }
    if(z.F.length)return {reason:"frontier-residual"};
    x=reopenProjection(k,G,z,0n,B);
   }
   for(let j=0;j<k;j++){B.pay(1+N);if(x&bit(j+1))seed|=bit(C.vars[j])}
  }
  let px=0n;for(const [v,b] of r.v){B.pay(1+n);if(b)px|=bit(v)}
  for(let j=0;j<r.old.length;j++){B.pay(1+n);if(seed&bit(j+1))px|=bit(r.old[j])}
  B.pay(1+n+P.reduce((a,c)=>a+1+c.length*(n+1),0));ck(valid(P,px),"factored original port replay");
  return {px}
 }
 function componentPortBinaryAcquire(n,input,cap,closure=false){
  let B=new Work(cap),stats={width:0,components:0,maxScope:0,localCases:0,globalClauses:0,exhausted:false,reason:null};
  const unknown=reason=>{stats.reason=reason;return {status:"UNKNOWN",work:cap-B.left,stats}};
  try{
   const factored=closure==="factored-frontier",frontier=closure==="frontier"||factored;
   const F=source(n,input,B).filter(c=>{B.pay(1+c.length*c.length);return !c.some(l=>c.includes(-l))});
   const {ports,mask}=strongBinaryPorts(F,B,stats);
   const isPort=v=>Boolean(mask&bit(v)),pi=new Map(ports.map((v,i)=>[v,i+1]));
   B.pay(1+3*n+ports.length*(n+1));
   const parent=seq(n+1),sizes=parent.map(()=>1);
   const root=v=>{while(parent[v]!==v){B.pay();v=parent[v]}B.pay();return v};
   const join=(u,v)=>{u=root(u);v=root(v);if(u===v)return;if(sizes[u]<sizes[v])[u,v]=[v,u];parent[v]=u;sizes[u]+=sizes[v];B.pay(2)};
   for(const c of F){B.pay(1+c.length*(n+1));let L=c.map(Math.abs).filter(v=>!isPort(v));ck(L.length<=2);if(L.length===2)join(...L)}
   let blocks=new Map(),P=[];
   for(const c of F){
    B.pay(1+c.length*(n+1));let l=c.find(l=>!isPort(Math.abs(l)));
    if(l===undefined){if(c.length>(frontier?6:2))return unknown("pure-port-width");P.push(c.map(l=>Math.sign(l)*pi.get(Math.abs(l))));continue}
    let r=root(Math.abs(l));if(!blocks.has(r))blocks.set(r,{F:[],vars:new Set(),ports:new Set(),table:new Map()});
    let G=blocks.get(r);G.F.push(c);for(const l of c)(isPort(Math.abs(l))?G.ports:G.vars).add(Math.abs(l))
   }
   stats.components=blocks.size;
   for(const G of blocks.values()){
    G.V=[...G.vars].sort((a,b)=>a-b);G.S=[...G.ports].sort((a,b)=>a-b);
    stats.maxScope=Math.max(stats.maxScope,G.S.length);if(G.S.length>(closure?6:2))return unknown("local-port-width");
    const ids=new Map(G.V.map((v,i)=>[v,i+1]));B.pay(1+G.V.length*G.V.length+G.S.length);
    for(let key=0;key<1<<G.S.length;key++){
     let pins=new Map(G.S.map((v,i)=>[v,Boolean(key>>i&1)])),R=[];
     for(const c of G.F){B.pay(1+c.length*(n+1));if(c.some(l=>pins.has(Math.abs(l))&&pins.get(Math.abs(l))===(l>0)))continue;
      let d=c.filter(l=>!pins.has(Math.abs(l))).map(l=>Math.sign(l)*ids.get(Math.abs(l)));ck(d.length<=2&&d.every(Number.isSafeInteger));R.push(d)}
     let I=implicationChart(G.V.length,R,B);stats.localCases++;
     if(I.bad){if(!closure||G.S.length<=2)P.push(G.S.map((v,i)=>(key>>i&1?-1:1)*pi.get(v)));}
     else{ck(I.binary);B.pay(1+G.V.length+R.reduce((a,c)=>a+1+c.length,0));ck(valid(R,I.x));G.table.set(key,I.x)}
    }
    if(closure&&G.S.length>2){
     const Q=portBinaryClosure(G.S.length,[...G.table.keys()],B);
     if(Q===null&&!frontier)return unknown("non-binary-port-relation");
     if(Q===null){
      stats.nonbinaryScopes=(stats.nonbinaryScopes??0)+1;
      for(let k=0;k<1<<G.S.length;k++){B.pay(1+G.S.length);if(!G.table.has(k))P.push(G.S.map((v,i)=>(k>>i&1?-1:1)*pi.get(v)))}
     }else{
      stats.closedScopes=(stats.closedScopes??0)+1;
      for(const c of Q){B.pay(1+c.length*(n+1));P.push(c.map(l=>Math.sign(l)*pi.get(G.S[Math.abs(l)-1])))}
     }
    }
   }
   stats.globalClauses=P.length;
   let px;
   if(factored){
    const q=portFactoredFrontier(ports.length,P,B,stats);
    if(q.empty){stats.exhausted=true;return unknown("projected-empty")}
    if(q.reason)return unknown(q.reason);
    px=q.px;
   }else{
   const I=implicationChart(ports.length,P,B);
   if(I.bad){stats.exhausted=true;return unknown("projected-empty")}
   if(I.binary)px=I.x;
   else{
    ck(frontier,"mixed port chart admission");
    const z=noGrowthProject(ports.length,P,B,true);
    stats.frontierPivots=z.trace.length;stats.frontierWidth=z.width;
    stats.frontierMaxScope=Math.max(0,...z.stages.map(t=>t.width??0));
    stats.frontierRemaining=z.remaining;
    if(z.F.length===1&&!z.F[0].length){
     // Reverse the coordinate labels and rebuild the exact bounded
     // projected port proof, not a producer-provided empty flag.
     const R=P.map(c=>c.map(l=>Math.sign(l)*(ports.length+1-Math.abs(l))));
     B.pay(1+ports.length+P.reduce((a,c)=>a+1+c.length,0));
     const q=noGrowthProject(ports.length,R,B,true);
     if(!(q.F.length===1&&!q.F[0].length))return unknown("reverse-frontier-refusal");
     stats.exhausted=true;stats.reverseFrontierPivots=q.trace.length;return unknown("projected-empty");
    }
    if(z.F.length)return unknown("frontier-residual");
    px=reopenProjection(ports.length,P,z,0n,B);
   }
   }
   B.pay(1+ports.length+P.reduce((a,c)=>a+1+c.length*(ports.length+1),0));ck(valid(P,px));
   let y=0n;for(let j=0;j<ports.length;j++){B.pay(n+1);if(px&bit(j+1))y|=bit(ports[j])}
   for(const G of blocks.values()){
    let key=0;for(let j=0;j<G.S.length;j++){B.pay(n+1);if(y&bit(G.S[j]))key|=1<<j}
    ck(G.table.has(key));const x=G.table.get(key);
    for(let j=0;j<G.V.length;j++){B.pay(n+1);if(x&bit(j+1))y|=bit(G.V[j])}
   }
   B.pay(1+n+input.reduce((v,c)=>v+1+c.length*(n+1),0));ck(valid(input,y),"original component-port witness");
   return {status:"WITNESS",witness:String(y),work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return unknown("cap");throw e}
 }
 function componentPortFactoredCampaign(){
  let seed=129369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,cases=0,points=0,positive=0,negative=0,refusals=0,work=[0,0];
  for(let n=1;n<=8;n++)for(let t=0;t<40;t++){
   let F=seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=>(rnd(2)?1:-1)*(1+rnd(n)))),a=componentPortBinaryAcquire(n,F,10000000,"frontier"),b=componentPortBinaryAcquire(n,F,10000000,"factored-frontier"),truth=false;
   for(let y=0n;y<1n<<BigInt(n);y++){truth||=valid(F,y);points++}
   for(let z of [a,b]){if(z.status==="WITNESS")ck(truth&&valid(F,BigInt(z.witness)));else if(z.stats.exhausted)ck(!truth)}
   if(b.status==="WITNESS")positive++;else if(b.stats.exhausted)negative++;else refusals++;
   ck(componentPortBinaryAcquire(n,F,1,"factored-frontier").status==="UNKNOWN");work[0]+=a.work;work[1]+=b.work;cases++;
  }
  function encode(n,F){let N=n,G=[];for(let p=1;p<=n;p++){let r=++N,s=++N;G.push([p,r,s],[r],[-s])}for(let [a,b,c] of F){let u=++N;G.push([a,u],[-a,-u],[b,c,-u])}return {N,G}}
  let all=0;
  const C=seq(8).map(i=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),E=encode(3,F),z=componentPortBinaryAcquire(E.N,E.G,10000000,"factored-frontier");
   ck(mask===255?z.status==="UNKNOWN"&&z.stats.exhausted:z.status==="WITNESS"&&valid(E.G,BigInt(z.witness))&&valid(F,BigInt(z.witness)&7n));all++;
  }
  let rows=[];
  for(let n of [3,6,12,24,48]){
   let F=[];for(let p=1;p<=n;p+=3)for(let k=0;k<7;k++)F.push([p,p+1,p+2].map((v,i)=>(k>>i&1)?-v:v));
   let E=encode(n,F),a=componentPortBinaryAcquire(E.N,E.G,100000000,"frontier"),b=componentPortBinaryAcquire(E.N,E.G,100000000,"factored-frontier");
   for(let z of [a,b])ck(z.status==="WITNESS"&&valid(E.G,BigInt(z.witness))&&(BigInt(z.witness)&((1n<<BigInt(n))-1n))===(1n<<BigInt(n))-1n,"functional final key");
   const D=encode(n,F.concat([[-1,-2,-3]])),bad=componentPortBinaryAcquire(D.N,D.G,100000000,"factored-frontier");ck(bad.status==="UNKNOWN"&&bad.stats.exhausted,"functional negative");
   rows.push({n,lifted:E.N,baseline:a.work,factored:b.work,components:b.stats.portComponents,maxComponent:b.stats.portMaxComponent,negativeWork:bad.work});
  }
  return {cases,points,positive,negative,refusals,work,allFunctional:all,rows}
 }
 function componentPortFrontierCampaign(){
  let seed=31369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  let cases=0,points=0,positive=0,negative=0,refusals=0,capRefusals=0,rows=[];
  for(let n=1;n<=8;n++)for(let t=0;t<40;t++){
   let F=seq(rnd(5*n+1)).map(()=>seq(rnd(5)).map(()=>(rnd(2)?1:-1)*(1+rnd(n)))),z=componentPortBinaryAcquire(n,F,10000000,"frontier"),truth=false;
   for(let y=0n;y<1n<<BigInt(n);y++){truth||=valid(F,y);points++}
   if(z.status==="WITNESS"){ck(truth&&valid(F,BigInt(z.witness)));positive++}
   else if(z.stats.exhausted){ck(!truth);negative++}else refusals++;
   ck(componentPortBinaryAcquire(n,F,1,"frontier").status==="UNKNOWN");capRefusals++;cases++;
  }
  for(let k of [4,8,16,32,64]){
   let n=6*k,F=[];
   // Each private a projects (p or q or a) and (-a or r)
   // to one genuine non-bijunctive ternary cyclic relation.
   // Independent free pair gadgets make the original port selection
   // choose each p, not its private variables.
   for(let i=1;i<=k;i++){
    let q=i%k+1,r=(i+1)%k+1,a=k+i;
    F.push([i,q,a],[-a,r]);
    for(let j=0;j<2;j++){let u=2*k+4*(i-1)+2*j+1,v=u+1;F.push([i,u,v],[-i,u,v])}
   }
   let old=componentPortBinaryAcquire(n,F,100000000,true),z=componentPortBinaryAcquire(n,F,100000000,"frontier");
   ck(old.status==="UNKNOWN"&&old.stats.reason==="non-binary-port-relation","old nonbinary refusal");
   ck(z.status==="WITNESS"&&valid(F,BigInt(z.witness))&&z.stats.nonbinaryScopes===k,"nonbinary cyclic source");
   let bad=componentPortBinaryAcquire(n,F.concat([[-1],[-2],[-3]]),100000000,"frontier");
   ck(bad.status==="UNKNOWN"&&bad.stats.exhausted,"nonbinary cyclic contradiction");
   let l=oneDefectProjected(n,F,100000000,"component-port-frontier");
   ck(l.status==="WITNESS"&&valid(F,BigInt(l.originalWitness)),"one-defect nonbinary reopening");
   rows.push({k,n,work:z.work,oldWork:old.work,lifted:l.work,localCases:z.stats.localCases,nonbinary:z.stats.nonbinaryScopes,pivots:z.stats.frontierPivots,maxScope:z.stats.frontierMaxScope,negativeWork:bad.work,reversePivots:bad.stats.reverseFrontierPivots??0})
  }
  return {cases,points,positive,negative,refusals,capRefusals,rows}
 }
 function componentPortClosureCampaign(){
  let relations=0,bijunctive=0,nonbinary=0,points=0;
  for(let w=0;w<=3;w++)for(let mask=0;mask<1<<(1<<w);mask++){
   let K=seq(1<<w).filter(k=>mask>>k&1),B=new Work(1000000),P=portBinaryClosure(w,K,B),S=new Set(K);
   let majorityClosed=K.every(a=>K.every(b=>K.every(c=>S.has((a&b)|(a&c)|(b&c)))));
   ck((P!==null)===majorityClosed,"exact binary relation characterization");
   if(P!==null){bijunctive++;for(let k=0;k<1<<w;k++){ck(valid(P,BigInt(k))===S.has(k));points++}}else nonbinary++;
   relations++;
  }
  let rows=[];
  for(let k of [4,8,16,32,64]){
   let n=3*k,F=[[1]];
   for(let i=1;i<=k;i++){let a=k+2*i-1,b=a+1;for(let p of [i,i%k+1,(i+1)%k+1])F.push([-p,a,b],[-p,a,-b],[p,-a,b],[p,-a,-b])}
   let old=componentPortBinaryAcquire(n,F,10000000),z=componentPortBinaryAcquire(n,F,10000000,true),bad=componentPortBinaryAcquire(n,F.concat([[-2]]),10000000,true);
   ck(old.status==="UNKNOWN"&&old.stats.reason==="local-port-width","old scope refusal");
   ck(z.status==="WITNESS"&&valid(F,BigInt(z.witness))&&z.stats.closedScopes===k,"triple port cycle");
   ck(bad.status==="UNKNOWN"&&bad.stats.exhausted,"triple port conflict");
   let l=oneDefectProjected(n,F,100000000,"component-port-closure");
   ck(l.status==="WITNESS"&&valid(F,BigInt(l.originalWitness)),"original lifted triple port");
   rows.push({k,n,old:old.work,work:z.work,lifted:l.work,localCases:z.stats.localCases,globalClauses:z.stats.globalClauses,closed:z.stats.closedScopes});
  }
  let seed=127369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
  let random=0,admitted=0,refused=0,positive=0,negative=0;
  for(let n=1;n<=7;n++)for(let t=0;t<36;t++){
   let F=seq(rnd(5*n+1)).map(()=>seq(rnd(4)).map(()=>(rnd(2)?1:-1)*(1+rnd(n)))),z=componentPortBinaryAcquire(n,F,10000000,true),exists=false;
   for(let y=0n;y<1n<<BigInt(n);y++)exists||=valid(F,y);
   if(z.status==="WITNESS"){ck(exists&&valid(F,BigInt(z.witness)));positive++;admitted++}
   else if(z.stats.exhausted){ck(!exists);negative++;admitted++}else refused++;
   ck(componentPortBinaryAcquire(n,F,1,true).status==="UNKNOWN");random++;
  }
  return {relations,bijunctive,nonbinary,points,random,admitted,refused,positive,negative,rows}
 }
 function componentPortBinaryCampaign(){
  let seed=92369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},cases=0,admitted=0,positive=0,negative=0,wide=0,points=0,refusals=0,rows=[];
  for(let n=1;n<=7;n++)for(let j=0;j<36;j++){
   let F=seq(rnd(5*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let truth=false;for(let y=0n;y<1n<<BigInt(n);y++){truth||=valid(F,y);points++}
   const z=componentPortBinaryAcquire(n,F,10000000);cases++;
   if(["local-port-width","pure-port-width"].includes(z.stats.reason))wide++;
   else{admitted++;ck((z.status==="WITNESS")===truth,"admitted exact projection");if(truth){positive++;ck(valid(F,BigInt(z.witness)))}else{negative++;ck(z.stats.exhausted,"projected empty")}}
   ck(componentPortBinaryAcquire(n,F,1).status==="UNKNOWN");refusals++
  }
  for(const k of [4,8,16,32,64]){
   const n=3*k,F=[[1]];
   for(let i=1;i<=k;i++){const q=i%k+1,a=k+2*i-1,b=a+1;for(let p of [i,q])F.push([-p,a,b],[-p,a,-b],[p,-a,b],[p,-a,-b])}
   const z=componentPortBinaryAcquire(n,F,10000000);
   ck(z.status==="WITNESS"&&z.stats.width===k&&z.stats.maxScope===2&&z.stats.components===k,"cyclic global ports");
   const p=oneDefectProjected(n,F,100000000,"component-port-binary");
   ck(p.status==="WITNESS","original lifted cyclic port core "+JSON.stringify({k,p}));
   const bad=componentPortBinaryAcquire(n,F.concat([[-2]]),10000000);
   ck(bad.status==="UNKNOWN"&&bad.stats.exhausted,"cyclic conflicting ports");
   let old=strongBinaryAcquire(n,F,1000000);
   rows.push({k,n,localCases:z.stats.localCases,globalClauses:z.stats.globalClauses,work:z.work,liftedWork:p.work,oldStatus:old.status,oldCandidates:old.stats.candidates,oldWork:old.work});
  }
  // Force three source-owned ports before examining scope guards.
  // Every port has 12 private ternary leaves, plus a common component.
  // Both fixtures are inhabited (all true); refusal must not become EMPTY.
  const base=[];let n=5;
  for(let p=1;p<=3;p++)for(let j=0;j<12;j++){base.push([p,++n,++n])}
  const local=base.concat([[1,4,5],[2,4,5],[3,4,5]]);
  const pure=base.concat([[1,2,3]]);
  let guards=[];
  for(let [F,reason] of [[local,"local-port-width"],[pure,"pure-port-width"]]){
   ck(valid(F,(1n<<BigInt(n))-1n),"inhabited refusal control");
   const z=componentPortBinaryAcquire(n,F,10000000);
   ck(z.status==="UNKNOWN"&&z.stats.reason===reason,"explicit width guard "+JSON.stringify(z));
   guards.push({reason,width:z.stats.width,work:z.work});
  }
  return {cases,admitted,positive,negative,wide,points,refusals,rows,guards}
 }

 function oneDefectProjected(n,input,cap,mode="implication-factor"){
  let B=new Work(cap),stats={};
  try{
   // Preserve literal occurrences in the lift; source() validates domain.
   source(n,input,B);const L=oneDefectLift(n,input,B);
   const Q=productiveSource(L.N,L.G,L.initial,B);
   ck(Q.defect===1&&Q.repair.length===1&&Q.repair[0]===L.guard,"one-defect source");
   // Reserve for the exact reverse lift/publication and verification.
   const reserve=10*(1+L.N+L.G.reduce((v,c)=>v+1+c.length*(L.N+1),0)+input.reduce((v,c)=>v+1+c.length*(n+1),0));
   if(B.left<reserve)return {status:"UNKNOWN",work:cap-B.left,stats};
   const z=unitGeometrySolve(n,input,B.left-reserve,mode);B.pay(z.work);stats={originalWork:z.work,originalVariables:n,liftedVariables:L.N};
   if(z.status!=="WITNESS")return {status:"UNKNOWN",work:cap-B.left,stats};
   const x=BigInt(z.witness);B.pay(1+n+input.reduce((v,c)=>v+1+c.length*(n+1),0));
   ck(x>=0n&&x<(1n<<BigInt(n))&&valid(input,x),"original projected witness");
   let y=x|bit(L.guard),aux=L.guard;
   for(const c of input){B.pay(1+L.N+c.length*(n+1));if(c.length===3){aux++;if(!valid([[c[0]]],x))y|=bit(aux)}}
   B.pay(1+L.N+L.G.reduce((v,c)=>v+1+c.length*(L.N+1),0));
   ck(aux===L.N&&valid(L.G,y)&&valid(Q.F,y),"literal reconstructed one-defect witness");
   return {status:"WITNESS",witness:String(y),originalWitness:String(x),work:cap-B.left,stats};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",work:cap-B.left,stats};throw e}
 }
 function oneDefectProjectedCampaign(){
  let seed=90369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  let cases=0,positive=0,negative=0,points=0,work=0,baseline=0,refusals=0,rows=[];
  for(let n=1;n<=6;n++)for(let j=0;j<30;j++){
   let F=seq(rnd(4*n+1)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let found=false;for(let x=0n;x<1n<<BigInt(n);x++){found||=valid(F,x);points++}
   let B=new Work(10000000),L=oneDefectLift(n,F,B),Q=productiveSource(L.N,L.G,0n,B);
   let z=oneDefectProjected(n,F,10000000),old=unitGeometrySolve(L.N,Q.F,10000000,"implication-factor");
   ck((z.status==="WITNESS")===found,"projected original exhaustive");
   ck((old.status==="WITNESS")===found,"lifted comparator exhaustive");
   if(found){positive++;ck(valid(F,BigInt(z.originalWitness))&&valid(Q.F,BigInt(z.witness)))}else negative++;
   cases++;work+=z.work;baseline+=old.work;
   let low=oneDefectProjected(n,F,1);ck(low.status==="UNKNOWN","bounded refusal");refusals++;
  }
  for(const n of [8,16,32,64]){
   const F=[[1]];for(let i=1;i<n;i++)F.push([-i,i+1],[i,-(i+1)]);
   const z=oneDefectProjected(n,F,10000000),B=new Work(10000000),L=oneDefectLift(n,F,B),Q=productiveSource(L.N,L.G,0n,B);
   const old=unitGeometrySolve(L.N,Q.F,10000000,"implication-factor");
   ck(z.status==="WITNESS"&&old.status==="WITNESS","long interacting chain");
   rows.push({n,work:z.work,liftedWork:old.work,originalWork:z.stats.originalWork});
  }
  return {cases,positive,negative,points,work,baseline,refusals,rows}
 }

 function oneDefectCampaign(){
  let seed=59391,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,points=0,models=0,lifts=0;
  for(let n=1;n<=5;n++)for(let j=0;j<40;j++){
   let F=seq(rnd(5)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(1000000),Q=oneDefectLift(n,F,B);
   ck(Q.G.filter(c=>!valid([c],0n)).length===1&&Q.G.every(c=>c.length<=3));
   let M=new Set();
   for(let y=0n;y<1n<<BigInt(Q.N);y++){points++;if(valid(Q.G,y)){let x=y&((1n<<BigInt(n))-1n);ck(valid(F,x));M.add(String(x));models++}}
   for(let x=0n;x<1n<<BigInt(n);x++){
    ck(M.has(String(x))===valid(F,x),'one-defect original projection');lifts++
   }cases++
  }
  return {cases,points,models,lifts}
 }

 function corridorCampaign(){
  let seed=59369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,inhabited=0,witnesses=0,steps=0,stalls=0,missesWithModel=0,points=0,collective=0;
  for(let n=1;n<=7;n++)for(let t=0;t<64;t++){
   let B=new Work(100000000),F=source(n,seq(rnd(5*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B).filter(c=>!c.some(l=>c.includes(-l)));
   let has=false;for(let x=0n;x<1n<<BigInt(n);x++){if(valid(F,x))has=true;points++}
   let q=corridorAcquire(n,F,100000000,BigInt(rnd(1<<n)));
   cases++;inhabited+=Number(has);steps+=q.stats.moves;collective+=Number(q.stats.maxMove>1);
   if(q.status==='WITNESS'){ck(valid(F,BigInt(q.witness)));witnesses++}else{stalls++;missesWithModel+=Number(has)}
  }
  let traps=[];
  for(let n of [4,16,64,128,256]){
   let F=[[1]];for(let i=1;i<n;i++)for(let k=0;k<2;k++)F.push([-i,i+1],[i,-i-1]);
   let q=corridorAcquire(n,F,10000000);ck(q.status==='WITNESS'&&q.stats.moves===1&&q.stats.maxMove===n,'trap '+JSON.stringify(q));traps.push({n,work:q.work,stats:q.stats})
  }
  let F=[[1],[-1,2,3],[-2,4],[-4,2],[-4]],B=new Work(1000000);
  let q=safeCorridor(4,F,0n,B,0);
  ck(q===null&&valid(F,5n),'fixed-anchor refusal');
  let z=corridorAcquire(4,F,1000000);ck(z.status==='WITNESS','alternate '+JSON.stringify(z));
  return {cases,inhabited,witnesses,steps,stalls,missesWithModel,points,collective,traps,reverse:{fixedRefused:true,alternate:z}}
 }

 function breakFirstAcquire(n,input,cap){
  let A=Math.floor(cap/4),q=signedCoreWalk(n,input,A,{breakOnly:true,noise:5});
  if(q.status==='WITNESS')return {...q,arm:'signed-break'};
  let z=switchAcquire(n,input,cap-q.work,'factored-wide');
  return {...z,work:q.work+z.work,arm:'cooperative-fallback',breakWork:q.work}
 }
 function breakHeldoutCampaign(seeds=[58101,58102,58103],uniform=false){
  let rows=[];
  for(let seed0 of seeds){
   let seed=seed0,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
   for(let n of [32,64,96,128])for(let t=0;t<4;t++){
    let plant=0n;for(let i=1;i<=n;i++)if(rnd(2))plant|=bit(i);
    let F=seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(i=>rnd(2)?i:-i);
      if(uniform){while(!valid([c],plant))c=[...I].map(i=>rnd(2)?i:-i)}
      else if(!valid([c],plant))c[rnd(3)]*=-1;return c});
    let row={seed:seed0,n,t};
    for(let mode of ['signed-break','signed-original','switch-factored-wide','break-first']){
     let q=unitGeometrySolve(n,F,2000000,mode);if(q.status==='WITNESS')ck(valid(F,BigInt(q.witness)),'heldout original witness');
     row[mode]={status:q.status,work:q.work,flips:q.stats?.flips,best:q.stats?.best}
    }rows.push(row)
   }
  }return rows
 }

 function coreCampaign(modes=['quotient-joint','core-acquire','affine-flat','normal-flat','flat-walk','completion-portfolio','demand-walk','forest-walk','binary-demand','switch-acquire','switch-no-learn','switch-factored','switch-factored-wide']){
  let seed=4407,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},small=0,deltaChecks=0,rows=[];
  for(let n=1;n<=6;n++)for(let t=0;t<30;t++){
   let F=seq(rnd(3*n+1)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))));
   let q=signedCoreWalk(n,F,2000000,{audit:true});ck(q.status==='UNKNOWN'||q.status==='WITNESS'&&valid(F,BigInt(q.witness)));
   deltaChecks+=q.stats.deltaChecks;small++
  }
  const draw=(n,plant)=>seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(i=>rnd(2)?i:-i);if(plant!==null&&!valid([c],plant))c[rnd(3)]*=-1;return c});
  for(let n of [16,24,32,48,64,96])for(let t=0;t<4;t++){
   let plant=0n;for(let i=1;i<=n;i++)if(rnd(2))plant|=bit(i);
   let F=draw(n,plant);if(valid(F,0n)||valid(F,(1n<<BigInt(n))-1n)){t--;continue}
   let row={n,t,m:F.length};
   for(let mode of modes){
    let q=unitGeometrySolve(n,F,mode==='completion-portfolio'?6000000:2000000,mode);ck(q.status!=='EMPTY');if(q.status==='WITNESS')ck(valid(F,BigInt(q.witness)));
    if(mode.startsWith('switch-factored')){
     let A=new Work(100000000),B=new Work(100000000),old=replayFactoredLedger(n,F,q.proofLedger,A),compact=replayCompactLedger(n,F,q.proofLedger,B);
     ck(old&&compact&&JSON.stringify(old)===JSON.stringify(compact),'whole ledger compact replay');
     q.stats.ledgerReplay={expanded:A.cap-A.left,compact:B.cap-B.left}
    }
    row[mode]={status:q.status,work:q.work,arm:q.arm,stats:q.arm==='signed-core'||mode.startsWith('switch-')?q.stats:undefined};
   }rows.push(row)
  }
  ck(signedCoreWalk(1,[[1]],0).status==='UNKNOWN');
  return {small,deltaChecks,rows}
 }


 // §46: complement/glue directly in forbidden affine-flat coordinates.
 // Linear clauses / affine resolution: Beame & Sun, SAT 2026,
 // DOI 10.4230/LIPIcs.SAT.2026.5; arXiv:2605.15002v2.
 // Bucket elimination: Dechter 1999. DASHI integration with existing
 // source extraction, SCC, signed chart and original reopening.
 function flatKernel(n,B){
  const pay=()=>B.pay(n+1),sig=R=>{B.pay(1+R.length*(n+1));return R.map(([a,b])=>a+':'+b).join(',')};
  function canon(R){
   let M=new Map();
   for(let [a,b] of R){
    pay();while(a){pay();let k=a.toString(2).length;if(!M.has(k)){M.set(k,[a,b]);break}
     let [u,v]=M.get(k);a^=u;b^=v}
    if(!a&&b)return null;
   }
   let ks=[...M.keys()].sort((a,b)=>a-b);B.pay(1+ks.length*ks.length);
   for(let i=0;i<ks.length;i++)for(let j=i+1;j<ks.length;j++){
    pay();let [a,b]=M.get(ks[j]);if(a&bit(ks[i])){let [u,v]=M.get(ks[i]);M.set(ks[j],[a^u,b^v])}
   }
   return ks.map(k=>M.get(k));
  }
  function holds(R,x){return R.every(([a,b])=>{pay();return par(a&x)===b})}
  // Union of two distinct parallel affine cosets is one affine flat
  // over GF(2). Pair the differing right hand sides, then drop one row.
  function clean(F,merge=true){
   let D=new Map();
   for(let R of F){B.pay();if(R===null)continue;if(!R.length)return [[]];D.set(sig(R),R)}
   if(!merge)return [...D.values()];
   while(true){
    let groups=new Map(),changed=false;
    for(let [k,R] of D){B.pay(1+R.length*(n+1));let s=R.map(r=>String(r[0])).join(','),q=groups.get(s);
     if(!q){groups.set(s,[k,R]);continue}
     let [j,S]=q,p=R.findIndex((r,i)=>r[1]!==S[i][1]);ck(p>=0,'distinct cosets');
     let T=canon(R.flatMap(([a,b],i)=>i===p?[]:[[a^(b!==S[i][1]?R[p][0]:0n),b^(b!==S[i][1]?R[p][1]:0)]]));
     ck(T!==null&&T.length===R.length-1,'parallel union');D.delete(k);D.delete(j);if(!T.length)return [[]];D.set(sig(T),T);changed=true;break;
    }if(!changed)return [...D.values()];
   }
  }
  // Forbidden pivot bit is e(x); tail is an affine support not using v.
  function split(R,v){
   let p=R.findIndex(([a])=>{pay();return Boolean(a&bit(v))});
   if(p<0)return null;
   let [a,b]=R[p],tail=R.flatMap(([u,w],i)=>{pay();return i===p?[]:[[u&bit(v)?u^a:u,u&bit(v)?w^b:w]]});
   return {tail,a:a^bit(v),b};
  }
  function step(F,v,merge=true){
   let A=[],rest=[];
   for(let R of F){B.pay();let z=split(R,v);if(z)A.push(z);else rest.push(R)}
   // Both pivot values forbidden iff two active supports prescribe
   // opposite forbidden bits. The third (disagreement) row is essential.
   let pairs=0;
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
    B.pay();let P=A[i],Q=A[j];pairs++;
    let R=canon([...P.tail,...Q.tail,[P.a^Q.a,1^P.b^Q.b]]);
    if(R!==null)rest.push(R);
   }
   return {F:clean(rest,merge),trace:{v,A},pairs}
  }
  function reopen(trace,x){
   for(let i=trace.length-1;i>=0;i--){
    let {v,A}=trace[i],forbidden=null;
    for(let P of A){B.pay();if(holds(P.tail,x)){pay();let b=par(P.a&x)^P.b;ck(forbidden===null||forbidden===b,'both pivot bits forbidden');forbidden=b}}
    x&=~bit(v);if(forbidden===0)x|=bit(v);pay();
   }return x
  }
  const accepts=(F,x)=>!F.some(R=>holds(R,x));
  function project(F,free,adaptive=true,merge=true){
   F=clean(F,merge);let trace=[],pairs=0,peak=F.length,peakRows=F.reduce((s,r)=>s+r.length,0);
   while(free.length&&!F.some(r=>!r.length)){
    let v=free[0];if(adaptive){
     let C=new Map(free.map(i=>[i,0]));
     for(let R of F){let m=0n;for(let [a] of R){pay();m|=a}while(m){pay();let t=m&-m,k=t.toString(2).length;if(C.has(k))C.set(k,C.get(k)+1);m^=t}}
     for(let i of free){B.pay();if(C.get(i)<C.get(v))v=i}
    }
    free=free.filter(i=>i!==v);B.pay(1+free.length);
    let z=step(F,v,merge);F=z.F;trace.push(z.trace);pairs+=z.pairs;peak=Math.max(peak,F.length);peakRows=Math.max(peakRows,F.reduce((s,r)=>s+r.length,0));
   }
   return {F,trace,pairs,peak,peakRows}
  }
  return {canon,clean,step,reopen,accepts,project}
 }

 // Acquire a common intrinsic coordinate chart from the actual residual
 // normal span, then solve the connected components of its factor support.
 // No supplied separators or planted assignments.
 function flatNormalProject(n,H,B,adaptive=true,partConsumer=null){
  let K=flatKernel(n,B);H=K.clean(H);let D=new Map();
  for(let R of H)for(let [a] of R){B.pay(n+1);D.set(String(a),[a,0])}
  let N=[...D.values()],A=basis(n,N,B,true),L=A.chosen.map(i=>N[i]),rank=L.length,G=basis(n,L,B),J=flatKernel(rank,B);
  let F=H.map(R=>J.canon(R.map(([a,b])=>{let q=G.query(a);ck(q&&q[0]===0,'normal span');return [q[1],b]})));
  ck(F.every(R=>R!==null),'surjective normal chart');F=J.clean(F);
  let parent=seq(rank+1);
  function root(i){B.pay();while(parent[i]!==i){B.pay();i=parent[i]}return i}
  function ids(R){let m=0n;for(let [a] of R){B.pay(rank+1);m|=a}let out=[];while(m){B.pay(rank+1);let t=m&-m;out.push(t.toString(2).length);m^=t}return out}
  if(F.some(R=>!R.length))return {empty:true,rank,components:0,pairs:0,peak:1,peakRows:0};
  for(let R of F){let I=ids(R);for(let i=1;i<I.length;i++){B.pay();parent[root(I[i])]=root(I[0])}}
  let P=new Map();for(let i=1;i<=rank;i++){let k=root(i);if(!P.has(k))P.set(k,{ids:[],F:[]});P.get(k).ids.push(i)}
  for(let R of F){let I=ids(R);ck(I.length);P.get(root(I[0])).F.push(R)}
  let y=0n,pairs=0,peak=0,peakRows=0;
  for(let part of P.values()){
   if(partConsumer){
    let value=partConsumer(rank,part.F,B,part.ids);
    if(value===null)return {refused:true,rank,components:P.size,pairs,peak,peakRows};
    let mask=0n;for(let i of part.ids){B.pay(rank+1);mask|=bit(i)}
    value&=mask;ck(J.accepts(part.F,value),'normal component consumer witness');
    y|=value;B.pay(rank+1);continue
   }
   let z=J.project(part.F,part.ids,adaptive);pairs+=z.pairs;peak=Math.max(peak,z.peak);peakRows=Math.max(peakRows,z.peakRows);
   if(!J.accepts(z.F,0n))return {empty:true,rank,components:P.size,pairs,peak,peakRows};
   y|=J.reopen(z.trace,0n);B.pay(rank+1)
  }
  ck(J.accepts(F,y),'joint normal component witness');
  let M=basis(n,L.map(([a],i)=>[a,Number(Boolean(y&bit(i+1)))]),B);
  ck(M.bad===null,'surjective normal reopening');let x=M.model();
  ck(K.accepts(H,x),'original normal geometry reopening');
  return {empty:false,x,rank,components:P.size,pairs,peak,peakRows}
 }

 function affineFlatSolve(n,input,cap,adaptive=true,normal=false){
  let B=new Work(cap),stats={};
  try{
   let F=source(n,input,B),I=implicationChart(n,F,B),kind='affine-flat-empty';
   if(I.bad)return {status:'EMPTY',receipt:{kind,adaptive,normal},work:cap-B.left,stats};
   if(I.binary){B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,I.x));return {status:'WITNESS',witness:String(I.x),work:cap-B.left,stats}}
   let R=extract(F,B),A=basis(n,R.map(row).concat(I.rows),B),K=flatKernel(n,B);
   if(A.bad!==null)return {status:'EMPTY',receipt:{kind,adaptive,normal},work:cap-B.left,stats};
   let forms=[],free=[];
   for(let i=1;i<=n;i++){let q=A.reduce(bit(i),0);forms.push(q);if(q[0]===bit(i)&&q[1]===0)free.push(i)}
   let H=F.map(c=>K.canon(c.map(l=>{let [a,b]=forms[Math.abs(l)-1];return [a,b^Number(l<0)]})));
   let z=normal?flatNormalProject(n,H.filter(r=>r!==null),B,adaptive):K.project(H,free,adaptive);stats={rank:A.rank,free:free.length,normalRank:z.rank,components:z.components,pairs:z.pairs,peak:z.peak,peakRows:z.peakRows};
   if(normal?z.empty:!K.accepts(z.F,0n))return {status:'EMPTY',receipt:{kind,adaptive,normal},work:cap-B.left,stats};
   let y=normal?z.x:K.reopen(z.trace,0n),x=0n;
   for(let i=0;i<n;i++){B.pay(n+1);if(par(forms[i][0]&y)^forms[i][1])x|=bit(i+1)}
   B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),'literal affine-flat reopen');
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }

 // Bounded partial elimination followed by focused signed correction
 // on the remaining affine flats themselves. No CNF parity expansion.
 // A local probe flips all incident equation truth bits and hence
 // changes a flat's defect by an exactly accounted make/break amount.
 function flatWalk(n,F,free,B){
  if(F.some(R=>!R.length))return null;
  let I=seq(n+1).map(()=>[]),stats={flips:0,probes:0,restarts:0};
  for(let j=0;j<F.length;j++)for(let k=0;k<F[j].length;k++){
   let a=F[j][k][0];while(a){B.pay(n+1);let t=a&-a;I[t.toString(2).length].push([j,k]);a^=t}
  }
  let seed=460913;for(let R of F)for(let [a,b] of R){B.pay(n+1);seed=(Math.imul(seed^Number(a&0xffffffffn)^b,1664525)+1013904223)>>>0}
  function rnd(k){B.pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*k)}
  for(let r=0;r<16;r++){
   B.pay(1+n+F.length);stats.restarts++;let x=0n;for(let i of free){B.pay(n+1);if(r===1||r>1&&rnd(2))x|=bit(i)}
   let val=F.map(R=>R.map(([a,b])=>{B.pay(n+1);return par(a&x)^b})),count=val.map(R=>R.reduce((a,b)=>a+b,0));
   let bad=[],index=new Int32Array(F.length).fill(-1);
   function add(j){index[j]=bad.length;bad.push(j)}
   function del(j){let k=index[j],v=bad.pop();if(k<bad.length){bad[k]=v;index[v]=k}index[j]=-1}
   for(let j=0;j<F.length;j++){B.pay();if(count[j]===0)add(j)}
   for(let t=0;t<32*(n+F.length+1);t++){
    B.pay();if(!bad.length)return {x,stats};
    let j=bad[rnd(bad.length)],m=0n;for(let [a] of F[j]){B.pay(n+1);m|=a}
    let cand=[],best=Infinity,D=new Map(),options=[];
    while(m){B.pay(n+1);let a=m&-m,v=a.toString(2).length;m^=a;options.push(v);stats.probes++;
     let changes=new Map();for(let [k,l] of I[v]){B.pay();changes.set(k,(changes.get(k)??0)+(val[k][l]?-1:1))}
     let d=0;for(let [k,delta] of changes){B.pay();d+=Number(count[k]+delta===0)-Number(count[k]===0)}
     D.set(v,[d,changes]);if(d<best){best=d;cand=[v]}else if(d===best)cand.push(v)
    }
    ck(cand.length,'nonconstant flat');let v=best>=0&&rnd(5)<2?options[rnd(options.length)]:cand[rnd(cand.length)],before=bad.length,[delta,changes]=D.get(v);
    for(let [k,l] of I[v]){B.pay();val[k][l]^=1}
    for(let [k,d] of changes){B.pay();let old=count[k];count[k]+=d;ck(count[k]>=0);if(old===0&&count[k]>0)del(k);if(old>0&&count[k]===0)add(k)}
    x^=bit(v);B.pay(n+1);stats.flips++;ck(bad.length-before===delta,'flat signed delta')
   }
  }
  return null
 }
 function flatCompletionWalk(n,input,cap){
  let B=new Work(cap),stats={};
  try{
   let F=source(n,input,B),I=implicationChart(n,F,B);if(I.bad)return {status:'UNKNOWN',work:cap-B.left,stats};
   let A=basis(n,extract(F,B).map(row).concat(I.rows),B);if(A.bad!==null)return {status:'UNKNOWN',work:cap-B.left,stats};
   let forms=[],free=[];for(let i=1;i<=n;i++){let q=A.reduce(bit(i),0);forms.push(q);if(q[0]===bit(i)&&q[1]===0)free.push(i)}
   let K=flatKernel(n,B),H=K.clean(F.map(c=>K.canon(c.map(l=>{let [a,b]=forms[Math.abs(l)-1];return [a,b^Number(l<0)]})))),trace=[];
   // Only accept an actual non-growth contraction. Cheap count guard
   // avoids the full dense pair projection; an unsuccessful probe is paid.
   while(free.length&&!H.some(R=>!R.length)){
    let C=new Map(free.map(i=>[i,0]));
    for(let R of H){let m=0n;for(let [a] of R){B.pay(n+1);m|=a}while(m){B.pay(n+1);let t=m&-m,i=t.toString(2).length;m^=t;C.set(i,(C.get(i)??0)+1)}}
    let v=free[0];for(let i of free){B.pay();if(C.get(i)<C.get(v))v=i}
    if(C.get(v)>3)break;let z=K.step(H,v);if(z.F.length>H.length)break;
    H=z.F;trace.push(z.trace);free=free.filter(i=>i!==v);B.pay(1+free.length)
   }
   stats={rank:A.rank,free:free.length,eliminated:trace.length,flats:H.length};
   let q=flatWalk(n,H,free,B);if(!q)return {status:'UNKNOWN',work:cap-B.left,stats};
   ck(K.accepts(H,q.x),'flat walk replay');let y=K.reopen(trace,q.x),x=0n;
   for(let i=0;i<n;i++){B.pay(n+1);if(par(forms[i][0]&y)^forms[i][1])x|=bit(i+1)}
   B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),'original flat walk reopen');
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats:{...stats,...q.stats}};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }

 function flatCampaign(){
  let seed=460369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},checks=0,unions=0,reopens=0,original=0,rows=[];
  for(let n=1;n<=6;n++)for(let t=0;t<50;t++){
   let B=new Work(100000000),K=flatKernel(n,B),F=seq(rnd(9)).map(()=>K.canon(seq(rnd(4)).map(()=>[BigInt(rnd(1<<n)),rnd(2)]))).filter(x=>x!==null),v=1+rnd(n),C=K.clean(F);
   let z=K.step(C,v);
   for(let x=0n;x<1n<<BigInt(n);x++){
    ck(K.accepts(F,x)===K.accepts(C,x),'parallel union equivalence');unions++;
    let l=x&~bit(v),h=l|bit(v),want=K.accepts(F,l)||K.accepts(F,h);
    ck(K.accepts(z.F,l)===want,'exact projected complement');checks++;
    if(want){let y=K.reopen([z.trace],l);ck(K.accepts(F,y)&&((y^l)&~bit(v))===0n,'exact reverse');reopens++}
   }
   let Q=seq(rnd(4*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),q=affineFlatSolve(n,Q,10000000),truth=seq(1<<n).some(x=>valid(Q,BigInt(x)));
   ck(q.status===(truth?'WITNESS':'EMPTY'),'original classification');
   if(truth)ck(valid(Q,BigInt(q.witness)));else ck(verifyUnit(n,Q,q.receipt,new Work(10000000)),'original empty replay');original++;let normal=affineFlatSolve(n,Q,10000000,true,true);ck(normal.status===q.status,'normal classification');if(truth)ck(valid(Q,BigInt(normal.witness)));else ck(verifyUnit(n,Q,normal.receipt,new Work(10000000)),'normal empty replay');
  }
  // Direct XNF long parallel cosets: clauses can stay linear rather
  // than expand into exponentially many ordinary clauses.
  for(let n of [8,16,32,64]){
   let B=new Work(100000000),K=flatKernel(n,B),m=(1n<<BigInt(n))-1n,F=[K.canon([[m,0],[1n,0]]),K.canon([[m,0],[1n,1]])],C=K.clean(F);
   ck(C.length===1&&C[0].length===1&&C[0][0][0]===m&&C[0][0][1]===0,'parity completion');rows.push({n,flats:C.length,rank:C[0].length,work:B.cap-B.left})
  }
  return {checks,unions,reopens,original,rows}
 }


 // Fixed per-arm caps: retain the exact old policies at their old
 // allocation, then offer the complementary view. No claim of
 // equal-total-budget dominance or cap monotonicity for old modes.

 // §46 reverse construction: exact projected forbidden-flat size
 // can be superpolynomial even for an O(k^2)-gate lifted source.
 // Standard quadratic Boolean graph (degree-two Veronese features).
 // This is a representation-specific counting argument, not a general
 // computational lower bound or an attribution to historical philosophy.
 function quadraticGraphSource(k){
  ck(Number.isSafeInteger(k)&&k>=2);
  let pairs=[];for(let i=1;i<=k;i++)for(let j=i+1;j<=k;j++)pairs.push([i,j]);
  let h=pairs.length,d=k+h,n=d+2*h,F=[],mismatch=[];
  for(let a=0;a<h;a++){
   let [i,j]=pairs[a],z=k+a+1,t=d+a+1,u=d+h+a+1;
   // t = x_i AND x_j; u = z XOR t.
   F.push([-t,i],[-t,j],[t,-i,-j]);
   for(let b=0;b<4;b++){let p=b&1,q=b>>1;F.push([p?-z:z,q?-t:t,(p^q)?u:-u])}
   mismatch.push(u)
  }
  F.push(mismatch);
  function graph(x){let z=x;for(let a=0;a<h;a++){let [i,j]=pairs[a];if((x&bit(i))&&(x&bit(j)))z|=bit(k+a+1)}return z}
  function extend(x){let y=x;
   for(let a=0;a<h;a++){let [i,j]=pairs[a],p=Boolean(x&bit(i))&&Boolean(x&bit(j));if(p)y|=bit(d+a+1);if(p!==Boolean(x&bit(k+a+1)))y|=bit(d+h+a+1)}
   return y
  }
  return {k,d,n,F,pairs,graph,extend}
 }
 function quadraticGraphCampaign(){
  let pairChecks=0,projectionChecks=0,reopens=0,rows=[];
  for(let k=2;k<=8;k++){
   let Q=quadraticGraphSource(k),A=seq(1<<k).map(i=>Q.graph(BigInt(i))),D=new Set();
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
    let key=String(A[i]^A[j]);ck(!D.has(key),'four distinct graph points cannot form affine plane');D.add(key);pairChecks++;
   }
   let row={k,coordinates:Q.d,sourceVariables:Q.n,sourceClauses:Q.F.length,graphPoints:A.length,minimumFlats:A.length/2,pairChecks:D.size};
   if(k<=4){
    // Literal functional gate projection, not an externally supplied graph.
    let B=new Work(100000000),G=factorDAG(Q.n,B);
    let z=G.project(Q.F.map(c=>G.any(c.map(l=>Math.sign(l)*(Math.abs(l)+1)))),seq(Q.n-Q.d).map(i=>Q.d+i+1));
    for(let x=0n;x<1n<<BigInt(Q.d);x++){
     let allowed=x!==Q.graph(x&((1n<<BigInt(k))-1n)),actual=z.factors.every(G.evaluator(x));
     ck(actual===allowed&&valid(Q.F,Q.extend(x))===allowed,'literal projected graph complement');projectionChecks++;
     if(allowed){let y=G.reopen(z,x);ck((y&((1n<<BigInt(Q.d))-1n))===x&&valid(Q.F,y),'original auxiliary reopening');reopens++}
    }
    row.projectionWork=B.cap-B.left;
   }
   rows.push(row)
  }
  return {pairChecks,projectionChecks,reopens,rows}
 }


 // §47: exact min-sum elimination on a source-acquired independent
 // coordinate block. Classical min-sum/bucket elimination (Dechter),
 // focused make/break search (Selman/Kautz/Cohen). DASHI weld: retain
 // competing port demands rather than materializing all resolvents.
 function demandChart(n,input,B){
  let F=source(n,input,B).filter(c=>!c.some(l=>c.includes(-l))),occ=seq(n+1).map(()=>[]),neigh=seq(n+1).map(()=>new Set());
  for(let j=0;j<F.length;j++){let C=F[j];B.pay(1+C.length*C.length);for(let l of C){let v=Math.abs(l);occ[v].push(j);for(let q of C)if(Math.abs(q)!==v)neigh[v].add(Math.abs(q))}}
  let order=seq(n).map(i=>i+1);B.pay(1+n*n);order.sort((a,b)=>neigh[a].size-neigh[b].size||occ[a].length-occ[b].length||a-b);
  let pivot=new Uint8Array(n+1),blocked=new Uint8Array(n+1),P=[],free=[];
  for(let v of order){B.pay();if(blocked[v])continue;pivot[v]=1;P.push(v);for(let u of neigh[v]){B.pay();blocked[u]=1}}
  for(let i=1;i<=n;i++){B.pay();if(!pivot[i])free.push(i)}
  let rows=[],inc=seq(n+1).map(()=>[]),groups=seq(n+1).map(()=>[]);
  for(let j=0;j<F.length;j++){
   let c=F[j],p=c.filter(l=>pivot[Math.abs(l)]);B.pay(1+c.length);ck(p.length<=1,'independent pivot source');
   let l=p[0]??0,tail=c.filter(z=>z!==l);rows.push({v:Math.abs(l),sign:Number(l>0),tail});
   groups[Math.abs(l)].push(j);for(let t of tail){B.pay();inc[Math.abs(t)].push([j,t>0])}
  }
  return {F,rows,inc,groups,P,free,pivot}
 }
 function demandState(C,x,B){
  let count=new Int32Array(C.rows.length),dem=Array.from({length:C.groups.length},()=>[0,0]);
  for(let j=0;j<C.rows.length;j++){let {v,sign,tail}=C.rows[j];B.pay(1+tail.length);count[j]=tail.reduce((s,l)=>s+Number(Boolean(x[Math.abs(l)])===(l>0)),0);if(!count[j])dem[v][sign]++}
  const debt=(v,a,b)=>v===0?a+b:Math.min(a,b);
  let E=0;for(let v=0;v<dem.length;v++){B.pay();E+=debt(v,...dem[v])}
  function probe(i){
   let D=new Map(),updates=[];
   for(let [j,pos] of C.inc[i]){B.pay();let r=C.rows[j],old=count[j],next=old+(Boolean(x[i])===pos?-1:1);updates.push([j,next]);let d=Number(next===0)-Number(old===0);
    if(d){if(!D.has(r.v))D.set(r.v,[0,0]);D.get(r.v)[r.sign]+=d}}
   let delta=0;for(let [v,[a,b]] of D){B.pay();let [p,q]=dem[v];delta+=debt(v,p+a,q+b)-debt(v,p,q)}
   return {i,D,updates,delta}
  }
  function apply(z){for(let [j,v] of z.updates){B.pay();count[j]=v}for(let [i,[a,b]] of z.D){B.pay();dem[i][0]+=a;dem[i][1]+=b;ck(dem[i].every(t=>t>=0))}x[z.i]^=1;E+=z.delta;ck(E>=0)}
  function focus(rnd){
   let G=[];for(let v=0;v<dem.length;v++){B.pay();if(debt(v,...dem[v]))G.push(v)}
   if(!G.length)return [];
   let v=G[rnd(G.length)],L=[],S=new Set();
   // For a conflicting pivot, focus on a currently active demand from
   // either side; one of those demands must be discharged by any repair.
   for(let j of C.groups[v]){B.pay();if(!count[j])L.push(j)}
   if(v){let side=rnd(2);L=L.filter(j=>{B.pay();return C.rows[j].sign===side})}
   if(!L.length)return [];
   let tail=C.rows[L[rnd(L.length)]].tail;for(let l of tail){B.pay();S.add(Math.abs(l))}
   return [...S]
  }
  function reopen(){let y=0n;for(let i of C.free){B.pay(1+C.pivot.length);if(x[i])y|=bit(i)}for(let v of C.P){B.pay(1+C.pivot.length);if(dem[v][1]>dem[v][0])y|=bit(v)}return y}
  return {count,dem,probe,apply,focus,reopen,energy:()=>E}
 }

 // §52: tensor Walsh on an actual conditional demand block.
 // All groups use the same physical free-coordinate chart. Preserve
 // signed coefficients, not power; min is applied AFTER inversion.
 // C3 donor geometry: separable transforms, inverse and phase retention;
 // here the literal Boolean domain is (C2)^b, not C3 or C_(2^b).
 function demandWalshBlock(C,x,S,I,B){
  ck(I.length<=8&&new Set(I).size===I.length&&I.every(i=>C.free.includes(i)),'block chart');
  let b=I.length,L=2**b,loc=new Map(I.map((i,j)=>[i,j])),groups=new Set();
  for(let i of I)for(let [j] of C.inc[i]){B.pay();groups.add(C.rows[j].v)}
  let E=Array(L).fill(S.energy()),original=0;
  B.pay(1+L);
  const debt=(v,a,b)=>v?Math.min(a,b):a+b;
  for(let v of groups){
   let A=[Array(L).fill(0),Array(L).fill(0)];B.pay(2*L);
   original+=debt(v,...S.dem[v]);
   for(let j of C.groups[v]){
    let {sign,tail}=C.rows[j],terms=[],ok=true;
    for(let l of tail){B.pay();let i=Math.abs(l);if(loc.has(i))terms.push([loc.get(i),Number(l>0)]);else if(Boolean(x[i])===(l>0)){ok=false;break}}
    if(!ok)continue;
    let scale=L/2**terms.length,coef=[[0,scale]];
    for(let [i,positive] of terms){B.pay(coef.length);coef=coef.concat(coef.map(([a,c])=>[a|1<<i,positive?c:-c]))}
    for(let [a,c] of coef){B.pay();A[sign][a]+=c}
   }
   // Unnormalized inverse Walsh, exact integer butterflies. A_j/L
   // is the actual signed coefficient; all outputs divide by L.
   for(let a of A)for(let h=1;h<L;h*=2)for(let i=0;i<L;i+=2*h)for(let j=i;j<i+h;j++){
    B.pay(2);let p=a[j],q=a[j+h];a[j]=p+q;a[j+h]=p-q
   }
   for(let i=0;i<L;i++){B.pay();ck(A[0][i]%L===0&&A[1][i]%L===0&&A[0][i]>=0&&A[1][i]>=0,'exact signed demand inversion');E[i]+=debt(v,A[0][i]/L,A[1][i]/L)}
  }
  for(let i=0;i<L;i++){B.pay();E[i]-=original}
  let current=I.reduce((a,i,j)=>a|(x[i]<<j),0);ck(E[current]===S.energy(),'same original minimized defect');
  let best=current;for(let i=0;i<L;i++){B.pay();if(E[i]<E[best])best=i}
  return {E,best,current,groups:groups.size}
 }

 // §53: one conditional consumer, two representations. The Gray
 // traversal uses the existing exact demand updates. On refusal it
 // touches only a private copy, never the live caller state.
 function demandGrayBlock(C,x,S,I,B){
  ck(I.length<=8&&new Set(I).size===I.length&&I.every(i=>C.free.includes(i)),'block chart');
  let L=2**I.length,y=x.slice(),T=demandState(C,y,B),E=Array(L),current=I.reduce((a,i,j)=>a|(x[i]<<j),0);
  B.pay(1+y.length+L);ck(T.energy()===S.energy());E[current]=T.energy();
  // Reflected Gray coordinates flip 2^(b-1-j) times. Cheapest
  // incidence goes first; tie uses original coordinate index.
  let order=I.map((v,j)=>({v,j,w:C.inc[v].length}));B.pay(1+I.length**2);
  order.sort((a,b)=>a.w-b.w||a.v-b.v);
  let prev=0,mask=current;
  for(let k=1;k<L;k++){
   let gray=k^(k>>1),diff=gray^prev,j=31-Math.clz32(diff),a=order[j];
   B.pay();T.apply(T.probe(a.v));mask^=1<<a.j;E[mask]=T.energy();prev=gray
  }
  let best=current;for(let k=0;k<L;k++){B.pay();if(E[k]<E[best])best=k}
  return {E,best,current}
 }
 // Upper bounds for the two explicit logical meters, including
 // private state reconstruction and coordinate sorting. Not actual
 // machine-bit bounds. The selector itself is metered separately.
 function demandBlockCeilings(C,I,B){
  let b=I.length,L=2**b,G=new Set(),inc=0;
  for(let i of I)for(let [j] of C.inc[i]){B.pay();inc++;G.add(C.rows[j].v)}
  let init=C.groups.length;for(let r of C.rows){B.pay();init+=1+r.tail.length}
  let weights=I.map(v=>C.inc[v].length);B.pay(1+b*b);weights.sort((a,b)=>a-b);
  // Probe <=2d, apply <=2d; one loop unit per Gray step.
  let gray=init+1+C.groups.length+L+1+b*b+L+(L-1);
  for(let j=0;j<b;j++)gray+=4*weights[j]*2**(b-1-j);
  let walsh=inc+1+L+2*L;
  for(let v of G){
   walsh+=2*L+2*b*L+L;
   for(let j of C.groups[v]){
    let t=C.rows[j].tail;B.pay(1+t.length);
    let k=t.filter(l=>I.includes(Math.abs(l))).length;
    walsh+=t.length+2*2**k-1
   }
  }
  return {gray,walsh}
 }
 function demandSelectedBlock(C,x,S,I,B){
  let ceilings=demandBlockCeilings(C,I,B),mode=ceilings.gray<=ceilings.walsh?'gray':'walsh',before=B.left;
  let q=mode==='gray'?demandGrayBlock(C,x,S,I,B):demandWalshBlock(C,x,S,I,B);
  ck(before-B.left<=ceilings[mode],'actual selected block bounded');
  return {...q,mode,ceilings,blockWork:before-B.left}
 }
 function selectionCampaign(){
  let seed=53369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,points=0,gray=0,walsh=0,grayWork=0,walshWork=0,selectedWork=0,selectorWork=0,refusals=0;
  for(let n=1;n<=10;n++)for(let t=0;t<48;t++){
   let F=seq(rnd(5*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=demandChart(n,F,B),x=new Uint8Array(n+1);
   for(let i of C.free)x[i]=rnd(2);
   let S=demandState(C,x,B),I=C.free.slice(0,Math.min(7,C.free.length)),A=new Work(100000000),W=new Work(100000000),Q=new Work(100000000);
   let a=demandGrayBlock(C,x,S,I,A),w=demandWalshBlock(C,x,S,I,W),q=demandSelectedBlock(C,x,S,I,Q);
   ck(JSON.stringify(a.E)===JSON.stringify(w.E)&&JSON.stringify(q.E)===JSON.stringify(a.E),'same exact conditional language');
   ck(A.cap-A.left<=q.ceilings.gray&&W.cap-W.left<=q.ceilings.walsh,'both arm ceilings');
   cases++;points+=a.E.length;gray+=Number(q.mode==='gray');walsh+=Number(q.mode==='walsh');grayWork+=A.cap-A.left;walshWork+=W.cap-W.left;selectedWork+=q.blockWork;selectorWork+=Q.cap-Q.left-q.blockWork;
   let old=x.slice(),e=S.energy();try{demandGrayBlock(C,x,S,I,new Work(0));ck(false)}catch(err){ck(err instanceof Refusal);refusals++}ck(JSON.stringify(x)===JSON.stringify(old)&&S.energy()===e,'transactional refusal')
  }
  return {cases,points,gray,walsh,grayWork,walshWork,selectedWork,selectorWork,refusals}
 }

 function walshBlockCampaign(){
  let seed=52369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,points=0,improved=0,strictBeyondSingles=0;
  for(let n=1;n<=8;n++)for(let t=0;t<48;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=demandChart(n,F,B),x=new Uint8Array(n+1);
   for(let i of C.free)x[i]=rnd(2);
   let S=demandState(C,x,B),I=C.free.slice(0,Math.min(5,C.free.length)),q=demandWalshBlock(C,x,S,I,B);
   cases++;if(q.E[q.best]<S.energy()){improved++;if(I.every(i=>S.probe(i).delta>=0))strictBeyondSingles++}
   for(let a=0;a<q.E.length;a++){let y=x.slice();for(let j=0;j<I.length;j++)y[I[j]]=a>>j&1;
    let Z=demandState(C,y,B);ck(q.E[a]===Z.energy()&&C.F.filter(c=>!valid([c],Z.reopen())).length===q.E[a],'literal block reopening');points++}
  }
  // Phase-blind obstruction: [x] and [not x] have equal Walsh
  // powers, but opposite unique witnesses and opposite signed gains.
  let phase=[];for(let l of [1,-1]){let B=new Work(10000),F=[[l]],C=demandChart(1,F,B);let vals=[0n,1n].map(y=>Number(!valid(F,y)));phase.push({literal:l,values:vals,walsh:[vals[0]+vals[1],vals[0]-vals[1]]})}
  ck(phase[0].walsh.every((a,i)=>a*a===phase[1].walsh[i]**2)&&phase[0].values[0]!==phase[1].values[0]);
  // Reverse: an easy literal source with n+1 defect frequencies,
  // but every frequency of its zero-indicator is nonzero.
  let reverse=[];
  for(let n=1;n<=12;n++){
   let L=2**n,F=seq(n).map(i=>[i+1]),d=seq(L).map(i=>F.filter(c=>!valid([c],BigInt(i))).length),z=d.map(e=>Number(e===0));
   function W(a){a=a.slice();for(let h=1;h<L;h*=2)for(let i=0;i<L;i+=2*h)for(let j=i;j<i+h;j++){let p=a[j],q=a[j+h];a[j]=p+q;a[j+h]=p-q}return a}
   let A=W(d),Z=W(z);ck(A.filter(v=>v!==0).length===n+1&&Z.every(v=>Math.abs(v)===1),'unit source spectral expansion');
   reverse.push({n,defectSupport:n+1,indicatorSupport:L})
  }
  return {cases,points,improved,strictBeyondSingles,phase,reverse}
 }

 function demandWalk(n,input,cap,opts={}){
  let incumbent=null;let B=new Work(cap),stats={pivots:0,free:0,flips:0,probes:0,restarts:0,best:null};
  try{
   let C=demandChart(n,input,B);stats.pivots=C.P.length;stats.free=C.free.length;
   let seed=470369;for(let c of C.F)for(let l of c){B.pay();seed=(Math.imul(seed^l,1664525)+1013904223)>>>0}
   function rnd(k){B.pay();return Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*k)}
   for(let r=0;r<16;r++){
    B.pay(1+n);stats.restarts++;let x=new Uint8Array(n+1);for(let v of C.free){B.pay();x[v]=r===0&&opts.initial!==undefined?Number(Boolean(BigInt(opts.initial)&bit(v))):r<2?r:rnd(2)}
    let S=demandState(C,x,B);
    for(let t=0;t<=32*(n+C.F.length+1);t++){
     B.pay();let E=S.energy();if(opts.transfer&&(stats.best===null||E<stats.best))incumbent=String(S.reopen());stats.best=Math.min(stats.best??E,E);
     if(!E){let y=S.reopen();B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,y),'literal demand reopening');return {status:'WITNESS',witness:String(y),work:cap-B.left,stats}}
     if(t===32*(n+C.F.length+1))break;
     let I=S.focus(rnd);if(!I.length){I=C.free;if(!I.length)break}
     let Z=[],best=Infinity,choices=[];for(let i of I){let q=S.probe(i);stats.probes++;Z.push(q);if(q.delta<best){best=q.delta;choices=[q]}else if(q.delta===best)choices.push(q)}
     if(opts.walsh&&best>=0&&t%8===0){
      // Use source incidence, not a global spectral oracle. Current focus
      // plus other free coordinates in the same original pivot groups.
      let J=new Set(I.slice(0,5));for(let i of I){for(let [j] of C.inc[i]){let v=C.rows[j].v;for(let k of C.groups[v])for(let l of C.rows[k].tail){B.pay();if(J.size<5)J.add(Math.abs(l))}if(J.size>=5)break}if(J.size>=5)break}
      let q=opts.selectBlock?demandSelectedBlock(C,x,S,[...J],B):demandWalshBlock(C,x,S,[...J],B);stats.walshBlocks=(stats.walshBlocks??0)+1;
      if(q.E[q.best]<E){let U=[...J];for(let j=0;j<U.length;j++)if(x[U[j]]!==(q.best>>j&1)){S.apply(S.probe(U[j]));stats.flips++}
       ck(S.energy()===q.E[q.best],'spectral block exact application');stats.walshHits=(stats.walshHits??0)+1;continue}
     }
     let z=best>=0&&rnd(5)<2?Z[rnd(Z.length)]:choices[rnd(choices.length)];S.apply(z);stats.flips++;
     if(opts.audit){let y=S.reopen();B.pay(1+n+C.F.reduce((s,c)=>s+1+c.length,0));ck(C.F.filter(c=>!valid([c],y)).length===S.energy(),'exact minimized original defect')}
    }
   }return {status:'UNKNOWN',work:cap-B.left,stats,...(opts.transfer?{incumbent}:{})}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats,...(opts.transfer?{incumbent}:{})};throw e}
 }
 function demandCampaign(){
  let seed=47073,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),states=0,extensions=0,flips=0,cases=0;
  for(let n=0;n<=7;n++)for(let t=0;t<36;t++){
   let F=n?seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))):[[],[]].slice(0,rnd(3)),B=new Work(100000000),C=demandChart(n,F,B);
   for(let a=0;a<2**C.free.length;a++){
    let x=new Uint8Array(n+1);for(let j=0;j<C.free.length;j++)x[C.free[j]]=a>>j&1;
    let S=demandState(C,x,B),best=Infinity;
    for(let b=0;b<2**C.P.length;b++){let y=0n;for(let i of C.free)if(x[i])y|=bit(i);for(let j=0;j<C.P.length;j++)if(b>>j&1)y|=bit(C.P[j]);best=Math.min(best,F.filter(c=>!valid([c],y)).length);extensions++}
    ck(S.energy()===best&&F.filter(c=>!valid([c],S.reopen())).length===best,'exact min-sum projection');states++;
    for(let i of C.free){let old=S.energy(),q=S.probe(i);S.apply(q);let T=demandState(C,x,B);ck(T.energy()===S.energy()&&S.energy()===old+q.delta,'incremental demand update');S.apply(S.probe(i));ck(S.energy()===old);flips++}
   }cases++
  }
  return {cases,states,extensions,flips}
 }


 // §47 reverse weld: an arbitrary original width<=3 clause survives
 // exact min-sum projection. Split it across a private pivot; either
 // both tails are false (minimum defect 1), or there is a zero choice.
 function demandSplitSource(n,F){
  let H=[],P=[];
  for(let j=0;j<F.length;j++){
   let C=F[j];ck(C.length<=3,'original width');let v=n+j+1,k=Math.floor(C.length/2);
   H.push([...C.slice(0,k),v],[...C.slice(k),-v]);P.push(v)
  }
  function extend(x){let y=x;for(let j=0;j<F.length;j++){
   let C=F[j],k=Math.floor(C.length/2);
   if(!valid([C.slice(0,k)],x))y|=bit(P[j])
  }return y}
  return {n:n+F.length,F:H,pivots:P,extend}
 }
 function demandSplitCampaign(){
  let seed=4717,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),checks=0,extensions=0;
  for(let n=1;n<=5;n++)for(let t=0;t<30;t++){
   let F=seq(rnd(6)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),Q=demandSplitSource(n,F);
   for(let x=0n;x<1n<<BigInt(n);x++){
    let defect=F.filter(c=>!valid([c],x)).length,best=Infinity;
    for(let y=0n;y<1n<<BigInt(F.length);y++){best=Math.min(best,Q.F.filter(c=>!valid([c],x|(y<<BigInt(n)))).length);extensions++}
    ck(best===defect&&Q.F.filter(c=>!valid([c],Q.extend(x))).length===best,'arbitrary source exact demand residual');checks++
   }
  }return {checks,extensions}
 }


 // §48: actual independent conditional factor-tree completion.
 // Classical tree-structured min-sum / very large neighbourhood
 // search (Dechter 1999; Ahuja et al. 2002). DASHI integration:
 // original incumbent transport across acquired complementary charts.
 function forestIngress(n,input,B){
  let F=source(n,input,B).filter(c=>!c.some(l=>c.includes(-l))),I=seq(n+1).map(()=>[]);
  for(let j=0;j<F.length;j++)for(let l of F[j]){B.pay();I[Math.abs(l)].push(j)}
  return {n,F,I}
 }
 function forestChart(C,order,B){
  let {n,F,I}=C,parent=seq(n+1+F.length),sz=parent.map(()=>1),active=new Uint8Array(n+1),P=[];
  B.pay(1+parent.length*2);
  function root(v){while(parent[v]!==v){B.pay();v=parent[v]}B.pay();return v}
  function join(a,b){a=root(a);b=root(b);ck(a!==b,'forest cycle');if(sz[a]<sz[b])[a,b]=[b,a];parent[b]=a;sz[a]+=sz[b];B.pay(2)}
  for(let v of order){
   B.pay();ck(v>=1&&v<=n&&!active[v],'chart order');let S=new Set(),ok=true;
   for(let j of I[v]){let k=root(n+1+j);if(S.has(k)){ok=false;break}S.add(k)}
   if(!ok)continue;active[v]=1;P.push(v);for(let j of I[v])join(v,n+1+j)
  }
  // Orient the actual induced bipartite forest once.
  let adj=seq(parent.length).map(()=>[]),roots=[],traversal=[],par=parent.map(()=>-1);
  B.pay(1+3*parent.length);
  for(let v of P)for(let j of I[v]){B.pay(2);adj[v].push(n+1+j);adj[n+1+j].push(v)}
  for(let v of P){B.pay();if(par[v]!==-1)continue;roots.push(v);par[v]=0;let stack=[v];
   while(stack.length){let u=stack.pop();traversal.push(u);B.pay();for(let z of adj[u]){B.pay();if(z===par[u])continue;ck(par[z]===-1,'oriented forest');par[z]=u;stack.push(z)}}
  }
  return {active,P,roots,traversal,par,adj}
 }
 function forestMinimum(C,H,x,B){
  let {n,F}=C,{active,P,roots,traversal,par,adj}=H,V=n+1+F.length,dp=seq(V).map(()=>[0,0]),choice=seq(V).map(()=>null),outside=0;
  B.pay(1+3*V);
  for(let j=0;j<F.length;j++){let u=n+1+j;if(adj[u].length)continue;B.pay(1+F[j].length);if(!valid([F[j]],x))outside++}
  for(let k=traversal.length-1;k>=0;k--){
   let u=traversal[k];B.pay();
   if(u<=n){for(let v of adj[u])if(v!==par[u]){B.pay(2);dp[u][0]+=dp[v][0];dp[u][1]+=dp[v][1]}continue}
   let c=F[u-n-1],p=par[u],sign=new Map(),fixed=false;
   for(let l of c){B.pay();let v=Math.abs(l);if(active[v])sign.set(v,Number(l>0));else if(Boolean(x&bit(v))===(l>0))fixed=true}
   let kids=adj[u].filter(v=>v!==p),base=0,baseSat=false,flip=null,delta=Infinity,bs=[];
   for(let v of kids){B.pay();let [a,b]=dp[v],old=Number(Boolean(x&bit(v))),z=a===b?old:Number(b<a);bs.push(z);base+=dp[v][z];
    if(z===sign.get(v))baseSat=true;
    else {let d=dp[v][1-z]-dp[v][z];if(d<delta){delta=d;flip=bs.length-1}}
   }
   choice[u]=[];
   for(let b=0;b<2;b++){B.pay(1+bs.length);let z=[...bs],e=base;
    if(!fixed&&!baseSat&&b!==sign.get(p)){if(delta<1){z[flip]^=1;e+=delta}else e++}
    choice[u][b]=z;dp[u][b]=e
   }
  }
  let y=x,E=outside;
  for(let v of roots){B.pay();let [a,b]=dp[v],z=a===b?Number(Boolean(x&bit(v))):Number(b<a);E+=dp[v][z];if(z)y|=bit(v);else y&=~bit(v)}
  for(let u of traversal){B.pay();if(u<=n)continue;let b=Number(Boolean(y&bit(par[u]))),z=choice[u][b],k=0;
   for(let v of adj[u])if(v!==par[u]){B.pay();if(z[k++])y|=bit(v);else y&=~bit(v)}
  }
  B.pay(1+n+C.F.reduce((s,c)=>s+1+c.length,0));ck(C.F.filter(c=>!valid([c],y)).length===E,'attained forest defect');
  return {y,E}
 }
 function forestWalk(n,input,cap){
  let B=new Work(cap),stats={charts:0,maxActive:0,best:null,strict:0,escapes:0};
  try{
   let C=forestIngress(n,input,B),seed=480369,V=1+n+input.reduce((s,c)=>s+1+c.length,0);
   for(let c of C.F)for(let l of c){B.pay();seed=(Math.imul(seed^l,1664525)+1013904223)>>>0}
   function rnd(k){B.pay();return Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*k)}
   function energy(x){B.pay(V);return C.F.filter(c=>!valid([c],x))}
   let best=null;
   for(let r=0;r<8;r++){
    let x=0n;for(let i=1;i<=n;i++){B.pay();if(r===1||r>1&&rnd(2))x|=bit(i)}
    if(r>1&&best!==null&&r%2===0)x=best;
    let bad=energy(x);
    for(let t=0;t<8*(n+C.F.length+1);t++){
     B.pay();if(stats.best===null||bad.length<stats.best){stats.best=bad.length;best=x}
     if(!bad.length){B.pay(V);ck(valid(input,x));return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
     let order=seq(n).map(i=>i+1);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
     // Put a literal of an actual violated clause first so the chart
     // contains a current discrepancy. Others are source-independent.
     let f=bad[rnd(bad.length)];if(!f.length)break;let v=Math.abs(f[rnd(f.length)]),j=order.indexOf(v);B.pay(n+1);[order[0],order[j]]=[order[j],order[0]];
     let H=forestChart(C,order,B),q=forestMinimum(C,H,x,B);stats.charts++;stats.maxActive=Math.max(stats.maxActive,H.P.length);ck(q.E<=bad.length,'incumbent conditional upper');
     if(q.E<bad.length)stats.strict++;
     let old=bad.length;x=q.y;bad=energy(x);ck(bad.length===q.E);
     if(!bad.length){B.pay(V);ck(valid(input,x));return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
     if(q.E===old){let f=bad[rnd(bad.length)];if(!f.length)break;x^=bit(Math.abs(f[rnd(f.length)]));stats.escapes++;bad=energy(x)}
    }
   }
   return {status:'UNKNOWN',work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function forestCampaign(){
  let seed=4817,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,states=0,extensions=0,strict=0;
  for(let n=1;n<=7;n++)for(let t=0;t<30;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=forestIngress(n,F,B),order=seq(n).map(i=>i+1);
   for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
   let H=forestChart(C,order,B),mask=H.P.reduce((s,v)=>s|bit(v),0n);
   for(let x=0n;x<1n<<BigInt(n);x++){let q=forestMinimum(C,H,x,B),best=Infinity;
    for(let p=0;p<2**H.P.length;p++){let y=x&~mask;for(let i=0;i<H.P.length;i++)if(p>>i&1)y|=bit(H.P[i]);best=Math.min(best,F.filter(c=>!valid([c],y)).length);extensions++}
    ck(q.E===best&&((q.y^x)&~mask)===0n&&F.filter(c=>!valid([c],q.y)).length===best,'forest exact extension');strict+=Number(best<F.filter(c=>!valid([c],x)).length);states++
   }cases++
  }return {cases,states,extensions,strict}
 }


 // Conditional binary exit: pin a source-acquired deletion set, then
 // solve the *whole* remaining binary relation, including cyclic pieces.
 // A contradictory conditional slice is not an original refutation.
 function binaryCompletion(n,F,x,order,B,learn=false){
  let pin=new Uint8Array(n+1),rank=new Int32Array(n+1);for(let i=0;i<order.length;i++){B.pay();rank[order[i]]=i}
  let pinned=0;
  for(let c of F){
   B.pay(1+c.length);if(c.some(l=>pin[Math.abs(l)]&&Boolean(x&bit(Math.abs(l)))===(l>0)))continue;
   let u=c.filter(l=>!pin[Math.abs(l)]);
   while(u.length>2){
    let j=0;
    for(let i=1;i<u.length;i++){B.pay();let p=Boolean(x&bit(Math.abs(u[i])))===(u[i]>0),q=Boolean(x&bit(Math.abs(u[j])))===(u[j]>0);if(Number(p)>Number(q)||p===q&&rank[Math.abs(u[i])]<rank[Math.abs(u[j])])j=i}
    let l=u[j];pin[Math.abs(l)]=1;pinned++;B.pay(1+u.length);
    if(Boolean(x&bit(Math.abs(l)))===(l>0))break;u.splice(j,1)
   }
  }
  let G=[],orig=[];
  for(let j=0;j<F.length;j++){let c=F[j];B.pay(1+c.length);if(c.some(l=>pin[Math.abs(l)]&&Boolean(x&bit(Math.abs(l)))===(l>0)))continue;let t=c.filter(l=>!pin[Math.abs(l)]);ck(t.length<=2,'conditional binary');G.push(t);orig.push(j)}
  // Compact original active variables: SCC need not allocate a row for
  // variables that disappeared from the conditioned relation.
  let ids=[],idx=new Map();for(let c of G)for(let l of c){B.pay();let v=Math.abs(l);if(!idx.has(v)){ids.push(v);idx.set(v,ids.length)}}
  let H=G.map(c=>c.map(l=>Math.sign(l)*idx.get(Math.abs(l))));B.pay(1+G.reduce((s,c)=>s+c.length,0));
  let I=implicationChart(ids.length,H,B);
  if(I.bad){let receipt=learn?binaryConflict(F,G,orig,I.conflict?ids[I.conflict-1]:0,B):null;return {y:null,pin,pinned,receipt}}
  ck(I.binary);let y=x;
  for(let j=0;j<ids.length;j++){B.pay(1+n);let v=ids[j];if(I.x&bit(j+1))y|=bit(v);else y&=~bit(v)}
  B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));ck(valid(F,y),'binary original reopening');
  return {y,pin,pinned}
 }

 // §49: turn a failed conditional binary exit into a reusable,
 // independently checked consequence of the original relation.
 // Prior art: learning-sensitive backdoors (Dilkina/Gomes/Sabharwal)
 // and CDCL/SLS cooperation. No claim of universal short learning.
 function binaryConflict(F,G,orig,v,B){
  if(!v){let j=G.findIndex(c=>{B.pay();return !c.length});ck(j>=0);return {empty:orig[j],clause:[...F[orig[j]]]}}
  let A=new Map();
  for(let i=0;i<G.length;i++){let c=G[i];B.pay(1+c.length);ck(c.length>=1&&c.length<=2);let p=c[0],q=c.at(-1);
   for(let [u,w] of [[-p,q],[-q,p]]){B.pay();if(!A.has(u))A.set(u,[]);A.get(u).push({u,w,j:orig[i]})}}
  function path(s,t){
   let Q=[s],prev=new Map([[s,null]]);
   for(let k=0;k<Q.length&&!prev.has(t);k++)for(let e of A.get(Q[k])??[]){B.pay();if(!prev.has(e.w)){prev.set(e.w,e);Q.push(e.w)}}
   ck(prev.has(t),'actual contradictory SCC path');let E=[];for(let z=t;z!==s;){B.pay();let e=prev.get(z);E.push(e);z=e.u}return E.reverse()
  }
  let paths=[path(v,-v),path(-v,v)],L=new Set();
  for(let P of paths)for(let e of P)for(let l of F[e.j]){B.pay();if(l!==-e.u&&l!==e.w)L.add(l)}
  B.pay(1+L.size*L.size);return {v,paths,clause:norm([...L])}
 }
 function verifyBinaryConflict(n,F,P,B){
  if(!P||!Array.isArray(P.clause))return false;
  let C=P.clause,S=new Set(C),used=new Set();
  B.pay(1+C.length);if(S.size!==C.length||C.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>n||S.has(-l)))return false;
  function clause(j){return Number.isSafeInteger(j)&&j>=0&&j<F.length?F[j]:null}
  if('empty' in P){let c=clause(P.empty);if(!c)return false;B.pay(1+c.length);return c.every(l=>S.has(l))}
  if(!Number.isSafeInteger(P.v)||P.v<1||P.v>n||!Array.isArray(P.paths)||P.paths.length!==2)return false;
  for(let k=0;k<2;k++){
   let s=k?-P.v:P.v,t=-s,E=P.paths[k];if(!Array.isArray(E)||!E.length||E.length>2*n)return false;
   for(let e of E){B.pay();if(!e||e.u!==s||!Number.isSafeInteger(e.w)||!e.w||Math.abs(e.w)>n)return false;let c=clause(e.j);if(!c)return false;
    B.pay(1+c.length);if(!c.includes(-e.u)||!c.includes(e.w))return false;
    for(let l of c)if(l!==-e.u&&l!==e.w){if(!S.has(l))return false;used.add(l)}s=e.w
   }if(s!==t)return false
  }
  return used.size===S.size
 }

 // §54: a checked opposing-path conflict removes its entire forbidden
 // cylinder, not merely the observed incumbent. Keep every first-true
 // child as disjoint original-coordinate pin prefixes. No feasibility
 // oracle or inference from a refused producer.
 function conflictCylinder(n,F,P,pins,B){
  if(!verifyBinaryConflict(n,F,P,B))return null;
  let A=new Map();
  for(let l of pins){B.pay();if(!Number.isSafeInteger(l)||!l||Math.abs(l)>n||A.has(Math.abs(l)))return null;A.set(Math.abs(l),l)}
  let free=[];
  for(let l of P.clause){B.pay();let t=A.get(Math.abs(l));if(t===l)return {children:[pins.slice()],removed:0n,free:0};if(t===undefined)free.push(l)}
  // Charge original coordinate masks and all materialized prefix cells.
  let d=n-A.size,k=free.length;B.pay(1+n);
  let removed=1n<<BigInt(d-k),children=[],prefix=pins.slice();
  for(let l of free){B.pay(2+prefix.length);children.push(prefix.concat([l]));prefix.push(-l)}
  return {children,removed,free:k}
 }
 function cylinderCampaign(){
  let seed=54369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,points=0,models=0,removed=0n,children=0,refused=0,nontrivial=0;
  for(let n=1;n<=7;n++)for(let t=0;t<32;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=forestIngress(n,F,B);
   for(let a=0n;a<1n<<BigInt(n);a++){
    let q=binaryCompletion(n,C.F,a,seq(n).map(i=>i+1),B,true);if(q.y!==null)continue;
    let pins=[];for(let i=1;i<=n;i++)if(rnd(3)===0)pins.push(a&bit(i)?i:-i);
    let z=conflictCylinder(n,C.F,q.receipt,pins,B);ck(z);let count=0n,holds=(p,x)=>p.every(l=>valid([[l]],x));
    for(let x=0n;x<1n<<BigInt(n);x++){
     let active=holds(pins,x),passes=valid([q.receipt.clause],x),hits=z.children.filter(p=>holds(p,x)).length;
     ck(hits===Number(active&&passes),'disjoint exact original cylinder refinement');
     if(active&&!passes)count++;
     if(active&&valid(F,x)){ck(hits===1);models++}points++
    }
    ck(count===z.removed);cases++;children+=z.children.length;removed+=count;nontrivial+=Number(z.free>1);
    if(q.receipt.paths){let bad={...q.receipt,paths:[[],q.receipt.paths[1]]};ck(conflictCylinder(n,C.F,bad,pins,B)===null);refused++}
   }
  }
  return {cases,points,models,children,removed:String(removed),nontrivial,refused}
 }


 // §55: collective density-or-width descent. A maximal disjoint
 // literal-support packing gives an exact rational upper bound on
 // model density. If this is not below the target, enumerate its
 // small hitting set; every remaining clause drops at least one
 // literal. Original pinned coordinates are retained and reopened.
 // Classical dense bounded-width CNF search; no general SAT claim.
 function densityAcquire(n,input,cap,denominator=null,initial=0n){
  let B=new Work(cap),stats={nodes:0,packingCuts:0,binary:0,maxCover:0,branches:0,depth:0},cuts=[];
  try{
   let F=source(n,input,B).filter(c=>{B.pay(1+c.length*c.length);return !c.some(l=>c.includes(-l))});
   let D=denominator===null?BigInt(1+n+F.reduce((a,c)=>a+1+c.length,0)):BigInt(denominator);
   ck(D>=1n,'density target');
   const V=1+n+input.reduce((a,c)=>a+1+c.length,0),width=a=>a.toString(2).length;
   function go(G,pins,x,depth){
    B.pay();stats.nodes++;stats.depth=Math.max(stats.depth,depth);
    if(!G.length)return x;
    if(G.some(c=>{B.pay();return !c.length}))return null;
    let k=0;for(let c of G){B.pay();k=Math.max(k,c.length)}
    if(k<=2){
     stats.binary++;let q=implicationChart(n,G,B);if(q.bad)return null;
     return (q.x&~pins)|(x&pins)
    }
    let U=new Set(),a=1n,b=1n;
    // Shorter clauses first increase the certified excluded fraction.
    B.pay(1+G.length*Math.ceil(Math.log2(G.length+1)));
    let order=[...G].sort((p,q)=>p.length-q.length);
    for(let c of order){
     B.pay(1+c.length);if(c.some(l=>U.has(Math.abs(l))))continue;
     let z=1n<<BigInt(c.length);B.pay(1+width(a)+width(b)+width(D)+c.length);
     a*=z-1n;b*=z;for(let l of c)U.add(Math.abs(l));
     if(a*D<b){
      stats.packingCuts++;if(cuts.length<32)cuts.push({depth,covered:U.size,upperNum:String(a),upperDen:String(b),targetDen:String(D)});
      return null
     }
    }
    let ids=[...U],mask=ids.reduce((p,i)=>p|bit(i),0n),N=1n<<BigInt(ids.length);
    B.pay(1+n+ids.length*(n+1));stats.maxCover=Math.max(stats.maxCover,ids.length);
    ck(!(mask&pins),'fresh original cover');
    for(let z=0n;z<N;z++){
     B.pay(1+n+ids.length*(n+1));stats.branches++;
     let y=x&~mask;for(let j=0;j<ids.length;j++)if(Boolean(z&(1n<<BigInt(j)))!==Boolean(initial&bit(ids[j])))y|=bit(ids[j]);
     let H=[];
     for(let c of G){
      B.pay(1+c.length*(n+1));let hit=false,t=[];
      for(let l of c){let p=bit(Math.abs(l));if(mask&p){if(Boolean(y&p)===(l>0)){hit=true;break}}else t.push(l)}
      if(!hit){ck(t.length<c.length,'maximal packing hits every clause');H.push(t)}
     }
     let v=go(H,pins|mask,y,depth+1);if(v!==null)return v
    }
    return null
   }
   let y=go(F,0n,0n,0);
   if(y!==null){B.pay(V);ck(valid(input,y),'density original witness');return {status:'WITNESS',witness:String(y),work:cap-B.left,stats,cuts}}
   return {status:'UNKNOWN',reason:'density-bounded search exhausted',work:cap-B.left,stats,cuts};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',reason:'budget',work:cap-B.left,stats,cuts};throw e}
 }

 // §56: relative-density bypass for actual affine forbidden flats.
 // A direct sum of normal spaces gives independent events, even when
 // every flat uses the same original coordinate support.
 function affineDensityKernel(n,H,B,D,stats){
  let K=flatKernel(n,B);
  function go(G,depth){
   B.pay();stats.nodes++;stats.depth=Math.max(stats.depth,depth);
   if(!G.length)return 0n;
   if(G.some(R=>{B.pay();return !R.length}))return null;
   let k=Math.max(...G.map(R=>R.length));B.pay(G.length);
   if(k===1){
    let A=basis(n,G.map(R=>[R[0][0],1^R[0][1]]),B);
    return A.bad===null?A.model():null
   }
   let L=[],num=1n,den=1n;
   B.pay(1+G.length*Math.ceil(Math.log2(G.length+1)));
   for(let R of [...G].sort((a,b)=>a.length-b.length)){
    let T=L.concat(R.map(([a])=>[a,0])),A=basis(n,T,B);
    if(A.rank!==T.length)continue;
    L=T;let p=1n<<BigInt(R.length);
    B.pay(1+num.toString(2).length+den.toString(2).length+D.toString(2).length+R.length);
    num*=p-1n;den*=p;
    if(num*D<den){stats.cuts++;return null}
   }
   stats.maxRank=Math.max(stats.maxRank,L.length);
   // Each rejected normal space has nonzero intersection with
   // the accumulated span; selected ones are contained in it.
   let zero=basis(n,L,B);
   for(let R of G){let J=K.canon(R.map(([a,b])=>zero.reduce(a,b)));
    ck(J===null||J.length<R.length,'maximal direct-sum rank drop')}
   let count=1n<<BigInt(L.length);
   for(let v=0n;v<count;v++){
    B.pay(1+L.length*(n+1));stats.branches++;
    let P=basis(n,L.map(([a],i)=>[a,Number(Boolean(v&bit(i+1)))]),B);
    ck(P.bad===null&&P.rank===L.length,'all cover values inhabited');
    let J=[];
    for(let R of G){B.pay(1+R.length);let T=K.canon(R.map(([a,b])=>P.reduce(a,b)));
     if(T!==null){ck(T.length<R.length);J.push(T)}}
    let y=go(J,depth+1);
    if(y!==null){
     let x=0n;for(let i=1;i<=n;i++){B.pay(n+1);let [a,b]=P.reduce(bit(i),0);if(par(a&y)^b)x|=bit(i)}
     ck(K.accepts(G,x),'affine density reopen');return x
    }
   }
   return null
  }
  return go(H,0)
 }
 function affineDensityAcquire(n,input,cap,denominator=null,components=false){
  let B=new Work(cap),stats={nodes:0,depth:0,maxRank:0,cuts:0,branches:0,sourceRank:0};
  try{
   let F=source(n,input,B),I=implicationChart(n,F,B);
   if(I.bad)return {status:'UNKNOWN',work:cap-B.left,stats};
   let A=basis(n,extract(F,B).map(row).concat(I.rows),B),K=flatKernel(n,B);
   if(A.bad!==null)return {status:'UNKNOWN',work:cap-B.left,stats};
   stats.sourceRank=A.rank;
   let H=F.map(c=>K.canon(c.map(l=>A.reduce(bit(Math.abs(l)),Number(l<0))))).filter(R=>R!==null);
   let D=denominator===null?BigInt(1+n+F.reduce((a,c)=>a+1+c.length,0)):BigInt(denominator);
   ck(D>=1n);let y;
   if(components==='conditional')y=conditionalNormalKernel(n,H,B,D,stats);
   else if(components){
    let q=flatNormalProject(n,H,B,true,(d,F,C)=>affineDensityKernel(d,F,C,D,stats));
    stats.components=q.components;stats.normalRank=q.rank;
    if(q.empty||q.refused)return {status:'UNKNOWN',work:cap-B.left,stats};
    y=q.x
   }else y=affineDensityKernel(n,H,B,D,stats);
   if(y===null)return {status:'UNKNOWN',work:cap-B.left,stats};
   let x=0n;for(let i=1;i<=n;i++){B.pay(n+1);let [a,b]=A.reduce(bit(i),0);if(par(a&y)^b)x|=bit(i)}
   B.pay(1+n+input.reduce((a,c)=>a+1+c.length,0));ck(valid(input,x),'original affine density witness');
   return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function affineDensityCampaign(){
  let seed=56369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,points=0,promised=0,witnesses=0,cuts=0,branches=0,sourceCases=0,sourcePromises=0;
  for(let n=1;n<=8;n++)for(let t=0;t<48;t++){
   let B=new Work(100000000),K=flatKernel(n,B),H=seq(rnd(3*n+1)).map(()=>K.canon(seq(1+rnd(3)).map(()=>[BigInt(rnd(1<<n)),rnd(2)]))).filter(R=>R!==null),D=BigInt(1+rnd(16)),count=0;
   for(let x=0n;x<1n<<BigInt(n);x++){count+=Number(K.accepts(H,x));points++}
   let stats={nodes:0,depth:0,maxRank:0,cuts:0,branches:0},y=affineDensityKernel(n,H,B,D,stats);
   if(BigInt(count)*D>=1n<<BigInt(n)){promised++;ck(y!==null,'affine density promised')}
   if(y!==null){ck(K.accepts(H,y));witnesses++}
   cases++;cuts+=stats.cuts;branches+=stats.branches;
   let F=seq(rnd(4*n+1)).map(()=>seq(1+rnd(3)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),A=new Work(100000000),G=source(n,F,A),I=implicationChart(n,G,A);
   if(I.bad)continue;let R=basis(n,extract(G,A).map(row).concat(I.rows),A);if(R.bad!==null)continue;
   let cnt=0,ambient=0;for(let x=0n;x<1n<<BigInt(n);x++){
    let ok=seq(n).every(j=>{let [a,b]=R.reduce(bit(j+1),0);return (par(a&x)^b)===Number(Boolean(x&bit(j+1)))});
    if(ok){ambient++;cnt+=Number(valid(F,x))}else ck(!valid(F,x),'extracted chart retains models')
   }
   ck(ambient===2**(n-R.rank));let q=affineDensityAcquire(n,F,100000000,D);sourceCases++;
   if(BigInt(cnt)*D>=BigInt(ambient)){sourcePromises++;ck(q.status==='WITNESS','relative source density promised')}
   if(q.status==='WITNESS')ck(valid(F,BigInt(q.witness)));
  }
  // Sparse original ambient, dense relative affine carrier: z_i=x_i XOR x_(i+1)
  let lifts=[];
  for(let k of [4,8,16,32,64]){
   let n=2*k,F=[];for(let i=1;i<=k;i++)F.push(...clauses([i,i%k+1,k+i],0));
   F.push([1,2,3]);let q=affineDensityAcquire(n,F,20000000,2);
   ck(q.status==='WITNESS'&&q.stats.sourceRank===k);lifts.push({n,rank:k,relativeDensity:'7/8',ambientDensity:'7/2^'+(k+3),work:q.work})
  }
  return {cases,points,promised,witnesses,cuts,branches,sourceCases,sourcePromises,lifts}
 }


 function componentDensityCampaign(){
  let rows=[];
  // AND graphs are nonaffine: four affinely independent points in F2^3.
  // The full product has no linear relation and density 2^-k, but its
  // normal components have density 1/2 each.
  for(let k of [1,4,8,16,32,64]){
   let n=3*k,F=[];for(let i=0;i<k;i++){let a=3*i+1,b=a+1,c=a+2;F.push([-a,-b,c],[a,-c],[b,-c])}
   let B=new Work(100000000),G=source(n,F,B),I=implicationChart(n,G,B),A=basis(n,extract(G,B).map(row).concat(I.rows),B);
   ck(A.rank===0,'no extracted affine rank on AND graph');
   let local=affineDensityAcquire(n,F,20000000,2,true);
   ck(local.status==='WITNESS'&&local.stats.components===k,'component product recovery');
   let global=affineDensityAcquire(n,F,20000000,2,false);
   // For k>=4, there is a packing of independent rank-2 events
   // whose bound is below 1/2; lack of a global promise is not UNSAT.
   rows.push({n,k,density:'1/2^'+k,components:local.stats.components,localWork:local.work,globalStatus:global.status,globalWork:global.work})
  }
  return rows
 }


 // §57: reuse the Rado exchange/deficient-core geometry from
 // check_pnp_normal_transversal.py. Representatives are original rows;
 // the whole support need not be materialized. An exhausted core
 // consumer refuses, never certifies global emptiness.
 function normalTransversal(n,H,B){
  const chosen=new Map();
  for(;;){
   const ids=[...chosen.keys()].sort((a,b)=>a-b),E=basis(n,ids.map(j=>[chosen.get(j)[0],0]),B);
   ck(E.rank===ids.length,'independent transversal');
   const prev=new Map(),Q=[];
   for(let j=0;j<H.length;j++){B.pay();if(!chosen.has(j)){prev.set(j,null);Q.push(j)}}
   let terminal=null;
   for(let h=0;h<Q.length&&!terminal;h++){
    let j=Q[h];
    for(let row of H[j]){
     B.pay();let q=E.query(row[0]);
     if(q===null){terminal=[j,row];break}
     let mask=q[1];while(mask){B.pay(ids.length+1);let t=mask&-mask,i=ids[t.toString(2).length-1];mask^=t;
      if(!prev.has(i)){prev.set(i,[j,row]);Q.push(i)}}
    }
   }
   if(!terminal){
    let R=new Set(prev.keys()),U=basis(n,[...R].flatMap(j=>H[j].map(([a])=>[a,0])),B);
    ck(R.size-U.rank===H.length-chosen.size,'maximal deficient core');
    ck([...R].filter(j=>chosen.has(j)).length===U.rank,'core normal span saturated');
    return {chosen,R,rank:U.rank}
   }
   let [j,row]=terminal;
   for(;;){B.pay();chosen.set(j,row);let p=prev.get(j);if(p===null)break;[j,row]=p}
  }
 }

 // Independent sufficient receipt for optimum partial transversal
 // and sound deficient-core reopening. No exchange trace is trusted.
 function verifyNormalTransversal(n,H,T,B){
  if(!T||!(T.chosen instanceof Map)||!(T.R instanceof Set))return false;
  let A=[],U=[],S=0;
  for(let j of T.R){B.pay();if(!Number.isSafeInteger(j)||j<0||j>=H.length)return false;
   for(let [a] of H[j]){B.pay(n+1);U.push([a,0])}}
  for(let [j,row] of T.chosen){B.pay();
   if(!Number.isSafeInteger(j)||j<0||j>=H.length||!Array.isArray(row)||row.length!==2||typeof row[0]!=='bigint'||!row[0])return false;
   if(!H[j].some(([a,b])=>{B.pay(n+1);return a===row[0]&&b===row[1]}))return false;
   A.push([row[0],0]);S+=Number(T.R.has(j))
  }
  for(let j=0;j<H.length;j++){B.pay();if(!T.R.has(j)&&!T.chosen.has(j))return false}
  let E=basis(n,A,B),V=basis(n,U,B);
  return E.rank===A.length&&V.rank===S&&V.rank===T.rank&&T.R.size-V.rank===H.length-A.length
 }

 function transversalReopen(n,H,T,x,B){
  let K=flatKernel(n,B),R=[...T.R],P=[];
  for(let j of R)for(let [a] of H[j]){B.pay(n+1);P.push([a,par(a&x)])}
  for(let j=0;j<H.length;j++){B.pay();if(!T.R.has(j)){let [a,b]=T.chosen.get(j);P.push([a,1^b])}}
  let A=basis(n,P,B);ck(A.bad===null,'independent outside representatives');let y=A.model();
  ck(K.accepts(H,y),'transversal original reopen');return y
 }
 function transversalKernel(n,H,B,consume,stats){
  const K=flatKernel(n,B);H=K.clean(H);
  if(H.some(R=>!R.length))return null;
  let T=normalTransversal(n,H,B);
  ck(verifyNormalTransversal(n,H,T,B),'independent transversal receipt');
  let core=[...T.R].map(j=>H[j]);
  stats.transversalCalls=(stats.transversalCalls||0)+1;
  stats.transversalRank=(stats.transversalRank||0)+T.chosen.size;
  stats.removedFlats=(stats.removedFlats||0)+H.length-core.length;
  stats.maxCore=Math.max(stats.maxCore||0,core.length);
  let x=core.length?consume(n,core,B):0n;
  if(x===null)return null;
  ck(K.accepts(core,x),'core receiver witness');
  return transversalReopen(n,H,T,x,B)
 }
 // Condition on a selected intrinsic normal coordinate. Candidate
 // ordering is only a heuristic; both values are tried. The separator
 // branch is exact even when density refuses. No failed arm is UNSAT.
 function conditionalNormalKernel(n,H,B,D,stats,depth=0){
  const K=flatKernel(n,B);
  return transversalKernel(n,H,B,(d,G,C)=>{
   let z=flatNormalProject(d,G,C,true,(rank,F,E,ids)=>{
    if(!F.length)return 0n;
    if(depth>=3||ids.length<=3)return affineDensityKernel(rank,F,E,D,stats);
    let degree=new Map(ids.map(i=>[i,0]));
    for(let R of F){let mask=0n;for(let [a] of R){E.pay(rank+1);mask|=a}
     for(let i of ids){E.pay();if(mask&bit(i))degree.set(i,degree.get(i)+1)}}
    let v=ids[0];for(let i of ids){E.pay();if(degree.get(i)>degree.get(v))v=i}
    stats.separatorTrials=(stats.separatorTrials||0)+1;
    let J=flatKernel(rank,E);
    for(let b of [0,1]){
     let P=basis(rank,[[bit(v),b]],E),R=F.map(R=>J.canon(R.map(([a,c])=>P.reduce(a,c)))).filter(R=>R!==null);
     if(R.some(R=>!R.length))continue;
     let y=conditionalNormalKernel(rank,R,E,D,stats,depth+1);
     if(y!==null){let x=(y&~bit(v))|(b?bit(v):0n);ck(J.accepts(F,x),'conditional normal reopen');return x}
    }
    return null
   });
   return z.empty||z.refused?null:z.x
  },stats)
 }
 function transversalCampaign(){
  let seed=57369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,subsets=0,reopens=0,witnesses=0,removed=0,deficient=0,conditional=0,rejected=0;
  for(let n=1;n<=7;n++)for(let t=0;t<64;t++){
   let B=new Work(100000000),K=flatKernel(n,B),H=seq(rnd(9)).map(()=>K.canon(seq(1+rnd(3)).map(()=>[BigInt(rnd(1<<n)),rnd(2)]))).filter(R=>R!==null);
   let T=normalTransversal(n,H,B),max=0;
   ck(verifyNormalTransversal(n,H,T,B),'independent control receipt');
   ck(!verifyNormalTransversal(n,H,{...T,rank:T.rank+1},B),'bad rank');rejected++;
   ck(!verifyNormalTransversal(n,H,{...T,R:new Set([...T.R,H.length])},B),'bad index');rejected++;
   if(T.chosen.size){let bad=new Map(T.chosen),j=[...bad.keys()][0];bad.set(j,[0n,0]);
     ck(!verifyNormalTransversal(n,H,{...T,chosen:bad},B),'bad representative');rejected++}
   for(let mask=0;mask<(1<<H.length);mask++){
    let J=H.filter((_,i)=>mask>>i&1),U=basis(n,J.flatMap(R=>R.map(([a])=>[a,0])),B);max=Math.max(max,J.length-U.rank);subsets++
   }
   ck(max===H.length-T.chosen.size,'exhaustive Rado deficiency');
   let R=[...T.R].map(j=>H[j]),count=0;
   for(let x=0n;x<1n<<BigInt(n);x++){
    if(K.accepts(R,x)){let y=transversalReopen(n,H,T,x,B);
     for(let S of R)for(let [a] of S)ck(par(a&x)===par(a&y),'core observation unchanged');reopens++}
    count+=Number(K.accepts(H,x))
   }
   let st={nodes:0,depth:0,maxRank:0,cuts:0,branches:0};
   let x=conditionalNormalKernel(n,H,B,16n,st);
   if(x!==null){ck(K.accepts(H,x));witnesses++}
   if(count*16>=2**n){ck(x!==null,'small conditional promised');conditional++}
   cases++;removed+=H.length-T.R.size;deficient+=Number(T.R.size>0);
  }
  let stars=[];
  for(let k of [4,8,16,32]){
   let n=2*k+1,F=[];
   for(let j=0;j<k;j++){let x=2*j+2,z=x+1;F.push([-1,-x,z],[1,-z],[x,-z])}
   let local=affineDensityAcquire(n,F,20000000,2,'conditional');
   ck(local.status==='WITNESS','connected AND star');
   let global=affineDensityAcquire(n,F,20000000,2,true);
   stars.push({n,k,density:'1/2^'+k,local:local.work,global:global.status,stats:local.stats})
  }
  return {cases,subsets,reopens,witnesses,removed,deficient,conditional,rejected,stars}
 }

 function densityCampaign(){
  let seed=55369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,promised=0,witnesses=0,negative=0,points=0,cuts=0,branches=0,maxCover=0;
  for(let n=1;n<=8;n++)for(let t=0;t<80;t++){
   let F=seq(rnd(5*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),D=1+rnd(16),count=0;
   for(let x=0n;x<1n<<BigInt(n);x++){count+=Number(valid(F,x));points++}
   let q=densityAcquire(n,F,100000000,D);ck(q.reason!=='budget','small control budget');
   if(BigInt(count)*BigInt(D)>=1n<<BigInt(n)){promised++;ck(q.status==='WITNESS','density promise total')}
   if(q.status==='WITNESS'){ck(valid(F,BigInt(q.witness)));witnesses++}else if(!count)negative++;
   cases++;cuts+=q.stats.packingCuts;branches+=q.stats.branches;maxCover=Math.max(maxCover,q.stats.maxCover);
  }
  // Original lifted OR graph: all but one retained point is valid.
  // A unit output constraint removes only one of 2^k graph points.
  let reverse=[];
  for(let k=1;k<=12;k++){
   let F=[[-1,k+1],[1,-(k+1)]];
   for(let i=2;i<=k;i++){let a=k+i-1,b=i,c=k+i;F.push([-a,c],[-b,c],[a,b,-c])}
   let live=0,good=0;
   for(let x=0n;x<1n<<BigInt(k);x++){
    let y=x,run=false;
    for(let i=1;i<=k;i++){run||=Boolean(x&bit(i));if(run)y|=bit(k+i)}
    ck(valid(F,y),'literal OR graph lift');live++;good+=Number(valid([[2*k]],y))
   }
   ck(live===2**k&&good===live-1);reverse.push({k,sourceClauses:F.length+1,live,models:good,removable:1});
  }
  return {cases,promised,witnesses,negative,points,cuts,branches,maxCover,reverse}
 }

 function switchingCampaign(){
  let seed=4917,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),cases=0,conflicts=0,nontrivial=0,models=0,invalid=0;
  for(let n=1;n<=6;n++)for(let t=0;t<40;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=forestIngress(n,F,B),order=seq(n).map(i=>i+1);
   for(let x=0n;x<1n<<BigInt(n);x++){
    let q=binaryCompletion(n,C.F,x,order,B,true);cases++;
    if(q.y!==null){ck(valid(F,q.y));continue}
    let P=q.receipt;ck(verifyBinaryConflict(n,C.F,P,B)&&!valid([P.clause],x),'failed slice consequence');conflicts++;nontrivial+=Number(P.clause.length>0);
    for(let y=0n;y<1n<<BigInt(n);y++)if(valid(F,y)){ck(valid([P.clause],y),'original model preserved');models++}
    if(P.paths){let R={...P,paths:[P.paths[0].slice(1),P.paths[1]]};ck(!verifyBinaryConflict(n,C.F,R,B),'truncated path refused');invalid++}
   }
  }
  return {cases,conflicts,nontrivial,models,invalid}
 }

 function binaryDemandWalk(n,input,cap){
  // Preserve the successful prior deterministic demand arm unchanged
  // at a separately declared allocation; this arm is an alternate mode.
  let B=new Work(cap),stats={tries:0,minPinned:null,best:null};
  try{
   let C=forestIngress(n,input,B),F=C.F,seed=48093,V=1+n+input.reduce((s,c)=>s+1+c.length,0);
   for(let c of F)for(let l of c){B.pay();seed=(Math.imul(seed^l,1664525)+1013904223)>>>0}
   function rnd(k){B.pay();return Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*k)}
   let x=0n;
   for(let t=0;t<16*(n+F.length+1);t++){
    B.pay(V);let bad=F.filter(c=>!valid([c],x));stats.best=Math.min(stats.best??bad.length,bad.length);
    if(!bad.length){B.pay(V);ck(valid(input,x));return {status:'WITNESS',witness:String(x),work:cap-B.left,stats}}
    let order=seq(n).map(i=>i+1);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
    let q=binaryCompletion(n,F,x,order,B);stats.tries++;stats.minPinned=Math.min(stats.minPinned??q.pinned,q.pinned);
    if(q.y!==null){B.pay(V);ck(valid(input,q.y));return {status:'WITNESS',witness:String(q.y),work:cap-B.left,stats}}
    // Repair the original violated clause, preferring a pinned variable
    // when one exists. Nonmonotonic; no progress claim.
    let f=bad[rnd(bad.length)],p=f.filter(l=>q.pin[Math.abs(l)]);B.pay(1+f.length);if(!f.length)break;
    if(p.length&&rnd(4)!==0)f=p;x^=bit(Math.abs(f[rnd(f.length)]));
    if(t%Math.max(1,n)===n-1&&rnd(4)===0){x=0n;for(let i=1;i<=n;i++){B.pay();if(rnd(2))x|=bit(i)}}
   }return {status:'UNKNOWN',work:cap-B.left,stats}
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats};throw e}
 }
 function completionTrap(n){
  ck(n>=2);let F=[[1]];for(let i=1;i<n;i++)for(let r=0;r<2;r++)F.push([-i,i+1],[i,-(i+1)]);return F
 }
 function binaryCompletionCampaign(){
  let seed=4819,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n),checks=0,extensions=0,trap=0,charts=0;
  for(let n=1;n<=6;n++)for(let t=0;t<24;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=forestIngress(n,F,B),order=seq(n).map(i=>i+1);
   for(let x=0n;x<1n<<BigInt(n);x++){let q=binaryCompletion(n,C.F,x,order,B),mask=0n;for(let i=1;i<=n;i++)if(q.pin[i])mask|=bit(i);
    let possible=false;for(let y=0n;y<1n<<BigInt(n);y++)if(((x^y)&mask)===0n){extensions++;if(valid(F,y))possible=true}
    ck(possible===(q.y!==null),'binary slice completeness');if(possible)ck(((q.y^x)&mask)===0n&&valid(F,q.y));checks++
   }
  }
  // Every proper nonzero flip from zero costs at least two equality
  // violations; all-zero has defect one. The whole binary SCC bypass
  // solves it, and no induced incidence forest can contain all vars.
  for(let n=2;n<=10;n++){
   let F=completionTrap(n),B=new Work(100000000),C=forestIngress(n,F,B),all=(1n<<BigInt(n))-1n;
   for(let x=1n;x<all;x++){ck(F.filter(c=>!valid([c],x)).length>=2);trap++}
   for(let t=0;t<12;t++){let order=seq(n).map(i=>i+1);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
    let H=forestChart(C,order,B),q=forestMinimum(C,H,0n,B);ck(H.P.length<n&&q.y===0n&&q.E===1,'strict forest trap');charts++
   }
   let q=binaryCompletion(n,C.F,0n,seq(n).map(i=>i+1),B);ck(q.y===all&&q.pinned===0,'whole cyclic binary exit')
  }
  return {checks,extensions,trap,charts}
 }


 // Actual shared original-incumbent / learned-consequence controller.
 // Each operator receives the same source language, augmented only
 // by independently verified consequences. Logical work is additive.

 // Reverse: fixed boundary conflict can have arbitrarily wide
 // minimum support even when the lifted source is literal 3-CNF
 // and the conditioned relation is binary. Functional auxiliary
 // retention is a bypass; no lower bound on arbitrary learning.
 function wideBoundarySource(k){
  let F=[[-(k+1)]];for(let i=1;i<=k;i++){let p=k+i,q=k+i+1;F.push([-p,q],[-i,q],[p,i,-q])}F.push([2*k+1]);
  function extend(x){let y=x,b=false;for(let i=1;i<=k;i++){b=b||Boolean(x&bit(i));if(b)y|=bit(k+i+1)}return y}
  return {n:2*k+1,F,extend}
 }
 function wideBoundaryCampaign(){
  let cases=0,extensions=0,rows=[];
  for(let k=1;k<=64;k++){
   let Q=wideBoundarySource(k),B=new Work(100000000),G=[],orig=[];
   for(let j=0;j<Q.F.length;j++){let c=Q.F[j];B.pay(1+c.length);if(c.some(l=>l<0&&Math.abs(l)<=k))continue;G.push(c.filter(l=>Math.abs(l)>k));orig.push(j)}
   let I=implicationChart(Q.n,G,B);ck(I.bad&&I.conflict,'actual binary obstruction');
   let P=binaryConflict(Q.F,G,orig,I.conflict,B);ck(verifyBinaryConflict(Q.n,Q.F,P,B)&&key(P.clause)===key(seq(k).map(i=>i+1)),'full boundary necessary');
   for(let i=1;i<=k;i++){let y=Q.extend(bit(i));ck(valid(Q.F,y)&&!valid([P.clause.filter(l=>l!==i)],y),'each boundary literal indispensable');extensions++}
   if(k<=12)for(let x=0n;x<1n<<BigInt(k);x++){ck(valid(Q.F,Q.extend(x))===(x!==0n));cases++}
   if([4,8,16,32,64].includes(k))rows.push({k,variables:Q.n,clauses:Q.F.length,learned:P.clause.length,steps:P.paths.reduce((s,p)=>s+p.length,0),work:B.cap-B.left})
  }return {cases,extensions,rows}
 }


 // §50: guarded implication paths as balanced proof DAGs. Leaves name
 // actual prefix clauses; join nodes retain only backward node references.
 // Materialized short views may be fed to the existing demand/SCC owners.
 // The wide root is retained as provenance, not assumed bounded width.
 function factorConflict(P,B){
  if(!P.paths)return null;
  let nodes=[];
  function build(E,a,b){
   B.pay();
   if(b-a===1){nodes.push({...E[a]});return nodes.length-1}
   let m=a+Math.floor((b-a)/2),left=build(E,a,m),right=build(E,m,b);
   nodes.push({left,right});return nodes.length-1
  }
  let roots=P.paths.map(E=>build(E,0,E.length));
  return {nodes,roots};
 }
 // Independent replay: no SCC decision or producer-supplied guard trusted.
 // Prefix F is immutable during a replay. Forward/cyclic references refuse.
 function replayFactoredConflict(n,F,D,B){
  if(!D||!Array.isArray(D.nodes)||!Array.isArray(D.roots)||D.roots.length!==2)return null;
  let V=[],lit=l=>Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n;
  function index(j,i){return Number.isSafeInteger(j)&&j>=0&&j<i}
  for(let i=0;i<D.nodes.length;i++){
   B.pay();let a=D.nodes[i],u,w,g;if(!a||typeof a!=='object')return null;
   if('j' in a){
    if(!lit(a.u)||!lit(a.w)||!index(a.j,F.length)||'left' in a||'right' in a)return null;
    u=a.u;w=a.w;let c=F[a.j];B.pay(1+c.length);
    if(!c.includes(-u)||!c.includes(w))return null;
    g=c.filter(l=>l!==-u&&l!==w)
   }else{
    if(!index(a.left,i)||!index(a.right,i))return null;
    let p=V[a.left],q=V[a.right];if(p.w!==q.u)return null;
    u=p.u;w=q.w;B.pay(1+p.g.length+q.g.length);g=p.g.concat(q.g)
   }
   B.pay(1+g.length*g.length);g=norm(g);
   let clause=norm([-u,w,...g]);B.pay(1+clause.length*clause.length);
   V.push({u,w,g,clause})
  }
  let [a,b]=D.roots;if(!index(a,V.length)||!index(b,V.length))return null;
  let p=V[a],q=V[b];if(p.u!==-p.w||q.u!==p.w||q.w!==p.u)return null;
  B.pay(1+(p.g.length+q.g.length)**2);
  return {root:norm(p.g.concat(q.g)),views:V.map(v=>v.clause)}
 }
 // A ledger refers to the immutable normalized original source and
 // previously checked appended views, never a caller-supplied augmented F.
 function replayFactoredLedger(n,input,ledger,B){
  if(!Array.isArray(ledger))return null;
  let F=forestIngress(n,input,B).F;
  for(let entry of ledger){
   B.pay();if(!entry||!Array.isArray(entry.selected))return null;
   let v=replayFactoredConflict(n,F,entry.proof,B);if(!v)return null;
   let additions=[],used=new Set();
   for(let j of entry.selected){
    B.pay();if(!Number.isSafeInteger(j)||j < -1||j>=v.views.length||used.has(j))return null;
    used.add(j);let c=j===-1?v.root:v.views[j];B.pay(1+c.length);additions.push(c)
   }
   F=F.concat(additions)
  }return F
 }

 // §51: proof DAG replay in the original signed coordinate chart.
 // Store two bit planes per node; do not expand unselected clauses.
 // Pay n+1 per mask operation (conservative logical bit charge, not
 // a physical JS runtime bound). Source index checking stays independent.
 function replayFactoredCompact(n,F,D,B){
  if(!D||!Array.isArray(D.nodes)||!Array.isArray(D.roots)||D.roots.length!==2)return null;
  let V=[],lit=l=>Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n;
  const index=(j,i)=>Number.isSafeInteger(j)&&j>=0&&j<i,unit=n+1;
  function addLit(p,m,l){B.pay(unit);return l>0?[p|bit(l),m]:[p,m|bit(-l)]}
  function decode(p,m){let c=[];B.pay(unit);for(let i=1;i<=n;i++){B.pay(unit);let b=bit(i);if(m&b)c.push(-i);if(p&b)c.push(i)}B.pay(1+c.length*c.length);return norm(c)}
  for(let i=0;i<D.nodes.length;i++){
   B.pay();let a=D.nodes[i],u,w,p=0n,m=0n;if(!a||typeof a!=='object')return null;
   if('j' in a){
    if(!lit(a.u)||!lit(a.w)||!index(a.j,F.length)||'left' in a||'right' in a)return null;
    u=a.u;w=a.w;let c=F[a.j];B.pay(1+c.length);
    if(!c.includes(-u)||!c.includes(w))return null;
    for(let l of c){if(!lit(l))return null;if(l!==-u&&l!==w)[p,m]=addLit(p,m,l)}
   }else{
    if(!index(a.left,i)||!index(a.right,i))return null;
    let x=V[a.left],y=V[a.right];if(x.w!==y.u)return null;
    u=x.u;w=y.w;B.pay(2*unit);p=x.p|y.p;m=x.m|y.m
   }
   V.push({u,w,p,m})
  }
  let [a,b]=D.roots;if(!index(a,V.length)||!index(b,V.length))return null;
  let x=V[a],y=V[b];if(x.u!==-x.w||y.u!==x.w||y.w!==x.u)return null;
  B.pay(2*unit);let rootP=x.p|y.p,rootM=x.m|y.m;
  function view(j){
   if(j===-1)return decode(rootP,rootM);
   if(!index(j,V.length))return null;
   let {u,w,p,m}=V[j];[p,m]=addLit(p,m,-u);[p,m]=addLit(p,m,w);
   return decode(p,m)
  }
  return {size:V.length,view}
 }
 // Independent compact ledger consumer uses immutable source prefix;
 // only selected views cross the materialization boundary.
 function replayCompactLedger(n,input,ledger,B){
  if(!Array.isArray(ledger))return null;
  let F=forestIngress(n,input,B).F;
  for(let entry of ledger){
   B.pay();if(!entry||!Array.isArray(entry.selected))return null;
   let v=replayFactoredCompact(n,F,entry.proof,B);if(!v)return null;
   let used=new Set(),additions=[];
   for(let j of entry.selected){
    B.pay();if(!Number.isSafeInteger(j)||j< -1||j>=v.size||used.has(j))return null;
    used.add(j);let c=v.view(j);B.pay(1+c.length);additions.push(c)
   }
   B.pay(1+F.length+additions.length);F=F.concat(additions)
  }
  return F
 }
 function compactReplayCampaign(){
  let seed=51369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
  let cases=0,views=0,ledgers=0,tamper=0,rows=[];
  for(let n=1;n<=6;n++)for(let t=0;t<24;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=forestIngress(n,F,B);
   for(let x=0n;x<1n<<BigInt(n);x++){
    let q=binaryCompletion(n,C.F,x,seq(n).map(i=>i+1),B,true);if(q.y!==null||!q.receipt.paths)continue;
    let D=factorConflict(q.receipt,B),a=replayFactoredConflict(n,C.F,D,B),b=replayFactoredCompact(n,C.F,D,B);
    ck(a&&b&&key(a.root)===key(b.view(-1)));cases++;
    for(let j=0;j<b.size;j++){ck(key(a.views[j])===key(b.view(j)));views++}
    let L=[{proof:D,selected:[-1]}],old=replayFactoredLedger(n,F,L,B),fresh=replayCompactLedger(n,F,L,B);
    ck(old&&fresh&&JSON.stringify(old)===JSON.stringify(fresh));ledgers++;
    ck(!replayFactoredCompact(n,C.F,{...D,nodes:D.nodes.concat([{left:D.nodes.length,right:0}])},B));tamper++;
    ck(!replayCompactLedger(n,F,[{proof:D,selected:[-1,-1]}],B));tamper++
   }
  }
  for(let k of [4,16,32,64,128,256]){
   let Q=wideBoundarySource(k),B=new Work(100000000),G=[],orig=[];
   for(let j=0;j<Q.F.length;j++){let c=Q.F[j];if(c.some(l=>l<0&&Math.abs(l)<=k))continue;G.push(c.filter(l=>Math.abs(l)>k));orig.push(j)}
   let I=implicationChart(Q.n,G,B),D=factorConflict(binaryConflict(Q.F,G,orig,I.conflict,B),B);
   let A=new Work(100000000),C=new Work(100000000);
   let a=replayFactoredConflict(Q.n,Q.F,D,A),b=replayFactoredCompact(Q.n,Q.F,D,C);
   ck(a&&b&&key(a.root)===key(b.view(-1)));
   rows.push({k,nodes:D.nodes.length,oldLogical:A.cap-A.left,compactLogical:C.cap-C.left,decodedViews:1})
  }
  return {cases,views,ledgers,tamper,rows}
 }

 function factoredCampaign(){
  let seed=50369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*n);
  let cases=0,views=0,models=0,tamper=0,wide=[];
  for(let n=1;n<=6;n++)for(let t=0;t<32;t++){
   let F=seq(rnd(4*n+1)).map(()=>seq(1+rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new Work(100000000),C=forestIngress(n,F,B);
   for(let x=0n;x<1n<<BigInt(n);x++){
    let q=binaryCompletion(n,C.F,x,seq(n).map(i=>i+1),B,true);
    if(q.y!==null||!q.receipt.paths)continue;
    let P=q.receipt,D=factorConflict(P,B),v=replayFactoredConflict(n,C.F,D,B);
    ck(v&&key(v.root)===key(P.clause),'factored root exact');cases++;views+=v.views.length;
    let selected=v.views.map((_,j)=>j).concat([-1]),G=replayFactoredLedger(n,F,[{proof:D,selected}],B);ck(G);
    for(let y=0n;y<1n<<BigInt(n);y++){ck(valid(F,y)===valid(G,y),'factored original language');models++}
    let T={...D,nodes:D.nodes.concat([{left:D.nodes.length,right:0}])};
    ck(!replayFactoredConflict(n,C.F,T,B),'forward reference rejected');tamper++;
    let U={...D,roots:[D.roots[0],D.roots[0]]};ck(!replayFactoredConflict(n,C.F,U,B),'invalid opposing roots');tamper++;
   }
  }
  for(let k of [4,16,32,64,128]){
   let Q=wideBoundarySource(k),B=new Work(100000000),G=[],orig=[];
   for(let j=0;j<Q.F.length;j++){let c=Q.F[j];B.pay(1+c.length);if(c.some(l=>l<0&&Math.abs(l)<=k))continue;G.push(c.filter(l=>Math.abs(l)>k));orig.push(j)}
   let I=implicationChart(Q.n,G,B),P=binaryConflict(Q.F,G,orig,I.conflict,B),D=factorConflict(P,B),v=replayFactoredConflict(Q.n,Q.F,D,B);
   ck(v&&v.root.length===k);let narrow=v.views.filter((c,j)=>!('j' in D.nodes[j])&&c.length<=16&&!c.some(l=>c.includes(-l)));
   ck(narrow.length>0);for(let i=1;i<=k;i++)ck(valid(narrow,Q.extend(bit(i))),'wide narrow views preserve original extensions');
   wide.push({k,root:v.root.length,nodes:D.nodes.length,narrow:narrow.length,work:B.cap-B.left})
  }return {cases,views,models,tamper,wide}
 }


 // §50 reverse: a linear lifted source, exponentially many indispensable
 // projected clauses. Guard alternatives on each implication edge.
 function exponentialGuardSource(k){
  let F=[[2*k+1]],v=2*k+1;
  for(let i=1;i<=k;i++){F.push([-v,v+1,i],[-v,v+1,k+i]);v++}
  F.push([-v]);
  function extend(x){
   // y_i true until the first pair with both guards true, then false.
   let y=x,live=true;y|=bit(2*k+1);
   for(let i=1;i<=k;i++){live=live&&!(Boolean(x&bit(i))&&Boolean(x&bit(k+i)));if(live)y|=bit(2*k+i+1)}
   return y
  }
  return {n:3*k+1,F,extend}
 }
 function exponentialGuardCampaign(){
  let rows=[],pointChecks=0,privateChecks=0,roots=0;
  for(let k=1;k<=8;k++){
   let Q=exponentialGuardSource(k),B=new Work(100000000),clauses=[],proofs=[];
   for(let t=0;t<1<<k;t++){
    let G=[Q.F[0]],orig=[0],chosen=[];
    for(let i=1;i<=k;i++){let j=2*i-1+((t>>(i-1))&1);G.push(Q.F[j].slice(0,2));orig.push(j);chosen.push(((t>>(i-1))&1)?k+i:i)}
    G.push(Q.F.at(-1));orig.push(Q.F.length-1);
    let I=implicationChart(Q.n,G,B);ck(I.bad&&I.conflict,'selected guarded path contradiction');
    let P=binaryConflict(Q.F,G,orig,I.conflict,B),D=factorConflict(P,B),V=replayFactoredConflict(Q.n,Q.F,D,B);
    ck(V&&key(V.root)===key(chosen)&&verifyBinaryConflict(Q.n,Q.F,P,B),'each selected root exact');
    clauses.push(V.root);proofs.push(D.nodes.length);roots++;
   }
   ck(new Set(clauses.map(key)).size===1<<k,'distinct roots');
   for(let t=0;t<clauses.length;t++){
    // Exactly one false guard in each pair: falsifies exactly its root.
    let x=(1n<<BigInt(2*k))-1n;for(let l of clauses[t])x&=~bit(l);
    ck(!valid(Q.F,Q.extend(x)),'private forbidden assignment');
    for(let j=0;j<clauses.length;j++){ck(valid([clauses[j]],x)===(j!==t),'private root');privateChecks++}
   }
   if(k<=6)for(let x=0n;x<1n<<BigInt(2*k);x++){
    let projected=seq(k).some(i=>Boolean(x&bit(i+1))&&Boolean(x&bit(k+i+1)));
    ck(valid(Q.F,Q.extend(x))===projected&&valid(clauses,x)===projected,'projection exact');pointChecks++
   }
   rows.push({k,variables:Q.n,clauses:Q.F.length,roots:clauses.length,maxNodes:Math.max(...proofs),work:B.cap-B.left})
  }
  return {rows,pointChecks,privateChecks,roots}
 }

 function switchAcquire(n,input,cap,retain=true){
  let B=new Work(cap),stats={learned:0,rounds:0,forest:0,binary:0,best:null,arms:[]},proofLedger=[];
  const factored=retain==='factored'||retain==='factored-wide',wideOnly=retain==='factored-wide',proofResult=()=>factored?{proofLedger}:{};
  try{
   let C=forestIngress(n,input,B),F=C.F,known=new Set(F.map(key)),V=1+n+input.reduce((s,c)=>s+1+c.length,0),seed=490369,best=0n,x=0n;
   function rnd(k){B.pay();return Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296)*k)}
   function score(y){B.pay(V);return C.F.filter(c=>!valid([c],y)).length}
   function consider(y){let e=score(y);if(stats.best===null||e<stats.best){stats.best=e;best=y}return e}
   function hit(y,arm){B.pay(V);ck(valid(input,y),'switch original witness');return {status:'WITNESS',witness:String(y),work:cap-B.left,stats,arm,...proofResult()}}
   function demand(budget,initial){
    let q=demandWalk(n,F,budget,{transfer:true,initial:String(initial)});B.pay(q.work);stats.arms.push({kind:'demand',work:q.work,status:q.status});
    if(q.status==='WITNESS')return {hit:BigInt(q.witness)};
    if(q.incumbent!==null&&q.incumbent!==undefined){let y=BigInt(q.incumbent);consider(y);x=y}return {};
   }
   consider(x);let q=demand(Math.floor(B.left*3/5),x);if(q.hit!==undefined)return hit(q.hit,'demand');
   for(let k=0;k<12&&B.left>1000;k++){
    B.pay();stats.rounds++;
    let order=seq(n).map(i=>i+1);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
    // Alternate the current augmented incumbent and original best.
    if(k%2===0)x=best;
    let z=binaryCompletion(n,F,x,order,B,true);stats.binary++;
    if(z.y!==null)return hit(z.y,'binary');
    let P=z.receipt;ck(verifyBinaryConflict(n,F,P,B)&&!valid([P.clause],x),'switch conflict replay');
    let sig=key(P.clause);B.pay(1+P.clause.length);
    if(!P.clause.length)return {status:'UNKNOWN',work:cap-B.left,stats,...proofResult()}; // witness-only mode
    if(factored&&P.paths){
     let proof=factorConflict(P,B),v=replayFactoredConflict(n,F,proof,B);ck(v&&key(v.root)===sig,'factored root replay');
     let selected=[],additions=[],staged=new Set();
     // Root first if narrow; all internal narrow non-tautological views.
     for(let j of [-1,...v.views.map((_,i)=>i)]){
      B.pay();if(j>=0&&('j' in proof.nodes[j]||wideOnly&&v.root.length<=16))continue;
      let c=j===-1?v.root:v.views[j];B.pay(1+c.length*c.length);let h=key(c);
      if(!c.length||c.length>16||c.some(l=>c.includes(-l))||known.has(h)||staged.has(h))continue;
      staged.add(h);selected.push(j);additions.push(c)
     }
     // Commit only after the entire batch was paid and replayed.
     B.pay(1+F.length+additions.length);
     F=F.concat(additions);for(let h of staged)known.add(h);
     proofLedger.push({proof,selected});stats.learned+=additions.length;
     stats.factored=(stats.factored??0)+1;stats.wideRoots=(stats.wideRoots??0)+Number(v.root.length>16)
    }else if(!factored&&retain&&!known.has(sig)&&P.clause.length<=16){F=F.concat([P.clause]);known.add(sig);stats.learned++}
    // The forest completion is on the unchanged original occurrence
    // objective. A learned clause is guidance, not an original defect.
    let H=forestChart(C,order,B),w=forestMinimum(C,H,x,B);stats.forest++;x=w.y;consider(x);
    if(!w.E)return hit(x,'forest');
    // Discharge at least one literal of the current conflict if it
    // still holds; this is an explicit potentially nonmonotone move.
    if(!valid([P.clause],x)){B.pay(1+P.clause.length);x^=bit(Math.abs(P.clause[rnd(P.clause.length)]));consider(x)}
    q=demand(Math.floor(B.left/Math.min(4,12-k)),x);if(q.hit!==undefined)return hit(q.hit,'learned-demand');
   }
   return {status:'UNKNOWN',work:cap-B.left,stats,incumbent:String(best),...proofResult()};
  }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:'UNKNOWN',work:cap-B.left,stats,...proofResult()};throw e}
 }

 function completionPortfolio(n,input,cap){
  let B=new Work(cap),share=Math.floor(cap/3),attempts=[];
  for(let [name,fn] of [['core-acquire',coreAcquire],['quotient-joint',quotientJointSolve],['flat-walk',flatCompletionWalk]]){
   let q=fn(n,input,share);B.pay(q.work);attempts.push({name,status:q.status,work:q.work});
   if(q.status==='WITNESS')return {...q,work:cap-B.left,arm:name,attempts};
   // Do not promote an un-replayed EMPTY inside a witness portfolio.
   // Independent exact refutation remains available through verifyUnit.
  }
  return {status:'UNKNOWN',work:cap-B.left,attempts}
 }

function globalAcquire(n,input,cap,frontierFirst=false){
  let B=new Work(cap),attempts=[],modes=frontierFirst?['implication-factor','frontier','affine-factor','projection-hybrid','geometry','learned']:['affine-factor','projection-hybrid','geometry','learned'];
  for(let j=0;j<modes.length;j++){
   let mode=modes[j],share=Math.floor(B.left/(modes.length-j)),A=new Work(share),q;
   try{
    q=unitGeometrySolve(n,input,Math.floor(A.left/2),mode);A.pay(q.work);
    if(q.status==='WITNESS'){A.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,BigInt(q.witness)),'global original witness')}
    if(q.status==='EMPTY'&&!verifyUnit(n,input,q.receipt,A))q={status:'UNKNOWN'};
   }catch(e){if(!(e instanceof Refusal)&&!(e instanceof RangeError))throw e;q={status:'UNKNOWN'}}
   finally{B.pay(share-A.left)}
   attempts.push({mode,status:q.status,work:share-A.left});
   if(q.status!=='UNKNOWN')return {...q,attempts,work:cap-B.left};
  }
  return {status:'UNKNOWN',attempts,work:cap-B.left}
 }

function unitGeometrySolve(n,input,cap,mode="compact"){
 if(mode==="frontier-lrup")return frontierLRUPSolve(n,input,cap);
 if(mode==="component-port-factored-frontier")return componentPortBinaryAcquire(n,input,cap,"factored-frontier");
 if(mode==="component-port-frontier")return componentPortBinaryAcquire(n,input,cap,"frontier");
 if(mode==="component-port-closure")return componentPortBinaryAcquire(n,input,cap,true);
 if(mode==="component-port-binary")return componentPortBinaryAcquire(n,input,cap);
 if(mode==="strong-binary-backdoor")return strongBinaryAcquire(n,input,cap);
 if(mode==='cube-support-archive-indexed')return exactProductiveAcquire(n,input,cap,0n,'support-archive-indexed');
 if(mode==='cube-support-archive')return exactProductiveAcquire(n,input,cap,0n,'support-archive');
 if(mode==='cube-support-adaptive-projections')return exactProductiveAcquire(n,input,cap,0n,'support-adaptive-projections');
 if(mode==='cube-support-adaptive')return exactProductiveAcquire(n,input,cap,0n,'support-adaptive');
 if(mode==='cube-support-projected')return exactProductiveAcquire(n,input,cap,0n,'support-projected');
 if(mode==='cube-support-learn')return exactProductiveAcquire(n,input,cap,0n,'support-learn');
 if(mode==='cube-support-productive')return exactProductiveAcquire(n,input,cap,0n,'support');
 if(mode==='cube-component-productive')return exactProductiveAcquire(n,input,cap,0n,'component');
 if(mode==='cube-productive')return exactProductiveAcquire(n,input,cap,0n,true);
 if(mode==='exact-productive')return exactProductiveAcquire(n,input,cap);
 if(mode==='safe-corridor')return corridorAcquire(n,input,cap);
 if(mode==='break-first')return breakFirstAcquire(n,input,cap);
 if(mode==='signed-break')return signedCoreWalk(n,input,cap,{breakOnly:true,noise:5});
 if(mode==='signed-original')return signedCoreWalk(n,input,cap);
 if(mode==='conditional-normal')return affineDensityAcquire(n,input,cap,null,'conditional');
 if(mode==='component-density')return affineDensityAcquire(n,input,cap,null,true);
 if(mode==='affine-density')return affineDensityAcquire(n,input,cap);
 if(mode==='density-acquire')return densityAcquire(n,input,cap);
 if(mode==='switch-factored-wide')return switchAcquire(n,input,cap,'factored-wide');
 if(mode==='switch-factored')return switchAcquire(n,input,cap,'factored');
 if(mode==='switch-no-learn')return switchAcquire(n,input,cap,false);
 if(mode==='switch-acquire')return switchAcquire(n,input,cap);
 if(mode==='binary-demand')return binaryDemandWalk(n,input,cap);
 if(mode==='forest-walk')return forestWalk(n,input,cap);
 if(mode==='demand-selected')return demandWalk(n,input,cap,{walsh:true,selectBlock:true});
 if(mode==='demand-walsh')return demandWalk(n,input,cap,{walsh:true});
 if(mode==='demand-walk')return demandWalk(n,input,cap);
 if(mode==='completion-portfolio')return completionPortfolio(n,input,cap);
 if(mode==='affine-flat')return affineFlatSolve(n,input,cap);
 if(mode==='flat-walk')return flatCompletionWalk(n,input,cap);
 if(mode==='normal-flat')return affineFlatSolve(n,input,cap,true,true);
 if(mode==='core-acquire')return coreAcquire(n,input,cap);
 if(mode==='signed-core')return signedCoreWalk(n,input,cap);
 if(mode==='quotient-joint')return quotientJointSolve(n,input,cap);
 if(mode==='joint-acquire')return jointSolve(n,input,cap);
 if(mode==='frontier-acquire')return globalAcquire(n,input,cap,true);
 if(mode==='global-acquire')return globalAcquire(n,input,cap);
 if(mode==='frontier')return noGrowthSolve(n,input,cap,true);
 if(mode==='no-growth')return noGrowthSolve(n,input,cap);
 if(mode==='implication-factor')return affineFactorSolve(n,input,cap,true);
 if(mode==='affine-factor')return affineFactorSolve(n,input,cap);
 if(mode==='factor-projection')return factorProjectionSolve(n,input,cap);
 if(mode==='projection')return projectionSolve(n,input,cap);
 if(mode==='projection-hybrid')return projectionHybridSolve(n,input,cap);
 const B=new Work(cap);let stage="unit_acquisition",stats={};
 try{
  const z=unitIngress(n,input,B);stats={units:z.trace.length,n:z.n??null,m:z.F?.length??null};
  stage="unit_replay";let r=replayIngress(n,input,z,B);ck(r!==null,"ingress replay");
  if(r.empty)return {status:"EMPTY",receipt:{kind:"unit-ingress",trace:z.trace,empty:z.empty},work:cap-B.left,stats};
  stage="reduced_solver";const reserved=B.left;
  // Preserve allowance for final original witness verification. Refused work
  // and reduced proof replay remain charged. No claim of full physical clock.
  const final=1+n+input.reduce((s,c)=>s+1+c.length,0)+n;
  if(reserved<final)throw new Refusal("original reopen");
  let q=mode==="learned"?watchedSolve(z.n,z.F,reserved-final,true):mode==="watched"?watchedSolve(z.n,z.F,reserved-final):mode==="sparse"?solve(z.n,z.F,reserved-final,null,true):mode==="geometry"?geometricSolve(z.n,z.F,reserved-final):compactSolve(z.n,z.F,reserved-final);
  B.pay(q.work);stats.inner=q.status;stats.innerStage=q.stage??null;stats.innerStats=q.stats??null;
  if(q.status==="WITNESS"){let y=BigInt(q.witness),x=0n;for(let [i,b] of r.v){B.pay();if(b)x|=bit(i)}for(let j=0;j<r.old.length;j++){B.pay();if(y&(1n<<BigInt(j)))x|=bit(r.old[j])}
   B.pay(1+n+input.reduce((s,c)=>s+1+c.length,0));ck(valid(input,x),"original unit reopen");
   return {status:"WITNESS",witness:String(x),work:cap-B.left,stats}}
  // Reduced EMPTY has its own verified proof, but publish only when the
  // independent ingress and inner replay have both completed.
  if(q.status==="EMPTY")return {status:"EMPTY",receipt:{kind:"unit-then-mixed",ingress:z,inner:q.receipt},work:cap-B.left,stats};
  return {status:"UNKNOWN",stage,work:cap-B.left,stats};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",stage,work:cap-B.left,stats};throw e}
}
// Section92: sparse original-coordinate affine acquisition. Work counts
// sorted support reads, XOR merges, row insertions; not dense bit-width
// charges or a physical clock. No affine provenance is discarded from
// the source: extraction and witness/proof verification remain separate.
function sparseResidualChart(n,input,cap){
 const B=new Work(cap);let partial={},ops={rowAdds:0,xor:0,entries:0,peak:0};
 try{
  const F=source(n,input,B),R=extract(F,B);
  function xor(a,b){B.pay(1+a.length+b.length);ops.xor++;ops.entries+=a.length+b.length;let i=0,j=0,c=[];while(i<a.length||j<b.length){if(j===b.length||i<a.length&&a[i]<b[j])c.push(a[i++]);else if(i===a.length||b[j]<a[i])c.push(b[j++]);else{i++;j++}}return c}
  function table(){
   const M=new Map();let bad=false;
   function add(a,b){B.pay(1+a.length);ops.rowAdds++;while(a.length){B.pay();let k=a.at(-1),r=M.get(k);if(!r){M.set(k,[a,b]);ops.peak=Math.max(ops.peak,a.length);return}a=xor(a,r[0]);b^=r[1]}if(b)bad=true}
   function reduce(a,b){let free=[];while(a.length){B.pay();let k=a.at(-1),r=M.get(k);if(!r){free.push(k);a=a.slice(0,-1);B.pay(1+a.length)}else{a=xor(a,r[0]);b^=r[1]}}return [free.reverse(),b]}
   return {M,add,reduce,bad:()=>bad}
  }
  let A=table();for(let r of R){A.add(r.ids,r.b);if(A.bad())return {status:"EMPTY_AFFINE",active:null,free:null,work:cap-B.left,ops}}
  partial={extracted:R.length,affineRank:A.M.size,free:n-A.M.size};
  let span=table(),vanished=0,flats=0;
  for(let c of F){B.pay(1+c.length);let G=table();for(let l of c){let [ids,b]=A.reduce([Math.abs(l)],Number(l<0));G.add(ids,b);if(G.bad())break}
   if(G.bad()){vanished++;continue}
   if(!G.M.size)return {...partial,status:"EMPTY_FLAT",active:null,work:cap-B.left,ops};
   for(let [ids] of G.M.values())span.add(ids,0);flats++;
  }
  return {...partial,status:"CHART",active:span.M.size,flats,vanished,work:cap-B.left,ops};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {...partial,status:"UNKNOWN",work:cap-B.left,ops};throw e}
}

function unitChart(n,input,cap,sparse=false){
 const B=new Work(cap);let stats={};
 try{let z=unitIngress(n,input,B);stats={units:z.trace.length,n:z.n??null,m:z.F?.length??null};let r=replayIngress(n,input,z,B);ck(r!==null);
 if(r.empty)return {status:"EMPTY",work:cap-B.left,stats};
 let q=(sparse?sparseResidualChart:residualChart)(z.n,z.F,B.left);B.pay(q.work);return {...q,work:cap-B.left,stats};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",work:cap-B.left,stats};throw e}
}
function verifyUnit(n,input,P,B){
 if(!P)return false;
 if(P.kind==='affine-flat-empty'){let q=affineFlatSolve(n,input,B.left,P.adaptive!==false,P.normal===true);B.pay(q.work);return q.status==='EMPTY'}
 if(P.kind==="majority-joint-empty"){let z=majorityGuardQuotient(n,input,B);return !!z&&!!P.inner&&P.inner.kind!=="majority-joint-empty"&&verifyUnit(z.n,z.F,P.inner,B)}
 if(P.kind==="joint-empty"){let z=jointNormalize(n,input,B);return z.terminal==="EMPTY"||z.terminal==="RESIDUAL"&&!!P.inner&&P.inner.kind!=="joint-empty"&&verifyUnit(n,z.F,P.inner,B)}
 if(P.kind==="no-growth-empty"||P.kind==="frontier-empty"){let z=noGrowthProject(n,input,B,P.kind==="frontier-empty");return z.F.length===1&&!z.F[0].length||!!P.inner&&P.inner.kind==="affine-factor-empty"&&verifyUnit(n,z.F,P.inner,B)}
 if(P.kind==="affine-factor-empty"||P.kind==="implication-factor-empty"){let q=affineFactorSolve(n,input,B.left,P.kind==="implication-factor-empty");B.pay(q.work);return q.status==="EMPTY"}
 if(P.kind==="factor-projection-empty"){let q=factorProjectionSolve(n,input,B.left);B.pay(q.work);return q.status==="EMPTY"}
 if(P.kind==="projection-empty"){let z=projectCNF(n,input,seq(n).map(i=>i+1),B);return z.F.length===1&&!z.F[0].length}
 if(P.kind==="projection-hybrid-empty"){
  let z=projectCNF(n,input,seq(n).map(i=>i+1),B,32);
  return z.F.length===1&&!z.F[0].length||!!P.inner&&P.inner.kind!=="projection-hybrid-empty"&&P.inner.kind!=="projection-empty"&&verifyUnit(n,z.F,P.inner,B);
 }
 if(P.kind==="unit-ingress")return replayIngress(n,input,P,B)?.empty===true;
 if(P.kind!=="unit-then-mixed")return false;
 let r=replayIngress(n,input,P.ingress,B);return !!r&&!r.empty&&verify(P.ingress.n,P.ingress.F,P.inner,B)
}

function compactSolve(n,input,cap){
  const B=new Work(cap);let extracted=0,retained=0;
  try{
    const F=source(n,input,B),R=extract(F,B);extracted=R.length;
    const M=basis(n,R.map(row),B,true);
    const P=M.chosen.map(j=>R[j]);retained=P.length;
    B.pay(1+retained);
    const discovery=cap-B.left,q=solve(n,input,B.left,P);
    return {...q,work:discovery+q.work,compression:{extracted,retained,discovery}};
  }catch(e){
    if(e instanceof Refusal||e instanceof RangeError)
      return {status:"UNKNOWN",stage:"compact_discovery",reason:e.message,work:cap-B.left,compression:{extracted,retained,discovery:cap-B.left}};
    throw e;
  }
}

// Exact residual normal span of the original CNF on its extracted affine chart.
// This is a chart diagnostic, not a minimal nonlinear dimension or a solver.
function residualChart(n,input,cap){
 const B=new Work(cap);let partial={};
 try{
  const F=source(n,input,B),R=extract(F,B),A=basis(n,R.map(row),B,true);
  partial={extracted:R.length,affineRank:A.rank};
  if(A.bad!==null)return {...partial,status:"EMPTY_AFFINE",free:null,active:null,work:cap-B.left};
  const P=A.chosen.map(j=>R[j]),M=basis(n,P.map(row),B);
  const flats=[];let vanished=0;
  for(const c of F){
   B.pay(1+c.length);
   const H=c.map(l=>M.reduce(bit(Math.abs(l)),Number(l<0))),G=basis(n,H,B,true);
   if(G.bad!==null){vanished++;continue}
   // Reconstruct independent reduced equations, not original-coordinate masks.
   if(G.rank===0)return {...partial,status:"EMPTY_FLAT",free:n-A.rank,active:null,work:cap-B.left};
   flats.push(G.chosen.map(j=>H[j]));
  }
  const span=basis(n,flats.flat().map(([a])=>[a,0]),B);
  return {...partial,status:"CHART",free:n-A.rank,active:span.rank,flats:flats.length,vanished,work:cap-B.left};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {...partial,status:"UNKNOWN",work:cap-B.left};throw e}
}

// Section81: original-CNF forbidden-count polynomial enclosure on intrinsic normal components.
// BigInt exact arithmetic; Work is logical accounting, not a physical bit clock.

// Section82: time-indexed exact intersection lattice. Every occurrence is
// a separate include/exclude edge; canonical affine state is only a readout.
// Null denotes inconsistent intersection, not an omitted path.
function indexedMoments(flats,pins,d,deg,B,trace=false){
 const canon=R=>{
  const M=new Map();
  for(let [a,b] of R){
   for(const [k,[v,w]] of [...M].sort((a,b)=>b[0]-a[0])){
    B.pay(1+d);if(a&bit(k)){a^=v;b^=w}
   }
   if(!a){if(b)return null;continue}
   const k=a.toString(2).length;
   for(const [j,[v,w]] of M){B.pay(1+d);if(v&bit(k))M.set(j,[v^a,w^b])}
   M.set(k,[a,b]);
  }
  return [...M].sort((a,b)=>b[0]-a[0]).map(z=>z[1]);
 };
 const key=R=>R===null?"EMPTY":R.map(([a,b])=>a+":"+b).join(",");
 const initial=canon(pins),root=key(initial);
 let states=new Map([[root,{R:initial,v:[1n,...Array(deg).fill(0n)]}]]),layers=[],peak=1,edges=0,merges=0,zeroEdges=0;
 for(let time=0;time<flats.length;time++){
  const next=new Map(),links=[];
  function push(id,R,v,shift,from){
   B.pay(1+deg+id.length);let z=next.get(id);
   if(!z){z={R,v:Array(deg+1).fill(0n)};next.set(id,z)}else merges++;
   for(let j=shift;j<=deg;j++){B.pay(1);z.v[j]+=v[j-shift]}
   edges++;if(id==="EMPTY")zeroEdges++;
   if(trace){B.pay(1+from.length+id.length);links.push({from,to:id,include:shift})}
  }
  for(const [id,z] of states){
   push(id,z.R,z.v,0,id);
   if(z.v.slice(0,deg).some(v=>v!==0n)){
    const R=z.R===null?null:canon(z.R.concat(flats[time]));
    push(key(R),R,z.v,1,id);
   }
  }
  states=next;peak=Math.max(peak,states.size);
  if(trace)layers.push({time:time+1,event:time,edges:links});
 }
 const moments=Array(deg+1).fill(0n),zero=Array(deg+1).fill(0n),paths=Array(deg+1).fill(0n);
 for(const z of states.values()){
  const size=z.R===null?0n:1n<<BigInt(d-z.R.length);
  for(let j=0;j<=deg;j++){B.pay(1);moments[j]+=size*z.v[j];paths[j]+=z.v[j];if(z.R===null)zero[j]+=z.v[j]}
 }
 let choose=1n;for(let j=0;j<=deg;j++){ck(paths[j]===choose,"path multiplicity");choose=choose*BigInt(flats.length-j)/BigInt(j+1)}
 return {moments,zero,paths,peak,edges,merges,zeroEdges,trace:trace?{root,layers}:null};
}

// Sparse Walsh powers on the actual GF(2) chart. Integer scaling by
// 2^maxRank; signed contributions and cancellation counts remain separate.
function spectralMoments(flats,pins,d,deg,B,trace=false){
 const M=basis(d,pins,B),moments=[];
 if(M.bad!==null)return {moments:Array(deg+1).fill(0n),peak:0,ledger:[],scale:"1"};
 const free=d-M.rank,events=[];
 for(const G of flats){
  const H=G.map(([a,b])=>M.reduce(a,b)),A=basis(d,H,B,true);
  if(A.bad!==null)continue;
  events.push(A.chosen.map(j=>H[j]));
 }
 const r=Math.max(0,...events.map(G=>G.length)),scale=1n<<BigInt(r),C=new Map();
 const add=(S,a,b)=>{B.pay(1+d);let v=S.get(a)??[0n,0n];v[b<0n?1:0]+=b<0n?-b:b;S.set(a,v)};
 for(const G of events){
  let P=[[0n,0]];for(const [a,b] of G){B.pay(P.length);P=P.concat(P.map(([v,w])=>[v^a,w^b]))}
  for(const [a,b] of P)add(C,a,(b?-1n:1n)*(scale>>BigInt(G.length)));
 }
 let S=new Map([[0n,[1n,0n]]]),den=1n,peak=S.size,ledger=[];
 for(let j=0;j<=deg;j++){
  const z=S.get(0n)??[0n,0n],num=(z[0]-z[1])*(1n<<BigInt(free));
  ck(num%den===0n,"exact zero mode");moments.push(num/den);
  let cancelled=0;for(const [p,n] of S.values()){B.pay();if(p===n)cancelled++}
  const layer={order:j,zeroPositive:String(z[0]),zeroNegative:String(z[1]),support:S.size,cancelled};
  if(trace){layer.coefficients=[];for(const [a,[p,n]] of S){B.pay(1+d+p.toString(2).length+n.toString(2).length);layer.coefficients.push([String(a),String(p),String(n)])}}
  ledger.push(layer);
  if(j===deg)break;
  const T=new Map();for(const [a,[p,n]] of S)for(const [b,[u,v]] of C){
   B.pay(1+d);add(T,a^b,p*u+n*v);add(T,a^b,-(p*v+n*u));
  }
  S=T;den*=scale;peak=Math.max(peak,S.size);
 }
 return {moments,peak,ledger,scale:String(scale)};
}


// Section83: two-way intrinsic boundary-conditioned factorial moment join.
// Occurrence identity and both original normal frames retained. No independence
// assumption until their actual common normal space has been computed.
function boundaryMoments(left,right,pins,d,deg,B,limit=8){
 const P=basis(d,pins,B);
 if(P.bad!==null)return {moments:Array(deg+1).fill(0n),boundary:[],rows:[],emptyPins:true};
 const F=[left,right].map(F=>F.map(G=>G.map(([a,b])=>P.reduce(a,b))));
 function frame(F){
  let R=F.flat().map(([a])=>[a,0]),A=basis(d,R,B,true);
  return A.chosen.map(j=>R[j]);
 }
 let U=frame(F[0]),V=frame(F[1]),W=U.slice(),D=[];
 for(let [a] of V){
  let A=basis(d,W,B),q=A.query(a);
  if(!q){W.push([a,0]);continue}
  let z=a;
  for(let j=U.length;j<W.length;j++){B.pay(1+d);if(q[1]&bit(j+1))z^=W[j][0]}
  D.push([z,0]);
 }
 ck(D.length===U.length+V.length-W.length&&basis(d,D,B).rank===D.length,"boundary rank");
 if(D.length>limit)throw new Refusal("boundary width");
 function local(F,U){
  const A=basis(d,U,B),coord=a=>{let q=A.query(a);ck(q&&q[0]===0,"normal coordinate");return q[1]};
  return {F:F.map(G=>G.map(([a,b])=>[coord(a),b])),D:D.map(([a])=>coord(a)),r:U.length};
 }
 let L=local(F[0],U),R=local(F[1],V),lift=1n<<BigInt(d-P.rank-W.length);
 let M=Array(deg+1).fill(0n),rows=[],peak=0,edges=0,merges=0,zeroEdges=0;
 for(let b=0;b<2**D.length;b++){
  let make=C=>C.D.map((a,i)=>[a,b>>i&1]),lp=make(L),rp=make(R);
  let A=indexedMoments(L.F,lp,L.r,deg,B),C=indexedMoments(R.F,rp,R.r,deg,B),J=Array(deg+1).fill(0n);
  for(let j=0;j<=deg;j++)for(let i=0;i<=j;i++){B.pay(1+A.moments[i].toString(2).length+C.moments[j-i].toString(2).length);J[j]+=A.moments[i]*C.moments[j-i]}
  for(let j=0;j<=deg;j++){B.pay(1);M[j]+=lift*J[j]}
  peak=Math.max(peak,A.peak,C.peak);edges+=A.edges+C.edges;merges+=A.merges+C.merges;zeroEdges+=A.zeroEdges+C.zeroEdges;
  const pack=x=>x.map(String);
  B.pay(1+deg+D.length);
  rows.push({boundary:b,left:pack(A.moments),right:pack(C.moments),join:pack(J),leftZero:pack(A.zero),rightZero:pack(C.zero),leftPaths:pack(A.paths),rightPaths:pack(C.paths)});
 }
 const dump=F=>F.map(G=>G.map(([a,b])=>[String(a),b]));
 return {moments:M,boundary:D.map(([a])=>String(a)),rows,lift:String(lift),frames:[U,V].map(A=>A.map(([a])=>String(a))),local:[L,R].map(C=>({F:dump(C.F),D:C.D.map(String),r:C.r})),peak,edges,merges,zeroEdges};
}


// Section87: exact discrete dual of truncated defect moments.
// All arithmetic integer/rational; degree and original event multiplicity retained.
function dualEnvelope(m,T,B){
 ck(Number.isSafeInteger(m)&&m>=0&&T.length>=1&&T.length<=m+1);
 const d=T.length-1;
 function charge(a,b=1n){B.pay(1+a.toString(2).length+b.toString(2).length)}
 function dot(a){let v=0n;for(let i=0;i<a.length;i++){charge(a[i],T[i]);v+=a[i]*T[i]}return v}
 let lo={roots:[],coeff:[0n],den:1n,num:0n},hi={roots:[],coeff:[1n],den:1n,num:T[0]},tested=0;
 if(m===0)return {lo:hi,hi,tested};
 function candidate(roots,lower){
  B.pay(1+roots.length);let den=1n;for(let r of roots){charge(den,BigInt(r));den*=BigInt(r)}
  let a=seq(roots.length+1).map(x=>roots.reduce((v,r)=>{charge(v,BigInt(r-x));return v*BigInt(r-x)},1n)),c=[];
  while(a.length){B.pay(a.length);c.push(a[0]);a=a.slice(1).map((v,i)=>v-a[i])}
  let num=dot(c),old=lower?lo:hi;charge(num,old.den);charge(old.num,den);tested++;
  if(lower?num*old.den>old.num*den:num*old.den<old.num*den){
   let P={roots:roots.slice(),coeff:c,den,num};if(lower)lo=P;else hi=P
  }
 }
 // Normalized p(0)=1, p(x)=prod(r-x)/prod(r). Upper roots
 // pair consecutively from left; lower starts at 1 and pairs after.
 // An odd unpaired final sign interval ends at m.
 function pairs(start,last,k,roots,tail,lower){
  B.pay();if(!k){candidate(roots.concat(tail),lower);return}
  for(let r=start;r+2*k-1<=last;r++)pairs(r+2,last,k-1,roots.concat([r,r+1]),tail,lower)
 }
 for(let j=1;j<=d;j++){
  let tail=j%2?[m]:[];pairs(1,m-tail.length,Math.floor(j/2),[],tail,false);
  tail=j%2?[]:[m];pairs(2,m-tail.length,Math.floor((j-1)/2),[1],tail,true);
 }
 ck(lo.num*hi.den<=hi.num*lo.den);
 return {lo,hi,tested};
}
function dualVerify(m,T,C,lower,B){
 if(!C||typeof C.den!=="bigint"||C.den<=0n||!Array.isArray(C.coeff)||C.coeff.length<1||C.coeff.length>T.length)return false;
 let dot=0n;
 for(let j=0;j<C.coeff.length;j++){B.pay(1+C.coeff[j].toString(2).length+T[j].toString(2).length);dot+=C.coeff[j]*T[j]}
 if(dot!==C.num)return false;
 for(let x=0;x<=m;x++){
  let v=0n,c=1n;for(let j=0;j<C.coeff.length;j++){B.pay(1+c.toString(2).length+C.coeff[j].toString(2).length);v+=c*C.coeff[j];c=c*BigInt(x-j)/BigInt(j+1)}
  let want=x===0?C.den:0n;if(lower?v>want:v<want)return false;
 }
 return true
}
function dualRead(T,C,B){let v=0n;for(let j=0;j<C.coeff.length;j++){B.pay(1+T[j].toString(2).length+C.coeff[j].toString(2).length);v+=T[j]*C.coeff[j]}return v}
const dualPack=C=>({roots:C.roots,coeff:C.coeff.map(String),den:String(C.den),num:String(C.num)});

function enclosureSolve(n,input,cap,maxDegree=2,mode='raw',countOnly=false,known=null){
 const dual=mode.startsWith('dual-');if(dual)mode=mode.slice(5);
 const B=new Work(cap),stats={components:0,maxComponent:0,active:0,degree:[],moments:0,queries:0,repairs:0,failedDegrees:0,rootBounds:[],momentMode:(dual?'dual-':'')+mode,dualQueries:[],indexedPeak:0,indexedEdges:0,indexedMerges:0,indexedZeroEdges:0,momentQueries:[]};
 try{
  ck(Number.isSafeInteger(maxDegree)&&maxDegree>=0&&maxDegree<=8,"degree cap");
  const F=source(n,input,B),R=extract(F,B),A=basis(n,R.map(row),B,true);
  if(A.bad!==null)return {status:"UNKNOWN",reason:"affine contradiction; use existing proof producer",stats,work:cap-B.left};
  const P=A.chosen.map(j=>R[j]),M=basis(n,P.map(row),B);
  const flats=[],sourceIds=[];
  for(const [sourceId,c] of F.entries()){
   B.pay(1+c.length);
   const H=c.map(l=>M.reduce(bit(Math.abs(l)),Number(l<0))),G=basis(n,H,B,true);
   if(G.bad!==null)continue;
   if(!G.rank)return {status:"UNKNOWN",reason:"empty chart; use existing proof producer",stats,work:cap-B.left};
   flats.push(G.chosen.map(j=>H[j]));sourceIds.push(sourceId);
  }
  // Independent normals chosen from actual factor rows. Each factor expressed
  // in those coordinates; union only coordinates simultaneously observed.
  const normals=flats.flat().map(([a])=>[a,0]),S=basis(n,normals,B,true);
  const V=S.chosen.map(j=>normals[j]),d=V.length,C=basis(n,V,B);
  stats.active=d;
  const parent=seq(d),find=i=>{while(parent[i]!==i){B.pay();i=parent[i]}return i};
  function indices(x){let I=[];while(x){B.pay();let b=x&-x;I.push(b.toString(2).length-1);x^=b}return I}
  const H=flats.map(G=>G.map(([a,b])=>{let q=C.query(a);ck(q&&q[0]===0);return [q[1],b]}));
  for(const G of H){let I=indices(G.reduce((a,[v])=>a|v,0n));for(let i of I.slice(1)){B.pay();parent[find(i)]=find(I[0])}}
  const groups=new Map();
  for(let i=0;i<d;i++){let j=find(i);if(!groups.has(j))groups.set(j,{I:[],F:[],ids:[]});groups.get(j).I.push(i)}
  for(const [j,G] of H.entries()){let I=indices(G.reduce((a,[v])=>a|v,0n)),g=groups.get(find(I[0]));ck(g);g.F.push(G);g.ids.push(sourceIds[j])}
  stats.components=groups.size;stats.maxComponent=Math.max(0,...[...groups.values()].map(g=>g.I.length));
  const pins=[];
  if(dual||mode!=='raw'){B.pay(1+F.reduce((a,c)=>a+1+c.length,0)+V.length);stats.source=F;stats.affineRows=P;stats.normalBasis=V.map(([a,b])=>[String(a),b]);stats.groups=[...groups.values()].map(g=>({I:g.I,ids:g.ids,flats:g.F.map(G=>G.map(([a,b])=>[String(a),b]))}));}
  function poly(m,t,k){
    // A scaled Chebyshev polynomial: exact integer values, no floats.
    if(k===0||m<=1)return 1n;
    let x=BigInt(m+1-2*t),h=BigInt(m-1),a=1n,b=x;
    for(let i=1;i<k;i++){B.pay(1+2*k*Math.ceil(Math.log2(m+2)));[a,b]=[b,2n*x*b-h*h*a]}
    return b
  }
  function coeff(m,k,lower){
    let l=2*k+Number(lower);if(m<=1)l=Number(lower);
    // Newton coefficients for integer-valued polynomials.
    let v=seq(l+1).map(t=>{let p=poly(m,t,k);return p*p*BigInt(lower?1-t:1)}),a=[];
    while(v.length){B.pay(v.length);a.push(v[0]);v=v.slice(1).map((x,i)=>x-v[i])}return a
  }
  function sums(g,p,k){
    const m=g.F.length,deg=Math.min(m,2*k+1),T=Array(deg+1).fill(0n);
    if(mode==='boundary'){
      let cut=Math.floor(m/2),z=boundaryMoments(g.F.slice(0,cut),g.F.slice(cut),p,g.I.length,deg,B);
      stats.indexedPeak=Math.max(stats.indexedPeak,z.peak??0);stats.indexedEdges+=z.edges??0;stats.indexedMerges+=z.merges??0;stats.indexedZeroEdges+=z.zeroEdges??0;
      B.pay(1+g.ids.length+p.length+z.moments.length);
      stats.momentQueries.push({time:stats.queries,degree:k,component:g.I[0],sourceIds:g.ids,pins:p.map(([a,b])=>[String(a),b]),cut,moments:z.moments.map(String),boundary:z.boundary,rows:z.rows,lift:z.lift,frames:z.frames,local:z.local});
      return z.moments;
    }
    if(['indexed','spectral','indexed-trace','spectral-trace'].includes(mode)){
      const z=mode.startsWith('indexed')?indexedMoments(g.F,p,g.I.length,deg,B,mode.endsWith('-trace')):spectralMoments(g.F,p,g.I.length,deg,B,mode.endsWith('-trace'));
      stats.indexedPeak=Math.max(stats.indexedPeak,z.peak);
      stats.indexedEdges+=z.edges??0;stats.indexedMerges+=z.merges??0;stats.indexedZeroEdges+=z.zeroEdges??0;
      let moments=z.moments;
      if(mode.startsWith('spectral')){
        let coeff=[1n],fact=1n;moments=[];
        for(let j=0;j<=deg;j++){
          let v=0n;for(let i=0;i<coeff.length;i++){B.pay();v+=coeff[i]*z.moments[i]}
          ck(v%fact===0n);moments.push(v/fact);
          const c=Array(coeff.length+1).fill(0n);
          for(let i=0;i<coeff.length;i++){B.pay();c[i]-=BigInt(j)*coeff[i];c[i+1]+=coeff[i]}coeff=c;fact*=BigInt(j+1);
        }
      }
      B.pay(1+g.ids.length+p.length+moments.length);
      stats.momentQueries.push({time:stats.queries,degree:k,component:g.I[0],sourceIds:g.ids,pins:p.map(([a,b])=>[String(a),b]),moments:moments.map(String),zeroPaths:z.zero?.map(String),pathCounts:z.paths?.map(String),spectral:z.ledger??null,trace:z.trace??null});
      return moments;
    }
    function go(start,j,rows){
      B.pay(1+rows.length);const M=basis(d,rows,B);
      if(M.bad!==null)return;
      T[j]+=1n<<BigInt(g.I.length-M.rank);stats.moments++;
      if(j===deg)return;
      for(let i=start;i<m;i++){B.pay(1+g.F[i].length);go(i+1,j+1,rows.concat(g.F[i]))}
    }
    go(0,0,p);return T
  }
  function bounds(g,p,k,fixed=null){
    stats.queries++;
    const m=g.F.length,T=sums(g,p,k);
    if(dual){
     let Z=fixed??dualEnvelope(m,T,B);
     if(!fixed){ck(dualVerify(m,T,Z.lo,true,B)&&dualVerify(m,T,Z.hi,false,B),"dual replay");
      stats.dualQueries.push({time:stats.queries,component:g.I[0],degree:T.length-1,sourceIds:g.ids,lo:dualPack(Z.lo),hi:dualPack(Z.hi),tested:Z.tested,moments:T.map(String)})}
     let l=dualRead(T,Z.lo,B),u=dualRead(T,Z.hi,B),den=Z.lo.den*Z.hi.den;
     return [l*Z.hi.den,u*Z.lo.den,den,Z];
    }
    const l=coeff(m,k,true),u=coeff(m,k,false),a=poly(m,0,k),den=a*a;
    let L=0n,U=0n;for(let j=0;j<T.length;j++){B.pay(1+T[j].toString(2).length);L+=(l[j]??0n)*T[j];U+=(u[j]??0n)*T[j]}
    ck(L<=U&&den>0n);return [L,U,den]
  }
  let lift=1n<<BigInt(n-M.rank-d),globalLo=lift,globalHi=lift;
  if(mode==='frontier')stats.frontierGraphs=[];
  for(const g of groups.values()){
    let k=0,root;
    if(mode==='frontier'){
      const G=require("./check_pnp_section88_graph_consumers_20261201.js")(require("./modular_hyperfabric_wire.js"),Work,Refusal);
      let d=Math.min(g.F.length,2*maxDegree+1),z=G.normalMoments(g.F,[],g.I,d,B);
      stats.queries++;stats.indexedPeak=Math.max(stats.indexedPeak,z.peak);stats.indexedEdges+=z.edges;stats.indexedMerges+=z.merges;stats.indexedZeroEdges+=z.zeroEdges;
      stats.frontierGraphs.push({component:g.I[0],sourceIds:g.ids,moments:z.moments.map(String),count:String(z.zeroCount),graph:z.graph,keyBytes:z.keyBytes,storedKeyBytes:z.storedKeyBytes,foldUpdates:z.foldUpdates,foldReads:z.foldReads});
      stats.rootBounds.push({L:String(z.zeroCount),U:String(z.zeroCount),den:"1",dimension:g.I.length,events:g.F.length});
      if(countOnly){globalLo*=z.zeroCount;globalHi*=z.zeroCount;continue}
      if(!z.zeroCount)return {status:"UNKNOWN",reason:"zero graph support; use count/other proof producer",stats,work:cap-B.left};
      for(let i of g.I){B.pay(1+n);pins.push([V[i][0],Number((z.witness>>BigInt(i))&1n)]);stats.repairs++}continue
    }
    if(countOnly){
      k=maxDegree;root=bounds(g,[],k);
      let lo=root[0]<=0n?0n:(root[0]+root[2]-1n)/root[2],hi=root[1]/root[2];ck(lo<=hi,"integer mass");
      globalLo*=lo;globalHi*=hi;stats.rootBounds.push({L:String(root[0]),U:String(root[1]),den:String(root[2]),dimension:g.I.length,events:g.F.length,integer:[String(lo),String(hi)]});continue
    }
    for(;k<=maxDegree;k++){root=bounds(g,[],k);if(root[0]>0n)break;stats.failedDegrees++}
    if(k>maxDegree)return {status:"UNKNOWN",reason:"no positive local enclosure",stats,work:cap-B.left};
    stats.degree.push(k);stats.rootBounds.push({L:String(root[0]),U:String(root[1]),den:String(root[2]),dimension:g.I.length,events:g.F.length});
    let p=[],L=root[0];
    for(let i of g.I){
      const a=[1n<<BigInt(i),0],b=[1n<<BigInt(i),1],lo=bounds(g,p.concat([a]),k,root[3])[0],hi=bounds(g,p.concat([b]),k,root[3])[0];
      ck(lo+hi===L,"signed additive mass");
      let t=lo>=hi?a:b;L=lo>=hi?lo:hi;ck(L>0n,"positive child");p.push(t);pins.push([V[i][0],t[1]]);stats.repairs++;
    }
  }
  if(countOnly){
    if(known!==null){ck(globalHi>=1n,"anchor upper");if(globalLo===0n)globalLo=1n}
    return {status:globalHi===0n?"EMPTY":globalLo===1n&&globalHi===1n?"SINGLETON":globalLo>=2n?"MULTIPLE":"UNKNOWN",countBounds:[String(globalLo),String(globalHi)],anchor:known===null?null:String(known),stats,work:cap-B.left}
  }
  const Z=basis(n,P.map(row).concat(pins),B);ck(Z.bad===null,"normal lift");
  const x=Z.model();B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));ck(valid(F,x),"original source");
  return {status:"WITNESS",witness:String(x),stats,work:cap-B.left};
 }catch(e){if(e instanceof Refusal||e instanceof RangeError)return {status:"UNKNOWN",reason:e.message,stats,work:cap-B.left};throw e}
}


// Optional shared-budget portfolio: no false empty from an enclosure refusal.
function geometricSolve(n,input,cap,maxDegree=2,mode='raw'){
 const first=enclosureSolve(n,input,Math.floor(cap/2),maxDegree,mode);
 if(first.status==="WITNESS")return {...first,geometry:{status:first.status,work:first.work}};
 const q=compactSolve(n,input,cap-first.work);
 return {...q,work:first.work+q.work,geometry:{status:first.status,reason:first.reason,work:first.work,stats:first.stats}};
}

function php(h,p,masked,enabled=false){let n=p*h,F=seq(p).map(i=>seq(h).map(j=>i*h+j+1));for(let j=1;j<=h;j++)for(let i=0;i<p;i++)for(let k=i+1;k<p;k++)F.push([-i*h-j,-k*h-j]);if(masked)for(let i=0;i<p;i++){let z=++n,a=++n,b=++n;F[i].push(z);F.push(...clauses([a,b],1),...clauses([z,a,b],enabled&&i===0?0:1))}return {n,F}}
function factor(w,N){let n=2*w,F=[];const gate=(xs,fn)=>{let o=++n;for(let v=0;v<1<<xs.length;v++){let b=seq(xs.length).map(i=>v>>i&1);F.push([...xs.map((x,i)=>b[i]?-x:x),fn(...b)?o:-o])}return o},and=(a,b)=>gate([a,b],(x,y)=>x&y),xor=(a,b)=>gate([a,b],(x,y)=>x^y),or=(a,b)=>gate([a,b],(x,y)=>x|y);let zero=++n;F.push([-zero]);let S=seq(2*w).map(()=>zero);
for(let j=0;j<w;j++){let row=seq(2*w).map(i=>i>=j&&i<j+w?and(i-j+1,w+j+1):zero),carry=zero,T=[];for(let i=0;i<2*w;i++){let a=S[i],b=row[i],t=xor(a,b);T.push(xor(t,carry));carry=or(and(a,b),and(carry,t))}S=T;F.push([-carry])}for(let i=0;i<2*w;i++)F.push([(BigInt(N)>>BigInt(i))&1n?S[i]:-S[i]]);F.push(seq(w-1).map(i=>i+2),seq(w-1).map(i=>w+i+2));return {n,F}}
return {supportCoreIndex,frontierLRUPSolve,frontierLRUPReplay,frontierLRUPCampaign,componentPortFactoredCampaign,componentPortFrontierCampaign,portBinaryClosure,componentPortClosureCampaign,componentPortBinaryAcquire,componentPortBinaryCampaign,strongBinaryAcquire,strongBinaryCampaign,adaptiveProjectionRaceCampaign,oneDefectProjected,oneDefectProjectedCampaign,packedSeedCampaign,adaptiveProductiveCampaign,adaptiveProductive,projectedProductiveCampaign,supportProjectionCampaign,supportObstructionProjection,supportAntichainReverseCampaign,supportCoreIndexCampaign,supportArchiveCampaign,replaySupportArchive,supportCoreCampaign,supportDemand,verifySupportDemand,supportDemandCampaign,componentProductive,componentProductiveCampaign,componentIncrementalCampaign,repairCubeLedger,coarsenRepairCube,repairCubeCampaign,productiveSource,exactProductiveAcquire,exactProductiveCampaign,oneDefectLift,oneDefectCampaign,corridorAcquire,corridorCampaign,breakFirstAcquire,breakHeldoutCampaign,wideBoundarySource,wideBoundaryCampaign,selectionCampaign,demandSelectedBlock,walshBlockCampaign,demandWalshBlock,compactReplayCampaign,replayCompactLedger,factoredCampaign,replayFactoredLedger,exponentialGuardCampaign,switchAcquire,binaryConflict,verifyBinaryConflict,transversalCampaign,componentDensityCampaign,affineDensityCampaign,affineDensityAcquire,densityCampaign,densityAcquire,cylinderCampaign,conflictCylinder,switchingCampaign,binaryCompletion,binaryDemandWalk,binaryCompletionCampaign,completionTrap,forestIngress,forestChart,forestMinimum,forestWalk,forestCampaign,demandSplitSource,demandSplitCampaign,demandChart,demandState,demandWalk,demandCampaign,quadraticGraphSource,quadraticGraphCampaign,completionPortfolio,flatCompletionWalk,flatNormalProject,flatKernel,affineFlatSolve,flatCampaign,signedCoreWalk,coreAcquire,coreCampaign,majorityGuardQuotient,majorityGuardReopen,quotientJointSolve,jointNormalize,jointReopen,jointSolve,jointCampaign,orientedAutarky,subsumeSource,implicationCampaign,implicationChart,frontierCampaign,noGrowthProject,noGrowthSolve,noGrowthCampaign,globalAcquire,affineFactorSolve,affineFactorCampaign,factorDAG,factorProjectionSolve,factorProjectionCampaign,projectionCampaign,projectCNF,reopenProjection,projectionSolve,projectionHybridSolve,solve,watchedSolve,compactSolve,unitGeometrySolve,unitChart,unitIngress,replayIngress,verifyUnit,sparseResidualChart,residualChart,enclosureSolve,geometricSolve,indexedMoments,spectralMoments,boundaryMoments,dualEnvelope,dualVerify,verify,Work,Refusal,php,factor,clauses,valid,seq};
}
function mixedCampaign(){
const {solve,verify,Work,php,factor,clauses,valid,seq}=mixedKernel();
const ck=(x,m)=>{if(!x)throw Error(m||'check')};
let C={random:0,sat:0,unsat:0,replayed:0,mixed:[],factoring:[],tamper:0,rup:0},seed=5301;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
for(let k=0;k<240;k++){let n=1+rnd(8),F=seq(rnd(12)).map(()=>seq(rnd(5)).map(()=>{let v=1+rnd(n);return rnd(2)?v:-v}));if(k%3===0&&n>=3)F.push(...clauses([1,2,3],rnd(2)));let truth=seq(1<<n).filter(x=>valid(F,BigInt(x))),q=solve(n,F,10000000);ck(q.status===(truth.length?"WITNESS":"EMPTY"),"random");C.random++;if(truth.length){C.sat++;ck(truth.includes(Number(q.witness)))}else{C.unsat++;ck(verify(n,F,q.receipt,new Work(10000000)));C.replayed++}}
for(let h of [4,8,16,24,40])for(let mode of ["plain","masked","enabled"]){let p=h+1,z=php(h,p,mode!=="plain",mode==="enabled"),q=solve(z.n,z.F,80000000);if(q.status!=="UNKNOWN")ck(q.status===(mode==="enabled"?"WITNESS":"EMPTY"),"mixed "+h+" "+mode+" "+q.status);if(mode==="masked"&&q.status==="EMPTY"){ck(q.receipt.tree.tag==="hall"&&q.stats.splits===0&&q.stats.units===0,"actual mixed root "+h);let bad=JSON.parse(JSON.stringify(q.receipt));bad.tree.rows.find(r=>r.drop.length).drop[0][1]="0";ck(!verify(z.n,z.F,bad,new Work(100000000)),"false pin");C.tamper++;let changed=z.F.slice(),j=changed.findIndex(c=>c.length===3&&c.some(l=>Math.abs(l)>p*h));changed.splice(j,1);ck(!verify(z.n,changed,q.receipt,new Work(100000000)),"missing source");C.tamper++}
C.mixed.push({h,mode,n:z.n,clauses:z.F.length,status:q.status,stage:q.stage,stats:q.stats,work:q.work,bytes:q.bytes||0,replayWork:q.replayWork||0})}
for(let [w,N] of [[3,15],[3,17],[3,21],[4,35],[4,37],[5,77],[5,83]]){let z=factor(w,N),q=solve(z.n,z.F,10000000);let truth=seq((1<<w)-2).some((_,i)=>N%(i+2)===0&&N/(i+2)>=2&&N/(i+2)<(1<<w));if(q.status!=="UNKNOWN")ck(q.status===(truth?"WITNESS":"EMPTY"),"factor");let factors=null;if(q.status==="WITNESS"){let x=BigInt(q.witness),m=(1n<<BigInt(w))-1n,a=Number(x&m),b=Number((x>>BigInt(w))&m);ck(a*b===N&&a>=2&&b>=2);factors=[a,b]}C.factoring.push({w,N,n:z.n,m:z.F.length,status:q.status,truth,factors,stats:q.stats,work:q.work})}
let F=[[1,2],[-1,2],[1,-2],[-1,-2]],r={rows:[],rup:[[2],[-2],[]],tree:{tag:"clause",i:6,e:[]}};ck(verify(2,F,r,new Work(10000)));C.rup++;ck(!verify(2,[[1,2]],{rows:[],rup:[[]],tree:{tag:"clause",i:1,e:[]}},new Work(10000)));C.tamper++;let refused=solve(3,[[1,2,3]],0);ck(refused.status==="UNKNOWN"&&!refused.receipt);C.tamper++;
// Distinct-literal threshold controls, unlike random clauses with empty terms.
C.threshold={sat:0,unsat:0,unknown:0,splits:0};
for(let n of [6,8,10])for(let k=0;k<24;k++){let F=seq(Math.round(4.26*n)).map(()=>{let V=new Set();while(V.size<3)V.add(1+rnd(n));return [...V].map(v=>rnd(2)?v:-v)});let truth=seq(1<<n).some(x=>valid(F,BigInt(x))),q=solve(n,F,10000000);if(q.status!=="UNKNOWN")ck(q.status===(truth?"WITNESS":"EMPTY"),"threshold");C.threshold[q.status==="UNKNOWN"?"unknown":truth?"sat":"unsat"]++;C.threshold.splits+=q.stats.splits}
// Bit-PHP: no unary one-hot metadata. Pairwise forbid equal hole code.
C.bitPHP=[];
for(let l of [1,2,3,4])for(let extra of [0,1]){let h=1<<l,p=h+extra,n=p*l,F=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)for(let a=0;a<h;a++)F.push([...seq(l).map(k=>a>>k&1?-(i*l+k+1):i*l+k+1),...seq(l).map(k=>a>>k&1?-(j*l+k+1):j*l+k+1)]);
let q=solve(n,F,10000000);if(q.status!=="UNKNOWN")ck(q.status===(extra?"EMPTY":"WITNESS"),"bit PHP");C.bitPHP.push({l,p,n,m:F.length,status:q.status,work:q.work,stats:q.stats})}
// Small explicitly checked expansion controls (not an asymptotic family).
C.expansion=[];
for(let v of [8,12,16]){let E=seq(v).map(i=>[i,(i+1)%v]);for(let i=0;i<v/2;i++)E.push([i,i+v/2]);let minNum=v,minDen=1;for(let x=1;x<1<<v;x++){let k=0;for(let y=x;y;y&=y-1)k++;if(k>v/2)continue;let b=E.filter(([i,j])=>((x>>i)^(x>>j))&1).length;if(b*minDen<minNum*k){minNum=b;minDen=k}}
for(let odd of [0,1]){let F=seq(v).flatMap(i=>clauses(E.flatMap((e,j)=>e.includes(i)?[j+1]:[]),Number(i===0&&odd)));let q=solve(E.length,F,10000000);ck(q.status===(odd?"EMPTY":"WITNESS"),"expansion");C.expansion.push({v,n:E.length,odd,edgeExpansion:[minNum,minDen],status:q.status,work:q.work})}}
return {status:"PASS",counts:C,scope:"bounded mixed affine/Hall/clause/split and deletion-free RUP; unknown retained"}
}
// JSON stdin: {"n":..., "F":[...], "cap":..., "rows": optional proposed rows}.
// --verify independently replays {"n":..., "F":..., "cap":..., "receipt":...}.
if(typeof module!=="undefined"){
 module.exports=mixedKernel();
 if(require.main===module){
  if(process.argv[2]==="--packed-seed-campaign")console.log(JSON.stringify(module.exports.packedSeedCampaign()));
  else if(process.argv[2]==="--conflict-cylinder")console.log(JSON.stringify(module.exports.cylinderCampaign()));
  else if(process.argv[2]==="--selected-block")console.log(JSON.stringify(module.exports.selectionCampaign()));
  else if(process.argv[2]==="--transversal-campaign")console.log(JSON.stringify(module.exports.transversalCampaign()));
  else if(process.argv[2]==="--support-archive")console.log(JSON.stringify(module.exports.supportArchiveCampaign()));
  else if(process.argv[2]==="--support-core")console.log(JSON.stringify(module.exports.supportCoreCampaign()));
  else if(process.argv[2]==="--support-demand")console.log(JSON.stringify(module.exports.supportDemandCampaign()));
  else if(process.argv[2]==="--projection-race")console.log(JSON.stringify(module.exports.adaptiveProjectionRaceCampaign()));
  else if(process.argv[2]==="--support-adaptive")console.log(JSON.stringify(module.exports.adaptiveProductiveCampaign()));
  else if(process.argv[2]==="--support-projected-policy")console.log(JSON.stringify(module.exports.projectedProductiveCampaign()));
  else if(process.argv[2]==="--support-projection")console.log(JSON.stringify(module.exports.supportProjectionCampaign()));
  else if(process.argv[2]==="--support-antichain-reverse")console.log(JSON.stringify(module.exports.supportAntichainReverseCampaign()));
  else if(process.argv[2]==="--support-core-index")console.log(JSON.stringify(module.exports.supportCoreIndexCampaign()));
  else if(process.argv[2]==="--component-productive")console.log(JSON.stringify(module.exports.componentProductiveCampaign()));
  else if(process.argv[2]==="--component-incremental")console.log(JSON.stringify(module.exports.componentIncrementalCampaign()));
  else if(process.argv[2]==="--repair-cube")console.log(JSON.stringify(module.exports.repairCubeCampaign()));
  else if(process.argv[2]==="--break-heldout")console.log(JSON.stringify(module.exports.breakHeldoutCampaign()));
  else if(process.argv[2]==="--walsh-block")console.log(JSON.stringify(module.exports.walshBlockCampaign()));
  else if(process.argv[2]==="--compact-replay")console.log(JSON.stringify(module.exports.compactReplayCampaign()));
  else if(process.argv[2]==="--exponential-guard")console.log(JSON.stringify(module.exports.exponentialGuardCampaign()));
  else if(process.argv[2]==="--factored-campaign")console.log(JSON.stringify(module.exports.factoredCampaign()));
  else if(process.argv[2]==="--wide-boundary")console.log(JSON.stringify(module.exports.wideBoundaryCampaign()));
  else if(process.argv[2]==="--switching-campaign")console.log(JSON.stringify(module.exports.switchingCampaign()));
  else if(process.argv[2]==="--binary-completion")console.log(JSON.stringify(module.exports.binaryCompletionCampaign()));
  else if(process.argv[2]==="--forest-campaign")console.log(JSON.stringify(module.exports.forestCampaign()));
  else if(process.argv[2]==="--demand-split")console.log(JSON.stringify(module.exports.demandSplitCampaign()));
  else if(process.argv[2]==="--demand-campaign")console.log(JSON.stringify(module.exports.demandCampaign()));
  else if(process.argv[2]==="--quadratic-graph")console.log(JSON.stringify(module.exports.quadraticGraphCampaign()));
  else if(process.argv[2]==="--flat-campaign")console.log(JSON.stringify(module.exports.flatCampaign()));
  else if(process.argv[2]==="--core-campaign")console.log(JSON.stringify(module.exports.coreCampaign()));
  else if(process.argv[2]==="--joint-campaign")console.log(JSON.stringify(module.exports.jointCampaign()));
  else if(process.argv[2]==="--implication-campaign")console.log(JSON.stringify(module.exports.implicationCampaign()));
  else if(process.argv[2]==="--frontier-campaign")console.log(JSON.stringify(module.exports.frontierCampaign()));
  else if(process.argv[2]==="--no-growth-campaign")console.log(JSON.stringify(module.exports.noGrowthCampaign()));
  else if(process.argv[2]==="--affine-factor-campaign")console.log(JSON.stringify(module.exports.affineFactorCampaign()));
  else if(process.argv[2]==="--factor-projection-campaign")console.log(JSON.stringify(module.exports.factorProjectionCampaign()));
  else if(process.argv[2]==="--projection-campaign")console.log(JSON.stringify(module.exports.projectionCampaign()));
  else if(process.argv[2]==="--solve-unit-learned"||process.argv[2]==="--solve-unit-watched"||process.argv[2]==="--solve-unit-sparse"||process.argv[2]==="--verify-unit"||process.argv[2]==="--solve"||process.argv[2]==="--solve-compact"||process.argv[2]==="--solve-geometry"||process.argv[2]==="--verify"||process.argv[2]==="--support-envelope"){
   const q=JSON.parse(require("fs").readFileSync(0,"utf8")),K=module.exports;
   if(!Number.isSafeInteger(q.cap)||q.cap<0)throw Error("invalid cap");
   if(process.argv[2]==="--solve-unit-learned")console.log(JSON.stringify(K.unitGeometrySolve(q.n,q.F,q.cap,"learned")));
   else if(process.argv[2]==="--solve-unit-watched")console.log(JSON.stringify(K.unitGeometrySolve(q.n,q.F,q.cap,"watched")));
   else if(process.argv[2]==="--solve-unit-sparse")console.log(JSON.stringify(K.unitGeometrySolve(q.n,q.F,q.cap,"sparse")));
   else if(process.argv[2]==="--verify-unit"){let B=new K.Work(q.cap);try{console.log(JSON.stringify({status:K.verifyUnit(q.n,q.F,q.receipt,B)?"VERIFIED":"REJECTED",work:q.cap-B.left}))}catch(e){if(!(e instanceof K.Refusal))throw e;console.log(JSON.stringify({status:"UNKNOWN",work:q.cap-B.left}))}}
   else if(process.argv[2]==="--solve")console.log(JSON.stringify(K.solve(q.n,q.F,q.cap,q.rows===undefined?null:q.rows)));
   else if(process.argv[2]==="--solve-compact"){if(q.rows!==undefined)throw Error("compact path extracts its own source rows");console.log(JSON.stringify(K.compactSolve(q.n,q.F,q.cap)))}
   else if(process.argv[2]==="--solve-geometry"){if(q.rows!==undefined)throw Error("geometry extracts original rows");console.log(JSON.stringify(K.geometricSolve(q.n,q.F,q.cap,q.maxDegree??2,q.momentMode??'raw')))}
   else if(process.argv[2]==="--support-envelope")console.log(JSON.stringify(K.enclosureSolve(q.n,q.F,q.cap,q.maxDegree??2,q.momentMode??'dual-indexed',true,q.anchor===undefined?null:BigInt(q.anchor))));
   else {let B=new K.Work(q.cap);try{console.log(JSON.stringify({status:K.verify(q.n,q.F,q.receipt,B)?"VERIFIED":"REJECTED",work:q.cap-B.left}))}catch(e){if(!(e instanceof K.Refusal))throw e;console.log(JSON.stringify({status:"UNKNOWN",work:q.cap-B.left}))}}
  }else console.log(JSON.stringify(mixedCampaign(),null,2));
 }
}
