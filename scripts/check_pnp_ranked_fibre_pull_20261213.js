'use strict';
// Johl Brown / DASHI. Source-owned hypersimplex chart and exact query pull.
// Classical mixed-radix / binomial ranking and finite separator DP.
const ck=(v,m)=>{if(!v)throw Error(m)};
function chart(n,C,k,pay=()=>{}){
 let post=Array.from({length:n},()=>[]),used=new Uint8Array(C.length),anchors=[],groups=[];
 pay(n+C.length);for(let i=0;i<C.length;i++){ck(C[i].length&&new Set(C[i]).size===C[i].length,"column");for(let r of C[i]){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");post[r].push(i)}}
 let avail=new Uint8Array(n).fill(1);
 for(;;){let a=-1,best=Infinity;for(let r=0;r<n;r++){pay();if(!avail[r]||!post[r].length)continue;let s=new Set();for(let i of post[r])for(let q of C[i]){pay();if(avail[q])s.add(q)}if(s.size<best){best=s.size;a=r}}
  if(a<0)break;anchors.push(a);groups.push(post[a]);for(let i of post[a]){pay();ck(!used[i],"disjoint anchor support");used[i]=1;for(let q of C[i]){pay();avail[q]=0}}
 }
 let free=[];for(let i=0;i<C.length;i++){pay();if(!used[i])free.push(i)}return {n,C,k,anchors,groups,free,weight:k-anchors.length}
}
function pull(A,query,cap=1000000,maxStates=65536){
 let w=0,stop=Symbol(),pay=(n=1)=>{if(n>cap-w)throw stop;w+=n},memo=new Map(),bin=new Map(),W=1+Math.ceil((A.n+A.C.length)/32);
 function choose(n,k){pay(W);if(k<0||k>n)return 0n;k=Math.min(k,n-k);let key=n+":"+k;if(bin.has(key))return bin.get(key);let z=1n;for(let j=1;j<=k;j++){pay(W);z=z*BigInt(n-j+1)/BigInt(j)}bin.set(key,z);return z}
 try{
  ck(new Set(query).size===query.length&&query.every(r=>Number.isInteger(r)&&r>=0&&r<A.n&&!A.anchors.includes(r)),"query");
  let pos=new Map(query.map((r,j)=>[r,j])),all=(1n<<BigInt(query.length))-1n,signature=A.C.map(c=>{let m=0n;for(let r of c){pay(W);if(pos.has(r))m|=1n<<BigInt(pos.get(r))}return m}),F=[],rest=[];
  for(let g of A.groups){pay(g.length);F.push(g.map(i=>[i,signature[i],0]))}
  for(let i of A.free){pay();if(signature[i])F.push([[-1,0n,0],[i,signature[i],1]]);else rest.push(i)}
  function count(j,m,k){pay(W);if(k<0)return 0n;if(j===F.length)return m===all?choose(rest.length,k):0n;
   let key=j+":"+m+":"+k;if(memo.has(key))return memo.get(key);if(memo.size>=maxStates)throw stop;
   let z=0n;for(let [i,s,c] of F[j]){pay(W);if(!(s&m))z+=count(j+1,m|s,k-c)}if(memo.size>=maxStates)throw stop;memo.set(key,z);return z}
  let total=count(0,0n,A.weight);
  function unrank(q){try{ck(typeof q==="bigint"&&q>=0n&&q<total,"address");let m=0n,k=A.weight,out=[];
   for(let j=0;j<F.length;j++){let hit=false;for(let [i,s,c] of F[j]){pay(W);if(m&s)continue;let z=count(j+1,m|s,k-c);if(q<z){if(i>=0)out.push(i);m|=s;k-=c;hit=true;break}q-=z}ck(hit,"factor")}
   for(let j=0;j<rest.length&&k;j++){let z=choose(rest.length-j-1,k-1);if(q<z){out.push(rest[j]);k--}else q-=z}
   ck(k===0&&q===0n&&out.length===A.k,"combination");return {status:"POINT",out:out.sort((a,b)=>{pay();return a-b})}
  }catch(e){if(e===stop)return {status:"UNKNOWN"};throw e}}
  return {status:"PULLED",total,states:memo.size,work:()=>w,unrank}
 }catch(e){if(e===stop)return {status:"UNKNOWN",states:memo.size,work:()=>w};throw e}
}
function campaign(){
 let seed=369711,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,assignments:0,points:0,empty:0,short:0};
 for(let t=0;t<400;t++){let n=1+rnd(7),m=1+rnd(10),k=rnd(m+1),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,r)=>r).filter(r=>b>>r&1)}),A=chart(n,C,k),q=Array.from({length:n},(_,r)=>r).filter(r=>!A.anchors.includes(r)&&rnd(2)),R=pull(A,q,1e7),H=new Set();
  for(let x=0;x<2**m;x++){S.assignments++;let out=Array.from({length:m},(_,i)=>i).filter(i=>x>>i&1);if(out.length===k&&A.anchors.concat(q).every(r=>out.filter(i=>C[i].includes(r)).length===1))H.add(out.join(","))}
  ck(R.status==="PULLED"&&R.total===BigInt(H.size),"count");let initial=R.work();for(let i=0n;i<R.total;i++){let z=R.unrank(i);ck(z.status==="POINT"&&H.delete(z.out.join(",")),"point");S.points++}ck(!H.size,"complete");S.sources++;S.empty+=Number(!R.total);
  if(t%5===0&&initial){ck(pull(A,q,initial-1).status==="UNKNOWN","cap");S.short++}
 }return S
}
module.exports={chart,pull,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
