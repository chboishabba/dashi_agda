'use strict';
// Johl Brown / DASHI. Source-owned hypersimplex chart and exact query pull.
// Classical mixed-radix / binomial ranking and finite separator DP.
const ck=(v,m)=>{if(!v)throw Error(m)};
function chart(n,C,k,pay=()=>{},admittedRows=null){
 ck(Number.isSafeInteger(n)&&n>=0&&Number.isSafeInteger(k)&&k>=0&&k<=C.length,"chart scope");
 let post=Array.from({length:n},()=>[]),used=new Uint8Array(C.length),anchors=[],groups=[];
 pay(n+C.length);for(let i=0;i<C.length;i++){ck(C[i].length&&new Set(C[i]).size===C[i].length,"column");for(let r of C[i]){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");post[r].push(i)}}
 let avail=new Uint8Array(n).fill(1);if(admittedRows!==null)for(let r=0;r<n;r++){pay();if(!admittedRows.has(r))avail[r]=0}
 for(;;){let a=-1,best=Infinity;for(let r=0;r<n;r++){pay();if(!avail[r]||!post[r].length)continue;let s=new Set();for(let i of post[r])for(let q of C[i]){pay();if(avail[q])s.add(q)}if(s.size<best){best=s.size;a=r}}
  if(a<0)break;anchors.push(a);groups.push(post[a]);for(let i of post[a]){pay();ck(!used[i],"disjoint anchor support");used[i]=1;for(let q of C[i]){pay();avail[q]=0}}
 }
 let free=[];for(let i=0;i<C.length;i++){pay();if(!used[i])free.push(i)}return {n,C,k,anchors,groups,free,weight:k-anchors.length}
}
function pull(A,query,cap=1000000,maxStates=65536,externalPay=()=>{}){
 ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(maxStates)&&maxStates>=1,"pull cap");
 let w=0,stop=Symbol(),pay=(n=1)=>{if(n>cap-w)throw stop;externalPay(n);w+=n},memo=new Map(),bin=new Map(),W=1+Math.ceil((A.n+A.C.length)/32);
 function choose(n,k){pay(W);if(k<0||k>n)return 0n;k=Math.min(k,n-k);let key=n+":"+k;if(bin.has(key))return bin.get(key);let z=1n;for(let j=1;j<=k;j++){pay(W);z=z*BigInt(n-j+1)/BigInt(j)}bin.set(key,z);return z}
 try{
  ck(new Set(query).size===query.length&&query.every(r=>Number.isInteger(r)&&r>=0&&r<A.n&&!A.anchors.includes(r)),"query");
  let pos=new Map(query.map((r,j)=>[r,j])),all=(1n<<BigInt(query.length))-1n,signature=A.C.map(c=>{let m=0n;for(let r of c){pay(W);if(pos.has(r))m|=1n<<BigInt(pos.get(r))}return m}),F=[],rest=[];
  for(let g of A.groups){pay(g.length);F.push(g.map(i=>[i,signature[i],0]))}
  let buckets=new Map();
  for(let i of A.free){pay(W);let s=signature[i];if(s){if(!buckets.has(s))buckets.set(s,[[-1,0n,0]]);buckets.get(s).push([i,s,1])}else rest.push(i)}
  F.push(...buckets.values());
  // Each nonzero signature bucket can select at most one original
  // column. Retain all IDs for unranking; retire a query row precisely
  // after its last original supporting factor.
  let support=F.map(f=>f.reduce((a,[,s])=>{pay(W);return a|s},0n));
  // Move independent factors to the end; coupled factors ordered by
  // original queried row order, without synthetic generator labels.
  let order=F.map((_,i)=>i);order.sort((a,b)=>{pay(W);let x=support[a]&-support[a],y=support[b]&-support[b];return !x?(!y?a-b:1):!y?-1:x<y?-1:x>y?1:a-b});
  F=order.map(i=>F[i]);support=order.map(i=>support[i]);
  let ret=Array(F.length),future=0n;for(let j=F.length-1;j>=0;j--){pay(W);ret[j]=support[j]&~future;future|=support[j]}
  function advance(j,m,s){pay(W);let c=m|s;return (m&s)||(ret[j]&~c)?null:c&~ret[j]}
  function count(j,m,k){pay(W);if(k<0)return 0n;if(j===F.length)return m===0n?choose(rest.length,k):0n;
   let key=j+":"+m+":"+k;if(memo.has(key))return memo.get(key);if(memo.size>=maxStates)throw stop;
   let z=0n;for(let [i,s,c] of F[j]){pay(W);let next=advance(j,m,s);if(next!==null)z+=count(j+1,next,k-c)}if(memo.size>=maxStates)throw stop;memo.set(key,z);return z}
  let total=future===all?count(0,0n,A.weight):0n;
  function unrank(q){try{ck(typeof q==="bigint"&&q>=0n&&q<total,"address");let m=0n,k=A.weight,out=[];
   for(let j=0;j<F.length;j++){let hit=false;for(let [i,s,c] of F[j]){pay(W);let next=advance(j,m,s);if(next===null)continue;let z=count(j+1,next,k-c);if(q<z){if(i>=0)out.push(i);m=next;k-=c;hit=true;break}q-=z}ck(hit,"factor")}
   let mass=choose(rest.length,k);for(let j=0;j<rest.length&&k;j++){pay(W);let z=mass*BigInt(k)/BigInt(rest.length-j);if(q<z){out.push(rest[j]);k--;mass=z}else{q-=z;mass-=z}}
   ck(k===0&&q===0n&&out.length===A.k,"combination");return {status:"POINT",out:out.sort((a,b)=>{pay();return a-b})}
  }catch(e){if(e===stop)return {status:"UNKNOWN"};throw e}}
  function rank(out){try{let S=new Set(out),q=0n,m=0n,k=A.weight,used=0;pay(out.length);ck(out.length===A.k&&S.size===out.length,"rank input");for(let j=0;j<F.length;j++){let ids=F[j].filter(([i])=>{pay();return i>=0&&S.has(i)});ck(ids.length<=1,"rank occupancy");let target=ids.length?ids[0][0]:-1,hit=false;for(let [i,s,c] of F[j]){pay(W);let next=advance(j,m,s);if(next===null)continue;if(i===target){m=next;k-=c;used+=Number(i>=0);hit=true;break}q+=count(j+1,next,k-c)}ck(hit,"rank factor")}
   let mass=choose(rest.length,k);for(let j=0;j<rest.length&&k;j++){pay(W);let z=mass*BigInt(k)/BigInt(rest.length-j);if(S.has(rest[j])){used++;k--;mass=z}else{q+=z;mass-=z}}
   ck(k===0&&used===out.length&&m===0n&&q<total,"rank original");return {status:"RANK",rank:q}
  }catch(e){if(e===stop)return {status:"UNKNOWN"};throw e}}
  return {status:"PULLED",total,states:memo.size,work:()=>w,unrank,rank}
 }catch(e){if(e===stop)return {status:"UNKNOWN",states:memo.size,work:()=>w};throw e}
}

function witness(n,C,cap,externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v};
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0,"witness cap");
  if(n%3||C.some(c=>c.length!==3))return {status:"UNKNOWN",work};
  if(n/3>C.length)return {status:"UNKNOWN",work};
  let A=chart(n,C,n/3,pay),query=[];for(let r=0;r<n;r++){pay();if(!A.anchors.includes(r))query.push(r)}
  let z=pull(A,query,cap-work,65536,pay);if(z.status!=="PULLED"||z.total===0n)return {status:"UNKNOWN",work,anchors:A.anchors.length,states:z.states};
  let a=z.unrank(0n);if(a.status!=="POINT")return {status:"UNKNOWN",work,anchors:A.anchors.length,states:z.states};
  let paid=new Uint32Array(n);pay(n);for(let i of a.out)for(let r of C[i]){pay();paid[r]++}for(let r of paid){pay();ck(r===1,"original full pull replay")}
  return {status:"WITNESS",work,anchors:A.anchors.length,states:z.states,chosen:a.out}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work};throw e}
}

function campaign(){
 let seed=369711,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,assignments:0,points:0,empty:0,short:0};
 for(let t=0;t<400;t++){let n=1+rnd(7),m=1+rnd(10),k=rnd(m+1),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,r)=>r).filter(r=>b>>r&1)}),A=chart(n,C,k),q=Array.from({length:n},(_,r)=>r).filter(r=>!A.anchors.includes(r)&&rnd(2)),R=pull(A,q,1e7),H=new Set();
  for(let x=0;x<2**m;x++){S.assignments++;let out=Array.from({length:m},(_,i)=>i).filter(i=>x>>i&1);if(out.length===k&&A.anchors.concat(q).every(r=>out.filter(i=>C[i].includes(r)).length===1))H.add(out.join(","))}
  ck(R.status==="PULLED"&&R.total===BigInt(H.size),"count");let initial=R.work();for(let i=0n;i<R.total;i++){let z=R.unrank(i);ck(z.status==="POINT"&&H.delete(z.out.join(","))&&R.rank(z.out).rank===i,"point");S.points++}ck(!H.size,"complete");S.sources++;S.empty+=Number(!R.total);
  if(t%5===0&&initial){ck(pull(A,q,initial-1).status==="UNKNOWN","cap");S.short++}
 }return S
}

function wideCampaign(){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},results=[];
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}ck(block,"regular generator");for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}if(n!==192)continue;
 let discovery=0,A=chart(n,C,64,(v=1)=>discovery+=v),q=Array.from({length:n},(_,i)=>i).filter(r=>!A.anchors.includes(r)),pulls=[];
 for(let size of [0,3,6,9,12]){let z=pull(A,q.slice(0,size),1000000),o={size,status:z.status,work:z.work(),states:z.states};if(z.status==="PULLED"){o.bits=z.total>1n?(z.total-1n).toString(2).length:0;o.count=String(z.total);o.points=0;if(z.total){for(let i of [0n,z.total/2n,z.total-1n]){let x=z.unrank(i);if(x.status==="POINT"){ck(A.anchors.concat(q.slice(0,size)).every(r=>x.out.filter(j=>C[j].includes(r)).length===1),"wide replay");let rr=z.rank(x.out);if(rr.status==="RANK"){ck(rr.rank===i,"wide inverse");o.points++}}}}o.work=z.work()}pulls.push(o)}
 results.push({d,t,anchors:A.anchors.length,free:A.free.length,discovery,pulls})
 }return results
}

module.exports={chart,pull,witness,campaign,wideCampaign};
if(require.main===module)console.log(JSON.stringify({small:campaign(),wide:wideCampaign()}));
