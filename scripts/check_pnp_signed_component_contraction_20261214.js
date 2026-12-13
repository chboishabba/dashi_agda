'use strict';
// Johl Brown / DASHI. Exact min-plus contraction of disjoint source
// factor relations. Donor: dashiCORE x369_junction_learning.rs
// (3e890a516a55), compatible join and retained minimizing choice.
// Classical variable elimination / min-plus DP; no general width bound.
const Rank=require("./check_pnp_ranked_fibre_pull_20261213.js");
const Transport=require("./check_pnp_collective_fibre_transport_20261213.js");
const ck=(v,m)=>{if(!v)throw Error(m)};
function contract(S,x,region,cap=1000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},peak=0,joins=0,steps=0,stored=0;
 const {A,F}=S,W=1+Math.ceil((A.n+A.C.length)/32),limit=opt.states??8192;
 const result=(status,extra={})=>({status,work,peak,joins,steps,stored,...extra});
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(limit)&&limit>0,"cap");
  let baseline=Transport.counts(A,x);pay(A.n+A.C.length+baseline.k);
  ck(baseline.k===A.k&&A.anchors.every(r=>baseline.a[r]===1),"source point");
  let uniform=A.C.every(c=>c.length===3)&&A.n===3*A.k;pay(A.C.length);
  let outside=x,weight=A.k,owed=Array(A.n).fill(1);pay(A.n);
  let old=new Map();
  for(let j=0;j<F.length;j++){let hit=-1,nh=0;for(let [i] of F[j]){pay(W);if(i>=0&&x>>BigInt(i)&1n){hit=i;nh++}}ck(j<A.groups.length?nh===1:nh<=1,"original factor");old.set(j,hit);
   if(!region.has(j)&&hit>=0){weight--;for(let r of A.C[hit]){pay();owed[r]--}}
   else if(region.has(j)&&hit>=0)outside^=1n<<BigInt(hit);
  }
  let todo=0n,zero=0n;for(let r=0;r<A.n;r++){pay(W);if(owed[r]<0)return result("REFUSED",{reason:"outside overpayment"});if(owed[r]===1)todo|=1n<<BigInt(r);else zero|=1n<<BigInt(r)}
  if(weight<0)return result("REFUSED",{reason:"outside weight"});
  let bits=Array.from({length:A.n},(_,r)=>1n<<BigInt(r)),ordinal=new Map(bits.map((b,i)=>[b,i])),post=Array.from({length:A.n},()=>new Set()),active=new Map(),constants=[],nextId=0;
  function forbits(m,fn){while(m){pay(W);let b=m&-m;m^=b;fn(ordinal.get(b),b)}}
  function put(M,a){pay(W);let key=a.mask+":"+a.w,p=M.get(key);if(!p||a.cost<p.cost){if(!p&&M.size>=limit)throw stop;M.set(key,a)}}
  function insert(M){if(!M.size)return false;let scope=0n;for(let a of M.values()){pay(W);scope|=a.mask}peak=Math.max(peak,M.size);stored+=M.size;
   if(!scope){constants.push(M);return true}let id=nextId++;active.set(id,{M,scope});forbits(scope,r=>post[r].add(id));return true}
  function remove(id){let q=active.get(id);ck(q,"owner");forbits(q.scope,r=>post[r].delete(id));active.delete(id);return q}
  for(let j of region){pay();ck(Number.isInteger(j)&&j>=0&&j<F.length,"region factor");let M=new Map();
   for(let [i] of F[j]){let mask=0n;if(i>=0)for(let r of A.C[i]){pay(W);mask|=bits[r]}if(mask&zero)continue;
    put(M,{mask,w:uniform?0:Number(i>=0),cost:Number(i!==old.get(j)),trace:i<0?0n:1n<<BigInt(i)})
   }if(!insert(M))return result("REFUSED",{reason:"empty factor"});
  }
  while(todo){
   let row=-1,best=Infinity,ties=Infinity;
   forbits(todo,r=>{let ids=post[r];if(!ids.size){row=r;best=-1;return}if(best<0)return;let estimate=1,scope=0n;for(let id of ids){pay(W);let f=active.get(id);estimate=Math.min(1e15,estimate*f.M.size);scope|=f.scope}let size=ids.size;if(estimate<best||estimate===best&&size<ties){row=r;best=estimate;ties=size}});
   if(best<0)return result("REFUSED",{reason:"unpaid row"});
   let ids=[...post[row]],idset=new Set(ids),scope=0n;for(let id of ids){pay(W);scope|=active.get(id).scope}
   let retire=0n;forbits(scope,(r,b)=>{let all=true;for(let id of post[r]){pay();if(!idset.has(id)){all=false;break}}if(all)retire|=b});
   ck(retire&bits[row],"retirement");
   let bucket=ids.map(remove);bucket.sort((a,b)=>{pay();return a.M.size-b.M.size});
   // At each contraction merge only disjoint positive payments. Exact
   // absolute payments equal signed residuals after translating by x.
   // Retire internal rows as soon as their last factor is consumed.
   let future=Array(bucket.length),rem=0n;for(let j=bucket.length-1;j>=0;j--){pay(W);future[j]=rem;rem|=bucket[j].scope}
   let D=new Map([["0:0",{mask:0n,w:0,cost:0,trace:0n}]]),liveRet=retire;
   for(let j=0;j<bucket.length;j++){
    let N=new Map(),due=liveRet&~future[j];liveRet&=~due;
    for(let a of D.values())for(let b of bucket[j].M.values()){
     pay(W);joins++;if(a.mask&b.mask)continue;let mask=a.mask|b.mask;if(due&~mask)continue;let w=a.w+b.w;if(!uniform&&w>weight)continue;
     put(N,{mask:mask&~due,w,cost:a.cost+b.cost,trace:a.trace|b.trace})
    }
    D=N;peak=Math.max(peak,D.size);if(!D.size)return result("REFUSED",{reason:"empty exact contraction"});
   }
   ck(!liveRet,"retirement consumed");todo&=~retire;steps++;insert(D)
  }
  ck(!active.size,"remaining live payment");let D=new Map([["0:0",{mask:0n,w:0,cost:0,trace:0n}]]);
  for(let M of constants){let N=new Map();for(let a of D.values())for(let b of M.values()){pay(W);joins++;let w=a.w+b.w;if(!uniform&&w>weight)continue;put(N,{mask:0n,w,cost:a.cost+b.cost,trace:a.trace|b.trace})}D=N;if(!D.size)return result("REFUSED",{reason:"weight"});peak=Math.max(peak,D.size)}
  let best=D.get("0:"+(uniform?0:weight));if(!best)return result("REFUSED",{reason:"weight"});
  let y=outside|best.trace,z=Transport.counts(A,y);pay(A.n+A.C.length+z.k);ck(z.k===A.k&&z.a.every(v=>v===1),"original full replay");
  for(let j=0;j<F.length;j++)if(!region.has(j))for(let [i] of F[j])if(i>=0){pay(W);ck(((x^y)>>BigInt(i)&1n)===0n,"exterior replay")}
  return result("POINT",{x:y,cost:best.cost})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function campaign(){
 let seed=369142,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,queries:0,hits:0,refused:0,caps:0,joins:0,peak:0};
 for(let t=0;t<1000;t++){let n=2+rnd(6),m=1+rnd(10),k=rnd(m+1),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,r)=>r).filter(r=>b>>r&1)}),A=Rank.chart(n,C,k),S=Transport.source(A),H=[];
  for(let x=0;x<2**m;x++){T.assignments++;let q=Transport.counts(A,BigInt(x));if(q.k===k&&A.anchors.every(r=>q.a[r]===1))H.push({x:BigInt(x),valid:q.a.every(v=>v===1)})}
  if(!H.length)continue;let x=H[rnd(H.length)].x,region=new Set(S.F.map((_,j)=>j).filter(()=>rnd(3)!==0)),best=Infinity;
  for(let q of H){if(!q.valid)continue;let d=new Set();for(let i=0;i<m;i++)if((q.x^x)>>BigInt(i)&1n)d.add(S.owner[i]);if([...d].every(j=>region.has(j)))best=Math.min(best,d.size)}
  let z=contract(S,x,region,1e7,{states:65536});ck(z.status!=="UNKNOWN"&&(z.status==="POINT")===(best<Infinity),"exact contraction completeness");
  if(z.status==="POINT"){ck(z.cost===best,"minimum distance");T.hits++}else T.refused++;
  if(z.work>0){ck(contract(S,x,region,z.work-1,{states:65536}).status==="UNKNOWN","short cap");T.caps++}
  T.queries++;T.sources++;T.joins+=z.joins;T.peak=Math.max(T.peak,z.peak)
 }return T
}
module.exports={contract,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
