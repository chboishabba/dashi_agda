'use strict';
// Johl Brown / DASHI. Original source-factor local transport. Classical
// finite separator DP and exact-cover exchange; no universal clock.
const ck=(p,m)=>{if(!p)throw Error(m)};
const Ranked=require("./check_pnp_ranked_fibre_pull_20261213.js");
function source(A,pay=()=>{}){
 const F=A.groups.map(g=>g.map(i=>[i,0])).concat(A.free.map(i=>[[-1,0],[i,1]])),post=Array.from({length:A.n},()=>new Set()),owner=Array(A.C.length).fill(-1);pay(F.length+A.n+A.C.length);
 for(let j=0;j<F.length;j++)for(let [i] of F[j]){pay();if(i<0)continue;ck(owner[i]<0,"factor owner");owner[i]=j;for(let r of A.C[i]){pay();post[r].add(j)}}
 ck(owner.every(j=>j>=0),"owner coverage");return {A,F,post,owner}
}
// Region contains complete source factors, and all factors incident
// to target. Preserve previous shared payments and local free weight.
// Parent is an overapproximation of globally admissible local states.
function relation(S,prior,target,region,cap=100000,maxStates=4096,externalPay=()=>{},point=null){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v};
 let {A,F,post}=S,W=1+Math.ceil((A.n+A.C.length)/32);
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(maxStates)&&maxStates>0,"cap");
  ck(!prior.has(target)&&!A.anchors.includes(target)&&[...post[target]].every(j=>region.has(j)),"target footprint");
  let touched=new Set(),insideFree=0;for(let j of region){pay();ck(j>=0&&j<F.length,"factor");if(j>=A.groups.length)insideFree++;for(let [i] of F[j])if(i>=0)for(let r of A.C[i]){pay();if(prior.has(r))touched.add(r)}}
  let rows=[...touched].sort((a,b)=>{pay();return a-b}),idx=new Map(rows.map((r,j)=>[r,j])),privateMask=0n,shared=0n;
  for(let r of rows){let local=true;for(let j of post[r]){pay();if(!region.has(j))local=false}let b=1n<<BigInt(idx.get(r));if(local)privateMask|=b;else shared|=b}
  let lo=Math.max(0,A.weight-(A.free.length-insideFree)),hi=Math.min(A.weight,insideFree),retireMask=privateMask,desired=null;
  if(point!==null){let mask=0n,w=0;for(let j of region){let hits=0;for(let [i,c] of F[j]){pay(W);if(i<0||!(point>>BigInt(i)&1n))continue;hits++;w+=c;for(let r of A.C[i])if(idx.has(r)){pay(W);let b=1n<<BigInt(idx.get(r));ck(!(mask&b),"point prior overlap");mask|=b}}ck(j<A.groups.length?hits===1:hits<=1,"point factor")}ck((mask&privateMask)===privateMask&&w>=lo&&w<=hi,"point context");desired=mask;retireMask=mask;lo=hi=w}
  let factors=[];
  for(let j of region){let choices=new Map(),support=0n;for(let [i,w] of F[j]){let mask=0n,t=0;if(i>=0)for(let r of A.C[i]){pay(W);if(idx.has(r))mask|=1n<<BigInt(idx.get(r));if(r===target)t=1}
   if(desired!==null&&(mask&~desired))continue;let key=mask+":"+w+":"+t;pay(W);if(!choices.has(key))choices.set(key,{i,w,mask,t});support|=mask}
   factors.push({j,choices:[...choices.values()],support})
  }
  factors.sort((a,b)=>{pay(W);let x=a.support&-a.support,y=b.support&-b.support;return x<y?-1:x>y?1:a.j-b.j});
  let future=0n;for(let j=factors.length-1;j>=0;j--){pay(W);let a=factors[j];a.ret=a.support&~future&retireMask;future|=a.support}
  let D=new Map([["0:0:0",{mask:0n,w:0,t:0,x:0n}]]),peak=1;if(retireMask&~future)D.clear();
  for(let a of factors){let N=new Map();for(let p of D.values())for(let c of a.choices){pay(W);if(p.mask&c.mask||p.w+c.w>hi)continue;let m=p.mask|c.mask;if(a.ret&~m)continue;m&=~a.ret;let w=p.w+c.w,t=Math.min(2,p.t+c.t),key=m+":"+w+":"+t;if(desired!==null&&t===2)continue;
   if(!N.has(key)){if(N.size>=maxStates)throw stop;N.set(key,{mask:m,w,t,x:p.x|(c.i<0?0n:1n<<BigInt(c.i))})}
  }D=N;peak=Math.max(peak,D.size)}
  let P=new Set(),Q=new Map();for(let p of D.values()){pay(W);if(p.w<lo)continue;let key=(desired===null?p.mask:(desired&shared))+":"+p.w;P.add(key);if(p.t===1)Q.set(key,p.x)}
  let productive=desired===null,missing=0;for(let key of P){pay();if(!Q.has(key)){productive=false;missing++}}
  // Preserve all exterior columns; local values are recovered from
  // the exact same prior payment and local free-weight signature.
  function reopen(x){try{if(point!==null&&x!==point)return {status:"UNKNOWN"};let mask=0n,w=0,local=0n;for(let j of region){let hits=0;for(let [i,c] of F[j]){pay(W);if(i<0)continue;let b=1n<<BigInt(i);if(!(x&b))continue;hits++;local|=b;w+=c;for(let r of A.C[i]){pay(W);if(idx.has(r)){let z=1n<<BigInt(idx.get(r));ck(!(mask&z),"prior overlap");mask|=z}}}ck(j<A.groups.length?hits===1:hits<=1,"point factor")}
   ck((mask&privateMask)===privateMask&&w>=lo&&w<=hi,"prior signature");let z=Q.get((mask&shared)+":"+w);if(z===undefined)return {status:"UNKNOWN"};return {status:"POINT",x:(x^local)|z}
  }catch(e){if(e===stop)return {status:"UNKNOWN"};throw e}}
  return {status:"PROFILE",conditioned:point!==null,productive,inhabited:P.size>0,parent:P.size,child:Q.size,missing,peak,work:()=>work,reopen}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work:()=>work};throw e}
}
function counts(A,x){let a=Array(A.n).fill(0),k=0;for(let i=0;i<A.C.length;i++)if(x>>BigInt(i)&1n){k++;for(let r of A.C[i])a[r]++}return {a,k}}
function campaign(){
 let seed=739369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,profiles:0,productive:0,productiveInhabited:0,reopens:0,pointOnly:0,caps:0};
 for(let t=0;t<800;t++){let n=2+rnd(7),m=1+rnd(10),k=rnd(m+1),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,r)=>r).filter(r=>b>>r&1)}),A=Ranked.chart(n,C,k),S=source(A),remaining=Array.from({length:n},(_,i)=>i).filter(r=>!A.anchors.includes(r));if(!remaining.length)continue;
 let target=remaining[rnd(remaining.length)],prior=new Set(remaining.filter(r=>r!==target&&rnd(2))),region=new Set(S.post[target]);for(let j=0;j<S.F.length;j++)if(rnd(3)===0)region.add(j);
 let z=relation(S,prior,target,region,1e7,65536);ck(z.status==="PROFILE","small profile");let initial=z.work(),H=[];
 for(let x=0;x<2**m;x++){T.assignments++;let b=BigInt(x),{a,k:w}=counts(A,b);if(w!==k||!A.anchors.concat([...prior]).every(r=>a[r]===1))continue;H.push(b);let p=z.reopen(b),c=relation(S,prior,target,region,1e7,65536,()=>{},b);ck(c.status==="PROFILE"&&c.conditioned&&!c.productive,"conditioned scope");let q=c.reopen(b);ck((q.status==="POINT")===(p.status==="POINT"),"conditional image");if(q.status==="POINT"){let v=counts(A,q.x);ck(v.k===k&&A.anchors.concat([...prior],target).every(r=>v.a[r]===1),"conditional replay")}if(p.status==="POINT"){let v=counts(A,p.x);ck(v.k===k&&A.anchors.concat([...prior],target).every(r=>v.a[r]===1),"original reopen");for(let i=0;i<m;i++)if(!region.has(S.owner[i]))ck((p.x>>BigInt(i)&1n)===(b>>BigInt(i)&1n),"exterior unchanged");T.reopens++;if(!z.productive)T.pointOnly++}else ck(!z.productive,"universal false refusal")}
 if(z.productive&&H.length)T.productiveInhabited++;T.productive+=z.productive;T.profiles++;T.sources++;
 if(t%5===0&&initial){ck(relation(S,prior,target,region,initial-1,65536).status==="UNKNOWN","cap");T.caps++}
 }return T
}
module.exports={source,relation,counts,campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
