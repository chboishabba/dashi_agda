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

function acquire(n,C,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},prior=new Set(),bestBad=n,repairs=0,attempts=0,certificates=0,refusals=0,peak=0,anchors=0,initialBad=null;
 let mode=opt.mode??"point",localCap=opt.localCap??60000;
 const result=(status,extra={})=>({status,mode,work,anchors,initialBad,bestBad,protected:prior.size,repairs,attempts,certificates,refusals,peak,...extra});
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(localCap)&&localCap>0&&["universal","point","monotone"].includes(mode),"acquisition policy");
  if(n%3||n/3>C.length||C.some(c=>c.length!==3))return result("UNKNOWN");
  let A=Ranked.chart(n,C,n/3,pay),S=source(A,pay),W=1+Math.ceil((n+C.length)/32);anchors=A.anchors.length;
  if(A.weight<0||A.weight>A.free.length)return result("UNKNOWN");
  let x=0n,a=Array(n).fill(0);pay(n);
  function install(i){pay(W);x|=1n<<BigInt(i);for(let r of C[i]){pay();a[r]++}}
  function score(i){let z=0;for(let r of C[i]){pay();z+=a[r]===0?2:a[r]===1?-3:-1}return z}
  function pick(list){let best=-1,s=-Infinity;for(let i of list){pay(W);if(x>>BigInt(i)&1n)continue;let z=score(i);if(z>s){best=i;s=z}}ck(best>=0,"ambient point");install(best)}
  for(let g of A.groups)pick(g);for(let j=0;j<A.weight;j++)pick(A.free);
  function observe(){let b=0;for(let r=0;r<n;r++){pay();if(a[r]!==1)b++;else if(mode==="monotone"&&!A.anchors.includes(r))prior.add(r)}bestBad=Math.min(bestBad,b);return b}
  initialBad=observe();
  let anchor=new Set(A.anchors);
  for(;;){
   if(bestBad===0){let chosen=[];for(let i=0;i<C.length;i++){pay(W);if(x>>BigInt(i)&1n)chosen.push(i)}ck(chosen.length===n/3&&a.every(v=>v===1),"full original replay");return result("WITNESS",{chosen})}
   let targets=[];for(let r=0;r<n;r++){pay();if(anchor.has(r)||prior.has(r)||mode!=="universal"&&a[r]===1)continue;
    let touched=new Set();for(let j of S.post[r])for(let [i] of S.F[j]){pay();if(i>=0)for(let q of C[i]){pay();if(prior.has(q))touched.add(q)}}
    targets.push({r,cost:3*touched.size+S.post[r].size,bad:a[r]!==1})}
   targets.sort((u,v)=>{pay();return u.cost-v.cost||Number(v.bad)-Number(u.bad)||u.r-v.r});
   let advanced=false;
   for(let {r} of targets){
    let D=new Set(S.post[r]);pay(D.size);if(!D.size)continue;
    // Expand only through actual already-paid incidences. One added
    // whole source factor per step; no global synthetic cube labels.
    for(let level=0;level<(opt.growth??3);level++){
     attempts++;let z=relation(S,prior,r,D,Math.min(localCap,cap-work),4096,pay,mode==="universal"?null:x);peak=Math.max(peak,z.peak??0);
     if(z.status==="PROFILE"&&(mode!=="universal"||z.productive&&z.inhabited)){
      let q=z.reopen(x);if(q.status==="POINT"){
       if(mode==="universal")certificates++;if(q.x!==x)repairs++;x=q.x;
       a.fill(0);pay(n);let k=0;for(let i=0;i<C.length;i++){pay(W);if(x>>BigInt(i)&1n){k++;for(let j of C[i]){pay();a[j]++}}}
       ck(k===A.k&&a[r]===1&&[...prior].every(j=>a[j]===1)&&A.anchors.every(j=>a[j]===1),"retained original payments");prior.add(r);observe();advanced=true;break
      }
     }
     refusals++;
     let candidates=new Map();for(let j of D)for(let [i] of S.F[j]){pay();if(i<0)continue;for(let q of C[i]){pay();if(!prior.has(q))continue;for(let v of S.post[q]){pay();if(!D.has(v))candidates.set(v,(candidates.get(v)??0)+1)}}}
     let b=-1,s=-Infinity;for(let [j,v] of candidates){pay();let z=v/(S.F[j].length||1);if(z>s||z===s&&j<b){b=j;s=z}}
     if(b<0)break;D.add(b)
    }
    if(advanced)break;
   }
   if(!advanced)return result("UNKNOWN",{reason:"no admitted local transport"});
  }
 }catch(e){if(e===stop)return result("UNKNOWN",{reason:"budget"});throw e}
}
function wideCampaign(){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},results=[];
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}ck(block,"regular generator");for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}
 let runs=["universal","point","monotone"].map(mode=>acquire(n,C,2000000,{mode}));results.push({n,d,t,runs})
 }return results
}

module.exports={source,relation,counts,campaign,acquire,wideCampaign};
if(require.main===module)console.log(JSON.stringify({small:campaign(),wide:wideCampaign()}));
