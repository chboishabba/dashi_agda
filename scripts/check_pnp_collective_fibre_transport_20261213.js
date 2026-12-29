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


// A demanded signed residual determines which source factor to pull.
// No prechosen region. Every repair of at most depth distinct factors
// has a move of the required sign on any nonzero residual. Induction
// proves bounded completeness; no universal depth/clock bound.
function signedRepair(S,x,prior,target,cap=100000,depth=6,externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},nodes=0,generated=0;
 const {A,F}=S,W=1+Math.ceil((A.C.length+A.n)/32);
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(depth)&&depth>=0,"repair cap");
  let {a,k}=counts(A,x);pay(A.n+A.C.length+3*k);ck(k===A.k&&A.anchors.every(r=>a[r]===1)&&[...prior].every(r=>a[r]===1),"signed original point");
  let targets=Array.isArray(target)?target:[target],required=new Set(prior);for(let r of targets){pay();ck(Number.isInteger(r)&&r>=0&&r<A.n,"repair target");required.add(r)}
  let moves=[],post=Array.from({length:A.n+1},()=>[[],[]]);pay(2*(A.n+1));
  // extra row A.n is exact free-weight conservation, initial residual zero
  a.push(0);
  for(let j=0;j<F.length;j++){
   let old=-1,ow=0;for(let [i,w] of F[j]){pay(W);if(i>=0&&x>>BigInt(i)&1n){ck(old===-1,"old factor");old=i;ow=w}}
   ck(j>=A.groups.length||old>=0,"anchor choice");
   for(let [i,w] of F[j]){pay(W);if(i===old)continue;let d=new Map();if(old>=0)for(let r of A.C[old]){pay();d.set(r,-1)}if(i>=0)for(let r of A.C[i]){pay();d.set(r,(d.get(r)??0)+1)}if(w!==ow)d.set(A.n,w-ow);
    let ds=[...d].filter(([,v])=>v),id=moves.length,mask=(old<0?0n:1n<<BigInt(old))^(i<0?0n:1n<<BigInt(i));pay(ds.length+W);
    moves.push({j,ds,mask});generated++;
    for(let [r,v] of ds){pay();post[r][v>0?1:0].push(id)}
   }
  }
  required.add(A.n);let need=r=>r===A.n?0:1,used=new Uint8Array(F.length),memo=new Set(),bad=new Set();
  function update(r){if(required.has(r)){if(a[r]===need(r))bad.delete(r);else bad.add(r)}}
  for(let r of required){pay();update(r)}
  function dfs(left,mask){
   pay(W);nodes++;if(!bad.size)return mask;if(!left)return null;
   let key=mask+":"+left;if(memo.has(key))return null;
   // Most constrained residual. Every admissible final repair of the
   // remaining factors must contain at least one move of this sign.
   let choices=null,obligations=[];
   for(let r of bad){pay();let diff=need(r)-a[r],b=[],owners=new Set();if(Math.abs(diff)>left)return null;
    for(let id of post[r][diff>0?1:0]){pay();if(!used[moves[id].j]){b.push(id);owners.add(moves[id].j)}}
    if(owners.size<Math.abs(diff))return null;obligations.push({owners,n:Math.abs(diff)});if(choices===null||b.length<choices.length)choices=b
   }
   // Pairwise-disjoint source-factor demands require additive moves.
   obligations.sort((a,b)=>{pay();return a.owners.size-b.owners.size||b.n-a.n});let covered=new Set(),lower=0;
   for(let ob of obligations){let separate=true;for(let j of ob.owners){pay();if(covered.has(j)){separate=false;break}}if(separate){lower+=ob.n;if(lower>left)return null;for(let j of ob.owners){pay();covered.add(j)}}}
   function score(id){let s=0;for(let [r,v] of moves[id].ds){pay();let old=Math.abs(need(r)-a[r]),next=Math.abs(need(r)-a[r]-v);s+=(required.has(r)?4:1)*(old-next)}return s}
   let list=choices.map(id=>[id,score(id)]);list.sort((u,v)=>{pay();return v[1]-u[1]||u[0]-v[0]});
   for(let [id] of list){let M=moves[id];pay(W);used[M.j]=1;for(let [r,v] of M.ds){pay();a[r]+=v;update(r)}
    let z=dfs(left-1,mask^M.mask);
    for(let [r,v] of M.ds){pay();a[r]-=v;update(r)}used[M.j]=0;if(z!==null)return z
   }
   memo.add(key);return null
  }
  let z=dfs(depth,0n);if(z===null)return {status:"REFUSED",work,nodes,generated};let out=x^z,v=counts(A,out);pay(A.n+A.C.length+3*v.k);
  ck(v.k===A.k&&A.anchors.every(r=>v.a[r]===1)&&[...prior,...targets].every(r=>v.a[r]===1),"signed repair replay");
  return {status:"POINT",x:out,work,nodes,generated}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,nodes,generated};throw e}
}

// Given any original repair, drop every connected component of its
// signed support which touches no initially violated required row.
// Weight is an additional required row. Factors are disjoint original
// column owners; removal of a component restores those factors only.
function pruneRepairComponents(S,x,y,required){
 let {A,F}=S,base=counts(A,x),end=counts(A,y),R=new Set(required);R.add(A.n);
 ck(base.k===end.k&&A.anchors.every(r=>base.a[r]===1&&end.a[r]===1)&&required.every(r=>end.a[r]===1),"component repair inputs");
 let moves=[],byRow=new Map();for(let j=0;j<F.length;j++){let d=new Map(),mask=0n;
  for(let [i,w] of F[j])if(i>=0&&((x^y)>>BigInt(i)&1n)){let s=y>>BigInt(i)&1n?1:-1;mask|=1n<<BigInt(i);for(let r of A.C[i])if(R.has(r))d.set(r,(d.get(r)??0)+s);if(w)d.set(A.n,(d.get(A.n)??0)+s)}
  if(!mask)continue;let rows=[...d].filter(([,v])=>v).map(([r])=>r),id=moves.length;moves.push({mask,rows});for(let r of rows){if(!byRow.has(r))byRow.set(r,[]);byRow.get(r).push(id)}
 }
 let seen=new Set(),out=x,kept=0,dropped=0,components=0;
 for(let i=0;i<moves.length;i++){if(seen.has(i))continue;components++;let Q=[i],active=false;seen.add(i);
  for(let j=0;j<Q.length;j++)for(let r of moves[Q[j]].rows){if(r!==A.n&&base.a[r]!==1)active=true;for(let h of byRow.get(r)){if(!seen.has(h)){seen.add(h);Q.push(h)}}}
  if(active){for(let j of Q){out^=moves[j].mask;kept++}}else dropped+=Q.length;
 }
 let z=counts(A,out);ck(z.k===base.k&&A.anchors.concat(required).every(r=>z.a[r]===1),"component pruning replay");
 return {out,kept,dropped,components}
}

function signedCampaign(){
 let seed=975369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,queries:0,hits:0,refused:0,caps:0,componentReplays:0,components:0,droppedFactors:0};
 for(let t=0;t<500;t++){let n=2+rnd(6),m=1+rnd(9),k=rnd(m+1),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,r)=>r).filter(r=>b>>r&1)}),A=Ranked.chart(n,C,k),S=source(A),rs=Array.from({length:n},(_,r)=>r).filter(r=>!A.anchors.includes(r));if(!rs.length)continue;
 let target=rs[rnd(rs.length)],prior=new Set(rs.filter(r=>r!==target&&rnd(2))),H=[];for(let x=0;x<2**m;x++){T.assignments++;let q=counts(A,BigInt(x));if(q.k===k&&A.anchors.concat([...prior]).every(r=>q.a[r]===1))H.push({x:BigInt(x),child:q.a[target]===1})}
 if(!H.length)continue;let x=H[rnd(H.length)].x,depth=rnd(4),targets=t%2?[target]:rs.filter(r=>!prior.has(r)),hit=H.some(q=>{if(!targets.every(r=>counts(A,q.x).a[r]===1))return false;let d=new Set;for(let i=0;i<m;i++)if((q.x^x)>>BigInt(i)&1n)d.add(S.owner[i]);return d.size<=depth});
 for(let q of H){let required=[...new Set([...prior,...targets])];if(!required.every(r=>counts(A,q.x).a[r]===1))continue;let z=pruneRepairComponents(S,x,q.x,required);T.componentReplays++;T.components+=z.components;T.droppedFactors+=z.dropped}
 let z=signedRepair(S,x,prior,targets,1e7,depth);ck(z.status!=="UNKNOWN"&&(z.status==="POINT")===hit,"bounded completeness");
 if(z.status==="POINT"){let changed=new Set;for(let i=0;i<m;i++)if((z.x^x)>>BigInt(i)&1n)changed.add(S.owner[i]);ck(changed.size<=depth,"depth replay");T.hits++}else T.refused++;
 if(z.work>0){ck(signedRepair(S,x,prior,targets,z.work-1,depth).status==="UNKNOWN","signed cap");T.caps++}
 T.sources++;T.queries++;
 }return T
}

function acquire(n,C,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},prior=new Set(),bestBad=n,repairs=0,attempts=0,certificates=0,refusals=0,peak=0,anchors=0,initialBad=null;
 let mode=opt.mode??"point",localCap=opt.localCap??60000;
 const result=(status,extra={})=>({status,mode,work,anchors,initialBad,bestBad,protected:prior.size,repairs,attempts,certificates,refusals,peak,...extra});
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(localCap)&&localCap>0&&["universal","point","monotone","signed"].includes(mode),"acquisition policy");
  if(n%3||n/3>C.length||C.some(c=>c.length!==3))return result("UNKNOWN");
  let A=Ranked.chart(n,C,n/3,pay),S=source(A,pay),W=1+Math.ceil((n+C.length)/32);anchors=A.anchors.length;
  if(A.weight<0||A.weight>A.free.length)return result("UNKNOWN");
  let x=0n,a=Array(n).fill(0);pay(n);
  function install(i){pay(W);x|=1n<<BigInt(i);for(let r of C[i]){pay();a[r]++}}
  function score(i){let z=0;for(let r of C[i]){pay();z+=a[r]===0?2:a[r]===1?-3:-1}return z}
  function pick(list){let best=-1,s=-Infinity;for(let i of list){pay(W);if(x>>BigInt(i)&1n)continue;let z=score(i);if(z>s){best=i;s=z}}ck(best>=0,"ambient point");install(best)}
  for(let g of A.groups)pick(g);for(let j=0;j<A.weight;j++)pick(A.free);
  function observe(){let b=0;for(let r=0;r<n;r++){pay();if(a[r]!==1)b++;else if((mode==="monotone"||mode==="signed")&&!A.anchors.includes(r))prior.add(r)}bestBad=Math.min(bestBad,b);return b}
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
    if(mode==="signed"){
     attempts++;let z=signedRepair(S,x,prior,r,Math.min(localCap,cap-work),opt.depth??6,pay);if(z.status==="POINT"){
      if(z.x!==x)repairs++;x=z.x;let q=counts(A,x);pay(n+C.length+3*q.k);a=q.a;ck(q.k===A.k&&a[r]===1&&[...prior].every(j=>a[j]===1),"signed retained replay");prior.add(r);observe();advanced=true;break
     }refusals++;continue
    }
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

// Adaptive chart pulled from an actual fixed-weight retained point.
// The heuristic proposes points only, never certifies universal
// productive transport or declares absence of a full cover.
function adaptive(n,C,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},seed=opt.seed??36917,rnd=n=>{pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let bestBad=n,initialBad=null,walkWork=0,repairs=0,anchors=0,attempts=0,best=null,walkSteps=0;
 const result=(status,extra={})=>({status,work,bestBad,initialBad,walkWork,walkSteps,repairs,anchors,attempts,...extra});
 try{
  if(n%3||C.length<n/3||C.some(c=>c.length!==3))return result("UNKNOWN");
  let m=C.length,k=n/3,W=1+Math.ceil((n+m)/32),post=Array.from({length:n},()=>[]),a=new Int32Array(n),weights=new Int32Array(n).fill(1),selected=[],x=new Uint8Array(m),bad=[],where=new Int32Array(n).fill(-1);
  pay(n+m);for(let i=0;i<m;i++)for(let r of C[i]){pay();post[r].push(i)}
  function upd(r){let j=where[r];if(a[r]===1){if(j>=0){let y=bad.pop();if(j<bad.length){bad[j]=y;where[y]=j}where[r]=-1}}else if(j<0){where[r]=bad.length;bad.push(r)}}
  for(let r=0;r<n;r++){pay();upd(r)}
  function flip(i){pay();let d=x[i]?-1:1;x[i]^=1;for(let r of C[i]){pay();a[r]+=d;upd(r)}}
  // Greedy original fixed-weight point; no supplied planted phases.
  for(let j=0;j<k;j++){let b=-1,s=-Infinity;for(let i=0;i<m;i++){pay();if(x[i])continue;let t=0;for(let r of C[i]){pay();t+=a[r]===0?2:a[r]===1?-3:-1}if(t>s){b=i;s=t}}selected.push(b);flip(b)}
  function save(){if(best===null||bad.length<bestBad){bestBad=bad.length;best=0n;for(let i of selected){pay(W);best|=1n<<BigInt(i)}}}
  initialBad=bad.length;save();
  let walkLimit=Math.min(cap,Math.floor(cap*(opt.walkFraction??0.58))),walkStop=Symbol(),charge=(v=1)=>{if(v>walkLimit-work)throw walkStop;pay(v)};
  function delta(add,rem){let s=0;for(let r of C[add]){charge();if(!C[rem].includes(r))s+=weights[r]*(Math.abs(a[r]+1-1)-Math.abs(a[r]-1))}for(let r of C[rem]){charge();if(!C[add].includes(r))s+=weights[r]*(Math.abs(a[r]-1-1)-Math.abs(a[r]-1))}return s}
  try{while(bad.length&&work<walkLimit){
   walkSteps++;let r=bad[rnd(bad.length)],add=-1,rem=-1,bs=Infinity,ties=0;
   function offer(i,j){charge();if(x[i]||!x[j]||C[i].includes(r)===C[j].includes(r))return;let v=delta(i,j);if(v<bs){add=i;rem=j;bs=v;ties=1}else if(v===bs&&rnd(++ties)===0){add=i;rem=j}}
   if(a[r]===0){for(let i of post[r])if(!x[i]){
    // Pull removals from original conflict postings, plus a bounded
    // free-weight compensator sample.
    for(let q of C[i])for(let j of post[q]){charge();if(x[j])offer(i,j)}
    for(let z=0;z<4;z++)offer(i,selected[rnd(selected.length)])
   }}else{
    for(let j of post[r])if(x[j]){
     for(let z=0;z<6;z++){let q=bad[rnd(bad.length)];if(a[q]!==0)continue;for(let i of post[q])offer(i,j)}
     for(let z=0;z<8;z++)offer(rnd(m),j)
    }
   }
   if(add<0||bs>=0){
    for(let q of bad){charge();weights[q]++}
    if(walkSteps%80===0)for(let q=0;q<n;q++){charge();weights[q]=Math.max(1,Math.floor(weights[q]*0.85))}
    if(add<0||rnd(100)<12){rem=selected[rnd(selected.length)];add=rnd(m);if(x[add])continue}
   }
   let j=selected.indexOf(rem);charge(selected.length);ck(j>=0&&!x[add],"walk exchange");selected[j]=add;flip(rem);flip(add);save()
  }}catch(e){if(e!==walkStop)throw e}
  walkWork=work;
  if(bestBad===0){let chosen=[];for(let i=0;i<m;i++){pay(W);if(best>>BigInt(i)&1n)chosen.push(i)}let q=counts({n,C},best);pay(n+m+3*q.k);ck(q.k===k&&q.a.every(v=>v===1),"adaptive walk replay");return result("WITNESS",{chosen})}
  if(opt.retainedOnly)return result("RETAINED",{point:best});
  // Rechart around the retained point, selecting only rows it actually
  // satisfies. A complete original witness remains in every such chart.
  let p=counts({n,C},best);pay(n+m+3*p.k);let admitted=new Set();for(let r=0;r<n;r++){pay();if(p.a[r]===1)admitted.add(r)}
  let A=Ranked.chart(n,C,k,pay,admitted),S=source(A,pay),prior=new Set([...admitted].filter(r=>!A.anchors.includes(r)));anchors=A.anchors.length;
  ck(A.anchors.every(r=>p.a[r]===1),"adaptive chart point");
  if(opt.collective!==false&&bestBad){
   let targets=[];for(let r=0;r<n;r++){pay();if(p.a[r]!==1)targets.push(r)}attempts++;
   let z=signedRepair(S,best,prior,targets,cap-work,opt.depth??12,pay);
   if(z.status!=="POINT")return result("UNKNOWN",{reason:"collective signed repair refused"});
   best=z.x;p=counts(A,best);pay(n+m+3*p.k);ck(p.a.every(v=>v===1),"collective original replay");bestBad=0;repairs++;
  }
  while(bestBad){
   let advanced=false;
   for(let r=0;r<n;r++){pay();if(p.a[r]===1)continue;attempts++;let z=signedRepair(S,best,prior,r,Math.min(cap-work,opt.localCap??250000),opt.depth??10,pay);
    if(z.status!=="POINT")continue;
    best=z.x;p=counts(A,best);pay(n+m+3*p.k);let b=p.a.filter(v=>v!==1).length;pay(n);ck(b<bestBad,"adaptive monotone repair");bestBad=b;repairs++;
    for(let q=0;q<n;q++){pay();if(p.a[q]===1&&!A.anchors.includes(q))prior.add(q)}advanced=true;break
   }
   if(!advanced)return result("UNKNOWN",{reason:"no signed repair"});
  }
  let chosen=[];for(let i=0;i<m;i++){pay(W);if(best>>BigInt(i)&1n)chosen.push(i)}ck(chosen.length===k&&p.a.every(v=>v===1),"adaptive final original replay");return result("WITNESS",{chosen})
 }catch(e){if(e===stop)return result("UNKNOWN",{reason:"budget"});throw e}
}

function wideCampaign(){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},results=[];
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}ck(block,"regular generator");for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}
 let runs=["universal","point","monotone","signed"].map(mode=>acquire(n,C,2000000,{mode,localCap:mode==="signed"?150000:60000}));results.push({n,d,t,runs,adaptive:adaptive(n,C,2000000,{seed:369+t})})
 }return results
}

module.exports={source,relation,counts,campaign,acquire,wideCampaign,signedRepair,signedCampaign,adaptive,pruneRepairComponents};
if(require.main===module)console.log(JSON.stringify({small:campaign(),signed:signedCampaign(),wide:wideCampaign()}));
