'use strict';
// Johl Brown / DASHI. Exact min-plus contraction of disjoint source
// factor relations. Donor: dashiCORE x369_junction_learning.rs
// (3e890a516a55), compatible join and retained minimizing choice.
// Classical variable elimination / min-plus DP; no general width bound.
const Rank=require("./check_pnp_ranked_fibre_pull_20261213.js");
const Transport=require("./check_pnp_collective_fibre_transport_20261213.js");
const ck=(v,m)=>{if(!v)throw Error(m)};
function contract(S,x,region,cap=1000000,opt={},externalPay=()=>{},prepared=null){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},peak=0,joins=0,steps=0,stored=0;
 const {A,F}=S,W=1+Math.ceil((A.n+A.C.length)/32),limit=opt.states??8192;
 const result=(status,extra={})=>({status,work,peak,joins,steps,stored,...extra});
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(limit)&&limit>0,"cap");
  let uniform,outside,weight,owed,old;
  if(prepared){({uniform,outside,weight,owed,old}=prepared);pay(A.n)}
  else{
  let baseline=Transport.counts(A,x);pay(A.n+A.C.length+baseline.k);
  ck(baseline.k===A.k&&A.anchors.every(r=>baseline.a[r]===1),"source point");
  uniform=A.C.every(c=>c.length===3)&&A.n===3*A.k;pay(A.C.length);
  outside=x;weight=A.k;owed=Array(A.n).fill(1);pay(A.n);
  old=new Map();
  for(let j=0;j<F.length;j++){let hit=-1,nh=0;for(let [i] of F[j]){pay(W);if(i>=0&&x>>BigInt(i)&1n){hit=i;nh++}}ck(j<A.groups.length?nh===1:nh<=1,"original factor");old.set(j,hit);
   if(!region.has(j)&&hit>=0){weight--;for(let r of A.C[hit]){pay();owed[r]--}}
   else if(region.has(j)&&hit>=0)outside^=1n<<BigInt(hit);
  }
  }
  let todo=0n,zero=0n;for(let r=0;r<A.n;r++){pay(W);if(owed[r]<0)return result("REFUSED",{reason:"outside overpayment"});if(owed[r]===1)todo|=1n<<BigInt(r);else zero|=1n<<BigInt(r)}
  if(weight<0)return result("REFUSED",{reason:"outside weight"});
  let bits=Array.from({length:A.n},(_,r)=>1n<<BigInt(r)),ordinal=new Map(bits.map((b,i)=>[b,i])),post=Array.from({length:A.n},()=>new Set()),active=new Map(),constants=[],nextId=0;
  function forbits(m,fn){while(m){pay(W);let b=m&-m;m^=b;fn(ordinal.get(b),b)}}
  function put(M,a){pay(W);let key=a.mask+":"+a.w,p=M.get(key);if(!p||a.cost<p.cost){if(!p&&M.size>=limit)throw stop;M.set(key,a)}}
  function insert(M,history=0n){if(!M.size)return false;let scope=0n;for(let a of M.values()){pay(W);scope|=a.mask}peak=Math.max(peak,M.size);stored+=M.size;
   if(!scope){constants.push(M);return true}let id=nextId++;active.set(id,{M,scope,history:history|scope});forbits(scope,r=>post[r].add(id));return true}
  function remove(id){let q=active.get(id);ck(q,"owner");forbits(q.scope,r=>post[r].delete(id));active.delete(id);return q}
  for(let j of region){pay();ck(Number.isInteger(j)&&j>=0&&j<F.length,"region factor");let M=new Map(),history=0n;
   for(let [i] of F[j]){let mask=0n;if(i>=0){if(prepared){pay(W);mask=prepared.masks[i]}else for(let r of A.C[i]){pay(W);mask|=bits[r]}}history|=mask;if(mask&zero)continue;
    put(M,{mask,w:uniform?0:Number(i>=0),cost:Number(i!==old.get(j)),trace:i<0?0n:1n<<BigInt(i)})
   }if(!insert(M,history))return result("REFUSED",{reason:"empty factor",conflict:history});
  }
  while(todo){
   let row=-1,best=Infinity,ties=Infinity;
   forbits(todo,r=>{let ids=post[r];if(!ids.size){row=r;best=-1;return}if(best<0)return;let estimate=1,scope=0n;for(let id of ids){pay(W);let f=active.get(id);estimate=Math.min(1e15,estimate*f.M.size);scope|=f.scope}let size=ids.size;if(estimate<best||estimate===best&&size<ties){row=r;best=estimate;ties=size}});
   if(best<0)return result("REFUSED",{reason:"unpaid row",conflict:bits[row]});
   let ids=[...post[row]],idset=new Set(ids),scope=0n;for(let id of ids){pay(W);scope|=active.get(id).scope}
   let retire=0n;forbits(scope,(r,b)=>{let all=true;for(let id of post[r]){pay();if(!idset.has(id)){all=false;break}}if(all)retire|=b});
   ck(retire&bits[row],"retirement");
   let bucket=ids.map(remove),history=scope;for(let f of bucket){pay(W);history|=f.history}bucket.sort((a,b)=>{pay();return a.M.size-b.M.size});
   // At each contraction merge only disjoint positive payments. Exact
   // absolute payments equal signed residuals after translating by x.
   // Retire internal rows as soon as their last factor is consumed.
   let future=Array(bucket.length),rem=0n;for(let j=bucket.length-1;j>=0;j--){pay(W);future[j]=rem;rem|=bucket[j].scope}
   let D=new Map([["0:0",{mask:0n,w:0,cost:0,trace:0n}]]),liveRet=retire;
   for(let j=0;j<bucket.length;j++){
    let N=new Map(),due=liveRet&~future[j];liveRet&=~due;
    let right=bucket[j],index=null;
    if(due&&opt.indexed!==false){index=new Map();for(let b of right.M.values()){pay(W);let key=b.mask&due;if(!index.has(key))index.set(key,[]);index.get(key).push(b)}}
    for(let a of D.values()){
     pay(W);let choices=index?(index.get(due&~a.mask)??[]):right.M.values();
     for(let b of choices){
     pay(W);joins++;if(a.mask&b.mask)continue;let mask=a.mask|b.mask;if(due&~mask)continue;let w=a.w+b.w;if(!uniform&&w>weight)continue;
     put(N,{mask:mask&~due,w,cost:a.cost+b.cost,trace:a.trace|b.trace})
    }}
    D=N;peak=Math.max(peak,D.size);if(!D.size)return result("REFUSED",{reason:"empty exact contraction",conflict:history});
   }
   ck(!liveRet,"retirement consumed");todo&=~retire;steps++;insert(D,history)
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
  let old=new Map(),outside=x,owed=Array(A.n).fill(1),weight=A.k,masks=A.C.map(c=>c.reduce((m,r)=>m|1n<<BigInt(r),0n));for(let j=0;j<S.F.length;j++){let hit=S.F[j].find(([i])=>i>=0&&Boolean(x>>BigInt(i)&1n))?.[0]??-1;old.set(j,hit);if(hit>=0){if(region.has(j))outside^=1n<<BigInt(hit);else{weight--;for(let r of A.C[hit])owed[r]--}}}
  let prepared=contract(S,x,region,1e7,{states:65536},()=>{},{uniform:A.C.every(c=>c.length===3)&&A.n===3*A.k,outside,owed,weight,old,masks});ck(prepared.status===z.status&&(z.status!=="POINT"||prepared.cost===z.cost),"prepared exact equivalence");T.prepared=(T.prepared??0)+1;
  let raw=contract(S,x,region,1e7,{states:65536,indexed:false});ck(raw.status===z.status&&(z.status!=="POINT"||raw.cost===z.cost),"indexed complement equality");T.rawJoins=(T.rawJoins??0)+raw.joins;T.queries++;T.sources++;T.joins+=z.joins;T.peak=Math.max(T.peak,z.peak)
 }return T
}

// Fix the exterior of a retained point. Pull all original alternatives
// which can live on the released rows, and no unrelated configurations.
// Growth is heuristic; the local min-plus solve is exact when completed.

// Original exact-one implication proof under selected exterior
// assumptions. A returned core K certifies no full original solution
// can contain every selected column in K. No negative global authority.
function exteriorCore(n,C,post,pins,pay=()=>{}){
 let m=C.length,W=1+Math.ceil(m/32),v=new Int8Array(m).fill(-1),why=Array(m).fill(0n),count=new Int32Array(n),positive=new Int32Array(n).fill(-1),lost=Array(n).fill(0n),Q=[],at=0;
 pay(m+n);for(let r=0;r<n;r++){pay();count[r]=post[r].length;Q.push(r)}
 let conflict=null;
 function force(i,b,reason){
  pay(W);if(v[i]!==-1){if(v[i]!==b)conflict=why[i]|reason;return}
  v[i]=b;why[i]=reason;
  for(let r of C[i]){
   pay(W);if(b){if(positive[r]>=0&&positive[r]!==i){conflict=why[positive[r]]|reason;return}positive[r]=i}
   else{count[r]--;lost[r]|=reason}
   Q.push(r)
  }
 }
 for(let i of pins){force(i,1,1n<<BigInt(i));if(conflict!==null)return {status:"CORE",mask:conflict}}
 while(at<Q.length){let r=Q[at++];pay();let i=positive[r];
  if(i>=0){
   for(let j of post[r]){pay();if(i!==j)force(j,0,why[i]);if(conflict!==null)return {status:"CORE",mask:conflict}}
  }else if(count[r]===0)return {status:"CORE",mask:lost[r]};
  else if(count[r]===1){for(let j of post[r]){pay();if(v[j]!==0){force(j,1,lost[r]);break}}if(conflict!==null)return {status:"CORE",mask:conflict}}
 }
 let chosen=[];for(let i=0;i<m;i++){pay();if(v[i]===1)chosen.push(i)}
 if(positive.every(i=>i>=0)){pay(n);return {status:"WITNESS",chosen}}
 return {status:"OPEN",chosen}
}
function coreCampaign(){
 let seed=369812,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,cores:0,emptyCores:0,witnesses:0,open:0,maxCore:0};
 for(let t=0;t<800;t++){
  let n=1+rnd(7),m=1+rnd(10),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,r)=>r).filter(r=>b>>r&1)}),post=Array.from({length:n},()=>[]);
  C.forEach((c,i)=>c.forEach(r=>post[r].push(i)));let pins=C.map((_,i)=>i).filter(()=>rnd(4)===0),z=exteriorCore(n,C,post,pins),H=[];
  for(let x=0;x<2**m;x++){T.assignments++;let y=Transport.counts({n,C},BigInt(x));if(y.a.every(a=>a===1))H.push(BigInt(x))}
  let pm=pins.reduce((a,i)=>a|1n<<BigInt(i),0n);
  if(z.status==="CORE"){ck((z.mask&~pm)===0n&&!H.some(x=>(x&z.mask)===z.mask),"original core sound");T.cores++;T.emptyCores+=Number(z.mask===0n);T.maxCore=Math.max(T.maxCore,z.mask.toString(2).split("1").length-1)}
  else if(z.status==="WITNESS"){let x=z.chosen.reduce((a,i)=>a|1n<<BigInt(i),0n);ck((x&pm)===pm&&H.includes(x),"original core witness");T.witnesses++}
  else{T.open++;if(H.some(x=>(x&pm)===pm)){for(let i of z.chosen)ck(H.filter(x=>(x&pm)===pm).every(x=>Boolean(x>>BigInt(i)&1n)),"forced source")}}
  T.sources++
 }return T
}

function release(S,x,cap=1000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},attempts=0,peak=0,largest=0,complete=0,updated=0,eligibleCount=0,cores=0,coreWidth=0;
 const {A,F}=S,W=1+Math.ceil((A.n+A.C.length)/32);
 const result=(status,extra={})=>({status,work,attempts,peak,largest,complete,updated,eligibleCount,cores,coreWidth,...extra});
 try{
  let {a,k}=Transport.counts(A,x);pay(A.n+A.C.length+3*k);ck(k===A.k&&A.anchors.every(r=>a[r]===1),"retained point");
  if(!A.C.every(c=>c.length===3)||A.n!==3*A.k)return result("UNKNOWN",{reason:"uniform release scope"});pay(A.C.length);
  if(a.every(v=>v===1))return result("POINT",{x,cost:0});
  let owners=Array.from({length:A.n},()=>[]),post=Array.from({length:A.n},()=>[]),region=new Set(),released=new Set(),owed=a.map(v=>1-v),original=Array(A.C.length),old=new Map(),masks=[],outside=x;
  let uniform=A.C.every(c=>c.length===3)&&A.n===3*A.k;pay(A.n+A.C.length+F.length);
  for(let j=0;j<F.length;j++){let hit=-1;for(let [i] of F[j]){pay(W);if(i>=0&&x>>BigInt(i)&1n){ck(hit<0,"retained factor");hit=i}}old.set(j,hit)}
  for(let i=0;i<A.C.length;i++){pay(W);let b=Boolean(x>>BigInt(i)&1n);original[i]=b;let mask=0n;for(let r of A.C[i]){pay();post[r].push(i);mask|=1n<<BigInt(r);if(b)owners[r].push(i)}masks.push(mask)}
  let remaining=[],inverse=Array.from({length:A.C.length},()=>[]),counts=new Int32Array(A.n);
  function eligible(i){region.add(S.owner[i]);eligibleCount++;for(let r of A.C[i]){pay();counts[r]++}}
  for(let i=0;i<A.C.length;i++){let b=new Set();for(let r of A.C[i])for(let j of owners[r]){pay();b.add(j)}let j=S.owner[i],q=old.get(j);pay();if(q>=0)b.add(q);remaining.push(b);for(let h of b){pay();inverse[h].push(i)}if(!b.size)eligible(i)}
  function add(i){if(released.has(i))return;pay(W);ck(original[i],"release selected");released.add(i);region.add(S.owner[i]);outside^=1n<<BigInt(i);
   for(let r of A.C[i]){pay();owed[r]++}
   for(let q of inverse[i]){pay();updated++;ck(remaining[q].delete(i),"dependency retirement");if(!remaining[q].size)eligible(q)}
  }
  for(let r=0;r<A.n;r++){pay();if(a[r]>1)for(let i of owners[r])add(i)}
  let limit=opt.maxReleased??Math.min(40,k),subcap=opt.localCap??150000;
  while(released.size<=limit){
   let open=[];for(let r=0;r<A.n;r++){pay();ck(owed[r]===0||owed[r]===1,"exterior disjoint");if(owed[r])open.push(r)}
   if(opt.verifyIndex){
    let independent=Array(A.n).fill(0),R=new Set([...released].map(i=>S.owner[i]));
    let q=Transport.counts(A,outside);ck(q.a.every((v,r)=>v===1-owed[r]),"retained exterior");
    for(let i=0;i<A.C.length;i++){let j=S.owner[i],p=old.get(j),expected=new Set();
     for(let r of A.C[i])for(let u of owners[r])if(!released.has(u))expected.add(u);
     if(p>=0&&!released.has(p))expected.add(p);
     ck(expected.size===remaining[i].size&&[...expected].every(u=>remaining[i].has(u)),"retained blocker index");
     if(!expected.size){R.add(j);for(let r of A.C[i])independent[r]++}
    }
    ck(R.size===region.size&&[...R].every(j=>region.has(j))&&independent.every((v,r)=>v===counts[r]),"retained region equivalence")
   }
   largest=Math.max(largest,released.size);
   if(opt.core!==false){
    let pins=[];for(let i of old.values()){pay();if(i>=0&&!released.has(i))pins.push(i)}
    let z=exteriorCore(A.n,A.C,post,pins,pay);
    if(z.status==="WITNESS"){let y=0n;for(let i of z.chosen){pay(W);y|=1n<<BigInt(i)}let q=Transport.counts(A,y);pay(A.n+A.C.length+q.k);ck(q.k===A.k&&q.a.every(v=>v===1)&&(y&outside)===outside,"original implication witness");let changed=0;for(let j of region){pay();if(F[j].some(([i])=>i>=0&&Boolean((x^y)>>BigInt(i)&1n)))changed++}return result("POINT",{x:y,cost:changed,released:released.size,route:"implication"})}
    if(z.status==="CORE"){
     cores++;let choices=pins.filter(i=>Boolean(z.mask>>BigInt(i)&1n));pay(pins.length*W);coreWidth=Math.max(coreWidth,choices.length);
     if(!choices.length||released.size===limit)return result("UNKNOWN",{reason:"exterior core"});
     let best=-1,score=-Infinity;
     for(let i of choices){let s=0;for(let q of inverse[i]){pay();if(remaining[q].size===1){s+=5;for(let r of A.C[q]){pay();if(owed[r])s+=counts[r]===0?8:counts[r]===1?3:1}}else if(remaining[q].size===2)s+=0.25}
      if(s>score||s===score&&i<best){score=s;best=i}}
     ck(best>=0,"core release");add(best);continue
    }
   }
   let hole=open.filter(r=>!counts[r]);pay(open.length);let conflict=0n;
   if(!hole.length){
    attempts++;let z=contract(S,x,region,Math.min(subcap,cap-work),{states:opt.states??4096},pay,{uniform,outside,weight:released.size,owed,old,masks});peak=Math.max(peak,z.peak);if(z.status!=="UNKNOWN")complete++;conflict=z.conflict??0n;
    if(z.status==="POINT")return result("POINT",{x:z.x,cost:z.cost,released:released.size})
   }
   let implicated=open.filter(r=>Boolean(conflict>>BigInt(r)&1n));pay(open.length*W);let bottleneck=hole.length?hole:implicated.length?implicated:open.filter(r=>counts[r]<=2);pay(open.length);
   function select(rows){let focus=new Set(rows),seen=new Set(),best=null,score=Infinity;
    for(let r of rows)for(let i of post[r]){pay();if(seen.has(i))continue;seen.add(i);let b=remaining[i];if(!b.size||released.size+b.size>limit)continue;let h=0,overlap=0;for(let q of A.C[i]){pay();if(focus.has(q))h++;if(owed[q])overlap++}
     let s=b.size*4-h-overlap*0.15;if(s<score||s===score&&i<best.i){best={i,b:[...b]};score=s}
    }return best
   }
   let best=select(bottleneck.length?bottleneck:open);if(!best)best=select(open);
   if(!best)return result("UNKNOWN",{reason:"release boundary"});
   for(let i of best.b)add(i)
  }return result("UNKNOWN",{reason:"release extent"});
 }catch(e){if(e===stop)return result("UNKNOWN",{reason:"budget"});throw e}
}
function acquire(n,C,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},initialBad=null,bestBad=null,walkWork=0;
 const result=(status,extra={})=>({status,work,initialBad,bestBad,walkWork,...extra});
 try{
  let w=Transport.adaptive(n,C,Math.floor(cap*(opt.walkFraction??0.58)),{seed:opt.seed??369,walkFraction:0.98,retainedOnly:true},pay);
  initialBad=w.initialBad;bestBad=w.bestBad;walkWork=work;
  if(w.status==="WITNESS")return result("WITNESS",{chosen:w.chosen,route:"walk"});
  if(w.status!=="RETAINED")return result("UNKNOWN",{reason:"no retained point"});
  let x=w.point,q=Transport.counts({n,C},x);pay(n+C.length+3*q.k);let admitted=new Set();for(let r=0;r<n;r++){pay();if(q.a[r]===1)admitted.add(r)}
  let A=Rank.chart(n,C,n/3,pay,admitted),S=Transport.source(A,pay);
  let z=release(S,x,cap-work,opt,pay);if(z.status!=="POINT")return result("UNKNOWN",{reason:z.reason,attempts:z.attempts,largest:z.largest,peak:z.peak,complete:z.complete,updated:z.updated,eligibleCount:z.eligibleCount,cores:z.cores,coreWidth:z.coreWidth});
  let chosen=[];for(let i=0;i<C.length;i++){pay();if(z.x>>BigInt(i)&1n)chosen.push(i)}bestBad=0;return result("WITNESS",{chosen,route:z.route??"contraction",cost:z.cost,attempts:z.attempts,largest:z.largest,peak:z.peak,updated:z.updated,eligibleCount:z.eligibleCount})
 }catch(e){if(e===stop)return result("UNKNOWN",{reason:"budget"});throw e}
}

function structuredCampaign(){
 let result=[];
 for(let b of [4,16,64,128]){
  let n=3*b,C=[],x=0n;for(let i=0;i<b;i++){C.push([i,b+i,2*b+i],[i,b+(i+1)%b,2*b+(i+1)%b]);x|=1n<<BigInt(2*i+(i%2))}
  let discovery=0,pay=(v=1)=>discovery+=v,A=Rank.chart(n,C,b,pay,new Set(Array.from({length:b},(_,i)=>i))),S=Transport.source(A,pay),R=new Set(S.F.map((_,i)=>i));
  let z=contract(S,x,R,10000000,{states:65536});ck(z.status==="POINT"&&z.cost===b/2,"connected cycle minimum");
  result.push({family:"connected ring",n,factors:b,ambient:"2^"+b,minimum:z.cost,peak:z.peak,work:z.work+discovery,joins:z.joins})
 }
 for(let b of [1,4,16,32]){
  let n=6*b,C=[],x=0n,anchorRows=new Set();
  for(let h=0;h<b;h++){anchorRows.add(6*h+1);for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){let id=C.length;C.push([6*h+i,6*h+j,6*h+k]);if(i===0&&j===1&&k===2||i===0&&j===3&&k===4)x|=1n<<BigInt(id)}}
  let discovery=0,pay=(v=1)=>discovery+=v,A=Rank.chart(n,C,2*b,pay,anchorRows),S=Transport.source(A,pay),R=new Set(S.F.map((_,i)=>i));
  let min=0;for(let h=0;h<b;h++){let v=Infinity;for(let i=20*h;i<20*h+20;i++)for(let j=i+1;j<20*h+20;j++){if(new Set(C[i].concat(C[j])).size!==6)continue;let y=1n<<BigInt(i)|1n<<BigInt(j),d=new Set();for(let u=20*h;u<20*h+20;u++)if((x^y)>>BigInt(u)&1n)d.add(S.owner[u]);v=Math.min(v,d.size)}min+=v}
  let z=contract(S,x,R,10000000,{states:65536});ck(z.status==="POINT"&&z.cost===min,"independent block minimum");
  result.push({family:"independent six-row blocks",n,blocks:b,solutions:"10^"+b,minimum:z.cost,peak:z.peak,work:z.work+discovery,joins:z.joins})
 }return result
}

function wideCampaign(){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},results=[];
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}ck(block,"regular generator");for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}
 let z=acquire(n,C,2000000,{seed:369+t,verifyIndex:true});results.push({n,d,t,...z})
 }return results
}

module.exports={contract,campaign,release,acquire,wideCampaign,exteriorCore,coreCampaign,structuredCampaign};
if(require.main===module)console.log(JSON.stringify({small:campaign(),core:coreCampaign(),structured:structuredCampaign(),wide:wideCampaign()}));
