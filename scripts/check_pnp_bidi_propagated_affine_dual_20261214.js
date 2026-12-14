'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Signed exact-one unit closure from exteriorCore and omittedCore, extended to transport original row-provenance GF(3) certificate through forced literal reasons. Classical unit propagation and Gaussian elimination. No unconditional C1 or clock claim.
const D=require('./check_pnp_bidi_affine_signed_dual_20261214.js');
function query(n,C,pins,support,limit=10000000,affine=true,cardinality=false,capacity=null){
 const m=C.length,W=1+Math.ceil(m/32),bit=i=>1n<<BigInt(i),stop=Symbol();let work=0,forced=0,scans=0,dualWork=0;
 const pay=(k=1)=>{if(k>limit-work)throw stop;work+=k},out=(status,e={})=>({status,work,forced,scans,dualWork,...e}),ck=(v,s)=>{if(!v)throw Error(s)};
 try{pay(n+m+pins.length+support.length);let P=new Set(pins),B=new Set(support),post=Array.from({length:n},()=>[]),v=new Int8Array(m).fill(-1),why=Array(m).fill(0n),Q=[],queued=new Uint8Array(n),at=0,conflict=null;
  ck(P.size===pins.length&&B.size===support.length&&support.every(j=>Number.isInteger(j)&&j>=0&&j<m)&&pins.every(j=>B.has(j)),"assumptions");
  for(let j=0;j<m;j++){let seen=new Set();pay();for(let r of C[j]){pay();ck(Number.isInteger(r)&&r>=0&&r<n&&!seen.has(r),"incidence");seen.add(r);post[r].push(j)}}
  function enqueue(r){pay();if(!queued[r]){queued[r]=1;Q.push(r)}}
  function force(j,b,h,inferred=false){pay(W);if(v[j]>=0){if(v[j]!==b)conflict=why[j]|h;return}v[j]=b;why[j]=h;if(inferred)forced++;for(let r of C[j])enqueue(r)}
  function core(h,kind,extra={}){let plus=[],minus=[];for(let j=0;j<m;j++){pay(W);if(!(h&bit(j)))continue;if(P.has(j))plus.push(j);else{ck(!B.has(j),"reason scope");minus.push(j)}}return out("CORE",{kind,plus,minus,...extra})}
  for(let j=0;j<m;j++){pay();if(P.has(j))force(j,1,bit(j));else if(!B.has(j))force(j,0,bit(j))}
  for(let r=0;r<n;r++)enqueue(r);
  while(at<Q.length){let r=Q[at++];queued[r]=0;pay();scans++;let one=-1,last=-1,live=0,lost=0n;
   for(let j of post[r]){pay(W);if(v[j]===1){if(one>=0)return core(why[one]|why[j],"unit");one=j}if(v[j]===0)lost|=why[j];else{live++;last=j}}
   if(one>=0){for(let j of post[r]){pay();if(j!==one)force(j,0,why[one],true);if(conflict!==null)return core(conflict,"unit")}}
   else if(live===0)return core(lost,"unit");
   else if(live===1){force(last,1,lost,true);if(conflict!==null)return core(conflict,"unit")}
  }
  let p=[],b=[];for(let j=0;j<m;j++){pay();if(v[j]===1)p.push(j);if(v[j]!==0)b.push(j)}
  if(p.length===b.length){let a=Array(n).fill(0);pay(n+p.length);for(let j of p)for(let r of C[j]){pay();a[r]++}ck(a.every(x=>x===1),"complete unit witness");return out("WITNESS",{chosen:p})}
  if(capacity){let z=capacity(n,C,p,b,limit-work);pay(z.work);
   if(z.status==="CORE"){let h=0n;for(let j of z.minus){pay(W);ck(v[j]===0,"capacity zero reason");h|=why[j]}return core(h,"capacity",{certificate:z.certificate,capacityKind:z.kind,capacityWork:z.work})}
   if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen});
   if(z.status==="UNKNOWN")return out("UNKNOWN");
  }
  if(!affine)return out("OPEN");
  // The original integer sum gives 3*sum(x)=n. Divide BEFORE reducing modulo 3.
  let card=false;if(cardinality){pay(m+n);card=n%3===0&&C.every(c=>c.length===3)}
  let H=card?C.map(c=>c.concat(n)):C,target=card?Array(n).fill(1).concat(n/3):Array(n).fill(1);if(card)pay(m+n);
  let z=D.dual(target.length,H,p,b,limit-work,target);dualWork=z.work;pay(z.work);
  if(z.status==="CORE"){let h=0n;for(let j of z.plus.concat(z.minus)){pay(W);h|=why[j]}return core(h,z.kind,{lambda:z.lambda,cardinality:card,affineForced:z.forced,affineWidth:z.plus.length+z.minus.length})}
  if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen});return out(z.status);
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}

function verify(n,C,pins,support,z){
 if(z.status!=="CORE")return D.verify(n,C,pins,support,z);
 const m=C.length,P=new Set(pins),B=new Set(support),Kp=new Set(z.plus),Km=new Set(z.minus);if(Kp.size!==z.plus.length||Km.size!==z.minus.length||z.plus.some(j=>!P.has(j))||z.minus.some(j=>B.has(j)||j<0||j>=m))return false;
 // Independent full-sweep exact-one proof from the returned original core only.
 let v=Array(m).fill(-1),post=Array.from({length:n},()=>[]);for(let j=0;j<m;j++)for(let r of C[j])post[r].push(j);
 for(let j of Kp)v[j]=1;for(let j of Km)v[j]=0;
 let change=true;while(change){change=false;for(let row of post){let ones=row.filter(j=>v[j]===1),live=row.filter(j=>v[j]!==0);if(ones.length>1||!live.length)return true;
  if(ones.length===1){for(let j of row)if(v[j]===-1){v[j]=0;change=true}}
  else if(live.length===1){v[live[0]]=1;change=true}
 }}
 if(z.kind==="unit")return false;
 let card=z.cardinality===true;if(card&&!(n%3===0&&C.every(c=>c.length===3)))return false;
 if(!["affine","boolean"].includes(z.kind)||!Array.isArray(z.lambda)||z.lambda.length!==n+Number(card)||!z.lambda.every(a=>[0,1,2].includes(a)))return false;
 let mod=x=>(x%3+3)%3,mu=card?z.lambda[n]:0,b=mod(z.lambda.slice(0,n).reduce((s,x)=>s+x,0)+mu*(n/3)),free=[];
 for(let j=0;j<m;j++){let a=mod(C[j].reduce((s,r)=>s+z.lambda[r],0)+mu);if(v[j]===1)b=mod(b-a);else if(v[j]===-1&&a)free.push(a)}
 return free.length===0?b!==0:free.length===1&&mod(b*free[0])===2;
}

function campaign(cardinality=false){
 let seed=369142,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,queries:0,unit:0,affine:0,boolean:0,witness:0,open:0,openUnsat:0,globalChecks:0,caps:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<500;t++){let n=1+rnd(7),m=1+rnd(10),C=Array.from({length:m},()=>{let b=1+rnd((1<<n)-1);return Array.from({length:n},(_,i)=>i).filter(i=>b>>i&1)}),Y=[];
  if(t%4===0){C.push(...Array.from({length:n},(_,r)=>[r]));m=C.length}
  for(let x=0;x<2**m;x++){T.assignments++;let q=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){q.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(q)}
  for(let k=0;k<4;k++){let B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),P=B.filter(()=>rnd(5)===0),z=query(n,C,P,B,10000000,true,cardinality),yes=Y.some(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));
   ck(z.status!=="UNKNOWN"&&verify(n,C,P,B,z),"independent core proof replay");T.queries++;
   if(z.status==="CORE"){ck(!yes,"conditioned soundness");T[z.kind]++;for(let y of Y){T.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"global signed soundness")}}
   else if(z.status==="WITNESS"){T.witness++;ck(yes,"witness oracle")}else{T.open++;if(!yes)T.openUnsat++}
   ck(query(n,C,P,B,z.work-1,true,cardinality).status==="UNKNOWN","exact logical cap");T.caps++;
  }T.sources++;
 }return T;
}

function replay(sources,ret,prior,cardinality=false){
 const ck=(v,s)=>{if(!v)throw Error(s)},out=[];
 for(let {seed,n,C} of sources){let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],p=prior.find(x=>x.seed===seed),T={seed,queries:0,oldCore:0,oldUnknown:0,unit:0,affine:0,boolean:0,witness:0,open:0,capped:0,oldCoreDirect:0,oldUnknownDirect:0,oldUnknownWitness:0,oldCoreWidth:0,directWidth:0,work:0,dualWork:0,matchedBranchWork:0,matchedDirectWork:0,smaller:0,equal:0,larger:0};
  for(let attempt of p.attempts){let P=carriers[attempt.i].slice(),B=new Set(initial);
   for(let h of attempt.trail){ck(P.length===h.pins&&B.size===h.bank,"prior replay counts");let bank=[...B],z=query(n,C,P,bank,10000000,true,cardinality);ck(verify(n,C,P,bank,z),"actual original proof");T.queries++;T.work+=z.work;T.dualWork+=z.dualWork;if(h.status==="CORE")T.oldCore++;else if(h.status==="UNKNOWN")T.oldUnknown++;
    if(z.status==="CORE"){T[z.kind]++;if(h.status==="CORE"){T.oldCoreDirect++;let a=h.plus.length+h.minus.length,b=z.plus.length+z.minus.length;T.oldCoreWidth+=a;T.directWidth+=b;T.matchedBranchWork+=h.work;T.matchedDirectWork+=z.work;T[b<a?"smaller":b===a?"equal":"larger"]++}else if(h.status==="UNKNOWN")T.oldUnknownDirect++}
    else if(z.status==="WITNESS"){T.witness++;ck(h.status!=="CORE","contradiction with original core");if(h.status==="UNKNOWN")T.oldUnknownWitness++}
    else if(z.status==="OPEN")T.open++;else T.capped++;
    for(let x of h.actions){if(x.kind==="release"){ck(P.includes(x.j),"release");P=P.filter(j=>j!==x.j)}else{ck(!B.has(x.j),"admit");B.add(x.j)}}
   }ck(JSON.stringify(P)===JSON.stringify(attempt.pins)&&JSON.stringify([...B])===JSON.stringify(attempt.support),"final assumption replay");
  }out.push(T)
 }return out;
}
function actual(cardinality=false){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return replay(sources,ret,prior,cardinality)}
function cardinalityCampaign(){
 let ck=(v,s)=>{if(!v)throw Error(s)},star=[];for(let i=1;i<6;i++)for(let j=i+1;j<6;j++)star.push([0,i,j]);let bank=star.map((_,j)=>j),raw=query(6,star,[],bank),card=query(6,star,[],bank,1e7,true,true);ck(raw.status==="OPEN"&&card.status==="CORE"&&verify(6,star,[],bank,card)&&!card.plus.length&&!card.minus.length,"cardinality obstruction");
 // Select exactly one triple from each complementary pair. No two disjoint
 // triples can cover the six original rows; search only for a separation
 // fixture, not for a witness of either campaign source.
 let pair=star.map(c=>[c,Array.from({length:6},(_,i)=>i).filter(i=>!c.includes(i))]),counter=null;
 for(let a=0;a<2**pair.length&&!counter;a++){let C=pair.map((p,j)=>p[(a>>j)&1]),z=query(6,C,[],bank,1e7,true,true);if(z.status==="OPEN"){ck(C.every((c,i)=>C.every((d,j)=>i===j||c.some(r=>d.includes(r)))),"pair intersection");counter={C,z,mask:a}}}
 ck(counter,"even cardinality-enhanced receiver incomplete");
 let seed=369603,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},uniform={sources:0,queries:0,subsets:0,cores:0,witness:0,open:0,openUnsat:0,newCores:0,globalChecks:0,caps:0};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<3+rnd(9);j++){let a=new Set;while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%4===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[];for(let x=0;x<2**m;x++){uniform.subsets++;let a=Array(n).fill(0),y=[];for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}for(let k=0;k<3;k++){let B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),pins=B.filter(()=>rnd(5)===0),z=query(n,C,pins,B,1e7,true,true),old=query(n,C,pins,B),yes=Y.some(y=>pins.every(j=>y.includes(j))&&y.every(j=>B.includes(j)));uniform.queries++;ck(verify(n,C,pins,B,z)&&z.status!=="UNKNOWN","uniform replay");if(z.status==="CORE"){ck(!yes,"false uniform core");uniform.cores++;if(old.status==="OPEN")uniform.newCores++;for(let y of Y){uniform.globalChecks++;ck(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j)),"false global uniform core")}}else if(z.status==="WITNESS"){ck(yes,"false uniform witness");uniform.witness++}else{uniform.open++;if(!yes)uniform.openUnsat++}ck(query(n,C,pins,B,z.work-1,true,true).status==="UNKNOWN","uniform cap");uniform.caps++}uniform.sources++}
 return {fixture:{n:6,C:star,raw,cardinality:card},counter,uniform};
}
module.exports={query,verify,campaign,replay,actual,cardinalityCampaign};if(require.main===module){let card=process.argv.includes('--cardinality');console.log(JSON.stringify({cardinality:card,tests:campaign(card),results:actual(card),...(card?{cardinalityControls:cardinalityCampaign()}:{})}))}
