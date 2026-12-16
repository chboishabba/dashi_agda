import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
// Restricted consumer of the existing complete support and integer-donor
// bounds. No new quotient, no claim of polynomial worst-case separation.
const D=1000000;
const FIX='d20fe421f66f2d6feea606619971d73181ba35c0';
const DONOR='51692cbe45a3b13dcf9002420b890b80f5086ba4';
const require=(b,m)=>{if(!b)throw Error(m)};
const sum=a=>a.reduce((s,x)=>s+x,0);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function bits(m){let out=[],i=0;while(m){if(m&1n)out.push(i);m>>=1n;i++}return out}
function supports(T,r,cap=180000){
 const n=T.length,d=T[0].length,bs=T.map((_,i)=>1n<<BigInt(i));
 const th=Array.from({length:d},(_,j)=>Array.from({length:Math.min(r,Math.max(...T.map(t=>t[j])))+1},(_,k)=>T.reduce((s,t,i)=>t[j]>=k?s|bs[i]:s,0n)));
 const order=th.map((_,i)=>i).sort((a,b)=>th[b].length-th[a].length);
 let M=new Map([[(1n<<BigInt(n))-1n,0]]),out=new Set,checks=0;
 for(let pos=0;pos<d;pos++){
  let j=order[pos],suffix=T.map(t=>order.slice(pos+1).reduce((s,k)=>s+t[k],0)),viable=Array.from({length:r+1},(_,k)=>suffix.reduce((s,v,i)=>v>=k?s|bs[i]:s,0n)),N=new Map;
  for(let [m,z] of M)for(let k=0;k<th[j].length;k++){
   checks++;let t=m&th[j][k];if(!t)break;
   let v=z+k;if(v>=r){out.add(t);continue}
   t&=viable[r-v];if(t&&(N.get(t)??-1)<v)N.set(t,v);
  }
  M=N;require(M.size+out.size<=cap,'support cap');
 }
 let raw=[...out].map(m=>({m,ix:bits(m)})).sort((a,b)=>b.ix.length-a.ix.length||(a.m<b.m?-1:1)),inv=T.map(()=>[]),max=[];
 for(let {m,ix} of raw){let j=ix.reduce((a,b)=>inv[a].length<=inv[b].length?a:b);if(inv[j].some(t=>(t&m)===m))continue;max.push(ix);for(let i of ix)inv[i].push(m)}
 return {max,checks,raw:out.size};
}
function setup(U,q,r){
 const rank=U.map(sum),active=r=>rank.flatMap((x,i)=>x>=r?[i]:[]),minimal=r=>{let ids=active(r);return ids.filter(i=>!ids.some(j=>j!==i&&U[j].every((x,k)=>x<=U[i][k])))};
 require(r===17,'admitted cutoff');
 const ma=(ids,v)=>new Map(ids.map((i,j)=>[i,v[j]]));
 const t=q.records.find(x=>x.id==='18'),u=q.records.find(x=>x.id==='19a'),z=q.ordinary.find(x=>x.lo===18),y=q.ordinary.find(x=>x.lo===17);
 require(eq(t.ids,active(18))&&eq(u.ids,active(19))&&eq(z.ids,minimal(18))&&eq(y.ids,minimal(17)),'prior scope');
 for(let [x,v] of [[t,t.prices],[u,u.prices],[z,z.weights],[y,y.weights]])require(v.length===x.ids.length&&v.every(y=>Number.isSafeInteger(y)&&y>=0),'prior values');
 for(let x of [z,y]){let s=supports(x.ids.map(i=>U[i]),x.lo);require(s.max.every(m=>sum(m.map(i=>x.weights[i]))<=D),'ordinary capacity')}
 const A=ma(t.ids,t.prices),P19=ma(u.ids,u.prices),w18=ma(z.ids,z.weights),w17=ma(y.ids,y.weights);
 const B=new Map(active(18).map(i=>[i,(P19.get(i)??0)+D-(w18.get(i)??0)])),ids=active(r),T=ids.map(i=>U[i]);
 const a=ids.map(i=>A.get(i)??0),b=ids.map(i=>B.get(i)??0),p0=ids.map(i=>(A.get(i)??0)+D-(w17.get(i)??0)),s=supports(T,r);
 return {ids,T,a,b,p0,s,baseline:T.reduce((s,v)=>s+sum(v)-r+1,0)};
}
function engine(a,b,M,cap=15000000){
 const n=a.length,post=a.map(()=>[]);for(let m of M)for(let i of m)post[i].push(m);
 const meter={nodes:0,families:0};
 // A supplied threshold represents a certified lower bound for the max
 // (singleton bound -p_i or zero for the nonnegative violation consumer).
 // The returned value is max(threshold, actual max over nonsingletons).
 function maxViolation(m,p,fixed=-1,best=0,witness=null){
  require(m.every(i=>i>=0&&i<n)&& (fixed<0||m.includes(fixed)),'family domain');
  meter.families++;
  let ix=m.filter(i=>i!==fixed).sort((i,j)=>Math.max(Math.abs(a[j]+D-p[j]),Math.abs(b[j]+D-p[j]))-Math.max(Math.abs(a[i]+D-p[i]),Math.abs(b[i]+D-p[i]))||i-j),l=ix.length;
  let P=Array(l+1).fill(0),Q=P.slice(),P2=P.slice(),Q2=P.slice(),path=fixed<0?[]:[fixed];
  for(let j=l-1;j>=0;j--){let i=ix[j],r=p[i]-D;P[j]=P[j+1]+Math.max(0,a[i]-r);Q[j]=Q[j+1]+Math.max(0,b[i]-r);P2[j]=P2[j+1]+Math.max(0,D*Math.ceil(a[i]/D)-r);Q2[j]=Q2[j+1]+Math.max(0,D*Math.ceil(b[i]/D)-r)}
  function dfs(j,x,y,r,c){
   require(++meter.nodes<=cap,'node cap: no certificate');
   let ub=Math.min(x-r+P[j],y-r+Q[j],D*Math.floor(x/D)-r+P2[j],D*Math.floor(y/D)-r+Q2[j])-D;
   if(ub<=best)return;
   if(c>1){let v=D*Math.floor(Math.min(x,y)/D)-r-D;if(v>best){best=v;if(witness)witness.splice(0,witness.length,...path)}}
   if(j===l)return;
   let i=ix[j],rr=p[i]-D,u=Math.min(x+a[i]-r-rr+P[j+1],y+b[i]-r-rr+Q[j+1]),v=Math.min(x-r+P[j+1],y-r+Q[j+1]);
   function inc(){path.push(i);dfs(j+1,x+a[i],y+b[i],r+rr,c+1);path.pop()}
   if(u>=v){inc();dfs(j+1,x,y,r,c)}else{dfs(j+1,x,y,r,c);inc()}
  }
  dfs(0,fixed<0?0:a[fixed],fixed<0?0:b[fixed],fixed<0?0:p[fixed]-D,fixed<0?0:1);
  return best;
 }
 function verify(p){require(p.length===n&&p.every(x=>Number.isSafeInteger(x)&&x>=0)&&sum(p)+sum(a)+sum(b)+n*D<Number.MAX_SAFE_INTEGER,'price domain');let mx=0;for(let m of M)mx=maxViolation(m,p,-1,mx);require(mx===0,'invalid price');return mx}
 // Exact largest safe coordinate decrement, given a valid input.
 function decrease(p,i,witness=null){
  if(!p[i])return 0;
  let v=-p[i];for(let m of post[i]){v=maxViolation(m,p,i,v,witness);if(v>=0)break}
  require(v<=0,'invalid predecessor');if(v<0){p[i]+=v;return -v}return 0;
 }
 function frequencies(p){let freq=Array(n).fill(0);for(let i=0;i<n;i++){if(!p[i])continue;let v=-p[i],w=[];for(let m of post[i]){v=maxViolation(m,p,i,v,w);if(v>=0)break}for(let j of w)if(j!==i)freq[j]++}return freq}
 function exchange(p,pivot,delta){
  let trial=p.slice();trial[pivot]+=delta;let adjacent=[...new Set(post[pivot].flat())].filter(i=>i!==pivot).sort((i,j)=>post[i].length-post[j].length||i-j),saved=0;
  for(let i of adjacent)saved+=decrease(trial,i);
  saved+=decrease(trial,pivot);return {trial,saved,accepted:sum(trial)<sum(p)};
 }
 return {maxViolation,verify,decrease,frequencies,exchange,meter,post};
}
function controls(){
 let seed=369,cases=0,subsets=0,conditional=0;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let n=1;n<=8;n++)for(let k=0;k<80;k++){
  let a=Array.from({length:n},()=>rand(5000001)),b=Array.from({length:n},()=>rand(5000001)),p=Array.from({length:n},()=>rand(5000001)),m=a.map((_,i)=>i),e=engine(a,b,[m],100000);
  for(let fixed=-1;fixed<n;fixed++){
   let threshold=fixed<0?0:-p[fixed],best=threshold,w=[];
   for(let mask=0;mask<2**n;mask++){
    if(fixed>=0&&!(mask&(1<<fixed)))continue;
    let ix=m.filter(i=>mask&(1<<i));if(ix.length<2)continue;subsets++;
    let v=D*(Math.floor(Math.min(sum(ix.map(i=>a[i])),sum(ix.map(i=>b[i])))/D)+ix.length-1)-sum(ix.map(i=>p[i]));best=Math.max(best,v);
   }
   let actual=e.maxViolation(m,p,fixed,threshold,w);require(actual===best,'max oracle');
   if(w.length){let v=D*(Math.floor(Math.min(sum(w.map(i=>a[i])),sum(w.map(i=>b[i])))/D)+w.length-1)-sum(w.map(i=>p[i]));require(v===actual&&(fixed<0||w.includes(fixed)),'witness oracle')}
   conditional+=fixed>=0;cases++;
  }
 }
 let refused=false;try{engine([0,0],[0,0],[[0,1]],0).maxViolation([0,1],[0,0])}catch(e){refused=e.message.includes('node cap')}require(refused,'refusal control');
 return {cases,subsets,conditional,zero_cap_refusal:refused};
}
function campaign(z){
 const {a,b,p0,s,ids,baseline}=z,n=ids.length,ix=ids.map((_,i)=>i);
 // All attempts charged separately; a refused trial never replaces best.
 const e=engine(a,b,s.max,30000000);e.verify(p0);
 let best=p0.slice(),arms=[];
 const orders=[ix.slice().sort((i,j)=>p0[j]-p0[i]||i-j),ix.slice().sort((i,j)=>p0[i]-p0[j]||i-j),ix.slice().sort((i,j)=>e.post[i].length-e.post[j].length||i-j),ix.slice().sort((i,j)=>e.post[j].length-e.post[i].length||i-j),ix.slice(),ix.slice().reverse(),...Array.from({length:6},(_,k)=>ix.slice().sort((i,j)=>((i*7919+369*(k+1))%997)-((j*7919+369*(k+1))%997)||i-j))];
 for(let ord of orders){let p=p0.slice(),n0=e.meter.nodes,f0=e.meter.families;try{for(let i of ord)e.decrease(p,i)}catch(err){if(!err.message.includes('node cap'))throw err;arms.push({status:'UNKNOWN',nodes:e.meter.nodes-n0,families:e.meter.families-f0});break}if(sum(p)<sum(best))best=p;arms.push({status:'COMPLETE',total:sum(p),nodes:e.meter.nodes-n0,families:e.meter.families-f0})}
 let exchanges=[];
 for(let round=-1;round<3;round++){
  let before=sum(best),freq;
  try{freq=e.frequencies(best)}catch(err){if(!err.message.includes('node cap'))throw err;break}
  let pivots=ix.slice().sort((i,j)=>freq[j]-freq[i]||i-j).slice(0,round<0?18:8),delta=round<0?250000:round===0?500000:round===1?1000000:250000;
  for(let pivot of pivots){
   let n0=e.meter.nodes,f0=e.meter.families,x;
   try{x=e.exchange(best,pivot,delta)}catch(err){if(!err.message.includes('node cap'))throw err;exchanges.push({status:'UNKNOWN',nodes:e.meter.nodes-n0,families:e.meter.families-f0});break}
   if(x.accepted)best=x.trial;
   exchanges.push({round,pivot:ids[pivot],delta,saved:x.saved,accepted:x.accepted,total:sum(x.trial),nodes:e.meter.nodes-n0,families:e.meter.families-f0});
   if(round<0&&baseline-Math.floor(sum(best)/D)>baseline-Math.floor(sum(p0)/D))break;
  }
  if(round>=0&&sum(best)===before)break;
 }
 let v=engine(a,b,s.max,8000000);v.verify(best);
 return {prices:best,total:sum(best),lower:baseline-Math.floor(sum(best)/D),arms,exchanges,meter:e.meter,verification:v.meter};
}
function run(U,q,receipt,discover=false){
 require(U.length===170&&U.every(v=>v.length===15),'fixture dimension');
 let z=setup(U,q,17),e=engine(z.a,z.b,z.s.max,8000000);
 require(eq(receipt.ids,z.ids)&&receipt.scale===D&&receipt.lo===17,'receipt scope');
 e.verify(receipt.prices);let total=sum(receipt.prices),lower=z.baseline-Math.floor(total/D);
 require(total===receipt.price_total&&lower===receipt.lower&&1071-862+lower===receipt.global_lower,'receipt expenditure');
 let out={controls:controls(),supports:z.s.max.length,prefix_checks:z.s.checks,raw:z.s.raw,lower,total,global_lower:receipt.global_lower,verification:e.meter};
 if(discover)out.discovery=campaign(z);
 return out;
}
function main(){
 const root=new URL('./fixtures/',import.meta.url);
 const read=(name,sha)=>{let b=readFileSync(new URL(name,root));if(sha)require(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')===sha,'source pin '+name);return b.toString()};
 const s=read('jmd_monster_prime_exponents.txt',FIX).trim(),rows=s.match(/.{30}/g);require(rows.length===194,'original records');
 const U=[...new Set(rows)].map(s=>s.match(/../g).map(Number)),q=JSON.parse(read('jmd_monster_multidonor_integer_receipt.json',DONOR)),receipt=JSON.parse(read('jmd_monster_rank17_productive_receipt.json'));
 require(receipt.fixture===FIX&&receipt.previous_receipt===DONOR,'receipt pins');
 console.log(JSON.stringify(run(U,q,receipt,process.argv.includes('--discover'))));
}
main();
