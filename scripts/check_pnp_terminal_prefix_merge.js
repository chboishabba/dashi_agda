// Compact prefix-consumer merge with actual §103 sample source and §111 miter.
// This finite CEGIS implementation does not assert polynomial iteration count.
const ck=(x,m)=>{if(!x)throw Error(m||'prefix merge')};
const seq=n=>Array.from({length:n},(_,i)=>i);
function kernel(Mix,K,Miter){
 const toB2=C=>({gates:C.gates.map(([op,a,b])=>[op,a+2,b+2]),out:C.out+2});
 function merge(n,s,C,k,b,B,stats){
  ck(typeof k==='bigint'&&k>=0n&&k<(1n<<BigInt(n))&&(b===0||b===1),'literal update');
  if(K.standardAt(n,C,k,B)===b){stats.reused++;return {status:'MATCH',code:C}}
  let samples=[[k,b]],seen=new Set([String(k)]);
  for(;;){
   B.pay();stats.probes++;
   let z=K.solveSamples(n,s,samples,B);
   if(z.status==='EMPTY')return {status:'EMPTY'};
   if(z.status!=='WITNESS')return {status:'UNKNOWN'};
   const p={gates:z.gates,out:z.out};
   ck(K.standardAt(n,p,k,B)===b,'new bit');
   if(k===0n)return {status:'MATCH',code:p};
   let m=Miter.solve(n,toB2(C),toB2(p),0n,k,B.left,'watched');B.pay(m.work);stats.miters++;
   if(m.status==='AGREE')return {status:'MATCH',code:p};
   if(m.status!=='DISAGREE')return {status:'UNKNOWN'};
   let i=BigInt(m.address);ck(i>=0n&&i<k&&!seen.has(String(i)),'fresh exact discrepancy');
   let v=K.standardAt(n,C,i,B);ck(K.standardAt(n,p,i,B)!==v);
   seen.add(String(i));B.pay(1+n);samples.push([i,v]);stats.discrepancies++;
  }
 }

 // Use the global selector projection as a whole-prefix acquisition
 // operator. Still independently verify a positive result via §111.
 function mergeGlobal(n,s,C,k,b,B,stats,factor=false){
  ck(typeof k==='bigint'&&k>=0n&&k<(1n<<BigInt(n))&&(b===0||b===1),'literal update');
  if(K.standardAt(n,C,k,B)===b){stats.reused++;return {status:'MATCH',code:C}}
  stats.globalProbes=(stats.globalProbes??0)+1;
  let z=(factor==='demand'?K.solveDemandFactorMerge:factor==='affine'?K.solveAffineFactorMerge:factor?K.solveFactorMerge:K.solveGlobalMerge)(n,s,C,k,b,B);
  stats.globalPeak=Math.max(stats.globalPeak??0,z.peak??0);
  if(z.status==='EMPTY')return {status:'EMPTY'};
  if(z.status!=='WITNESS')return {status:'UNKNOWN'};
  let p={gates:z.gates,out:z.out};
  ck(K.standardAt(n,p,k,B)===b,'global incoming bit');
  if(k===0n)return {status:'MATCH',code:p};
  let m=Miter.solve(n,toB2(C),toB2(p),0n,k,B.left,'watched');B.pay(m.work);stats.miters++;
  ck(m.status!=='DISAGREE','global projection disagreement');
  return m.status==='AGREE'?{status:'MATCH',code:p}:{status:'UNKNOWN'};
 }
 function mergeHybrid(n,s,C,k,b,B,stats,factor=false){
  let A=new Mix.Work(Math.floor(B.left/2)),z;
  try{z=mergeGlobal(n,s,C,k,b,A,stats,factor)}
  catch(e){if(!(e instanceof Mix.Refusal)&&!(e instanceof RangeError))throw e;z={status:'UNKNOWN'}}
  finally{B.pay(A.cap-A.left)}
  if(z.status!=='UNKNOWN')return z;
  stats.globalFallbacks=(stats.globalFallbacks??0)+1;
  return merge(n,s,C,k,b,B,stats);
 }


 // The actual standard AND/OR/NOT basis, NOT the older B2 XOR budget.
 // Rebuild only live old gates, then set the single incoming bit.
 function pointPatch(n,s,C,k,b,B){
  ck(Number.isSafeInteger(n)&&n>=1&&typeof k==='bigint'&&k>=0n&&k<(1n<<BigInt(n))&&(b===0||b===1),'point patch input');
  ck(C.gates.length<=s,'old gate cap');
  let gates=[],map=new Map(),memo=new Map();
  function emit(op,a,d){
   B.pay(4);if((op===8||op===14)&&a===d)return a;
   if(op===3){let q=gates[a-n];if(q&&q[0]===3)return q[1];d=a}
   else if(a>d)[a,d]=[d,a];
   let key=[op,a,d].join(','),v=memo.get(key);if(v!==undefined)return v;
   v=n+gates.length;gates.push([op,a,d]);memo.set(key,v);return v
  }
  function copy(i){
   B.pay();ck(Number.isSafeInteger(i)&&i>=0&&i<n+C.gates.length,'old wire');if(i<n)return i;
   if(map.has(i))return map.get(i);
   let [op,a,d]=C.gates[i-n];ck((op===8||op===14||op===3&&a===d)&&a>=0&&d>=0&&a<i&&d<i,'old standard code');
   let z=emit(op,copy(a),copy(d));map.set(i,z);return z
  }
  let old=copy(C.out),live=gates.length,mask=null;
  for(let i=0;i<n;i++){B.pay(1+n);let x=k>>BigInt(i)&1n?i:emit(3,i,i);mask=mask===null?x:emit(8,mask,x)}
  let out=b?emit(14,old,mask):emit(8,old,emit(3,mask,mask));
  ck(gates.length<=live+2*n+1,'standard point patch gate count');
  if(gates.length>s)return null;
  let p={gates,out};ck(K.standardAt(n,p,k,B)===b,'patch incoming bit');return p
 }
 function mergePatchFactor(n,s,C,k,b,B,stats){
  if(K.standardAt(n,C,k,B)===b){stats.reused++;return {status:'MATCH',code:C}}
  stats.patchAttempts=(stats.patchAttempts??0)+1;
  let p=pointPatch(n,s,C,k,b,B);
  if(p){stats.patchAccepted=(stats.patchAccepted??0)+1;return {status:'MATCH',code:p}}
  return mergeHybrid(n,s,C,k,b,B,stats,true)
 }


 // §59: use the retained quantified query in the actual original
 // prefix lifecycle. Finite reference only; no polynomial oracle.
 function mergeQuantified(n,s,C,k,b,B,stats){
  if(K.standardAt(n,C,k,B)===b){stats.reused++;return {status:'MATCH',code:C}}
  const Q=K.compileQuantifiedMerge(n,s,C,k,b,B);
  const z=K.quantifiedSelfReduce(Q,K.quantifiedReference,B);
  stats.quantifiedCalls=(stats.quantifiedCalls??0)+z.calls;
  if(z.status!=='WITNESS')return {status:z.status};
  ck(K.standardAt(n,z.code,k,B)===b,'original incoming bit');
  return {status:'MATCH',code:z.code}
 }

 function run(n,s,read,cap,mode='cegis'){
  const B=new Mix.Work(cap),stats={reused:0,probes:0,miters:0,discrepancies:0};
  let C={gates:[],out:0},k=0n;
  const finish=z=>({...z,consumed:String(k),work:cap-B.left,stats});
  try{
   ck(Number.isSafeInteger(n)&&n>=1&&n<=256&&Number.isSafeInteger(s)&&s>=0,'bounds');
   for(;k<(1n<<BigInt(n));k++){
    B.pay(1+n);let b=read(k),z=(mode==='quantified-reference'?mergeQuantified:mode==='patch-factor'?mergePatchFactor:mode==='global'||mode==='factor'||mode==='affine-factor'||mode==='demand-factor'?mergeGlobal:mode==='hybrid'||mode==='factor-hybrid'?mergeHybrid:merge)(n,s,C,k,b,B,stats,mode==='demand-factor'?'demand':mode==='affine-factor'?'affine':mode==='factor'||mode==='factor-hybrid');
    if(z.status==='EMPTY')return finish({status:'HIGH'});
    if(z.status!=='MATCH')return finish({status:'UNKNOWN'});
    C=z.code;
   }
   return finish({status:'LOW',code:C});
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return finish({status:'UNKNOWN'});throw e}
 }
 return {mergeQuantified,merge,mergeGlobal,mergeHybrid,pointPatch,mergePatchFactor,run}
}
function campaign(Mix,K,Miter){
 const P=kernel(Mix,K,Miter);let checks=0,low=0,high=0,unknown=0,stats={reused:0,probes:0,miters:0,discrepancies:0},rows=[];
 function inventory(n,s){let D=new Set();function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}visit([]);return D}
 for(let [n,s] of [[1,0],[1,1],[2,0],[2,1],[3,1]]){
  const D=inventory(n,s),N=2**n,words=n<=2?seq(2**N).map(BigInt):[...D].map(BigInt).concat(seq(32).map(i=>BigInt((i*73)%256)));
  let row={n,s,cases:words.length,low:0,high:0,unknown:0,work:0};
  for(let x of words){
   let z=P.run(n,s,i=>Number(x>>i&1n),2000000);
   if(z.status==='LOW'){ck(D.has(String(x))&&K.standardReplay(n,z.code)===x);low++;row.low++}
   else if(z.status==='HIGH'){ck(!D.has(String(x)));high++;row.high++}
   else {unknown++;row.unknown++}
   for(let k in stats)stats[k]+=z.stats[k];checks++;row.work+=z.work;
  }
  rows.push(row)
 }
 let B=new Mix.Work(1000000),sample=[[0n,0],[1n<<127n,1]];
 let C=K.compileSamples(128,0,sample,B);ck(C.nv<1000&&C.F.length<4000);
 let r=K.solveSamples(128,0,sample,B);ck(r.status==='WITNESS'&&r.out===127);
 ck(P.run(2,1,()=>0,0).status==='UNKNOWN');
 return {checks,low,high,unknown,stats,rows,sparse:{n:128,variables:C.nv,clauses:C.F.length,work:1000000-B.left}}
}

 // Section38: adversarial but legal exact sample selector. The true
 // table is a singleton at the last address; each wrong candidate
 // adds exactly one fresh prefix point. The actual compact miter
 // must return that point. Not a lower bound on the watched selector.
function pointPair(n,k,j=null){
 let gates=[],add=(op,a,b)=>{gates.push([op,a,b]);return n+gates.length-1};
 function point(i){let out=null;for(let b=0;b<n;b++){
  let v=(i>>BigInt(b)&1n)?b:add(3,b,b);
  out=out===null?v:add(8,out,v);
 }return out}
 let out=point(k);if(j!==null)out=add(14,out,point(j));
 return {gates,out};
}
function adversarialCampaign(Mix,K,Miter){
 let rows=[];
 for(let n=2;n<=5;n++){
  const N=1n<<BigInt(n),k=N-1n,s=3*n,old={gates:[[3,0,0],[8,0,n]],out:n+1};
  const forced={...K,solveSamples(n0,s0,samples,B){
   ck(n0===n&&s0===s);let used=new Set(samples.map(([i])=>String(i))),j=0n;
   while(j<k&&used.has(String(j))){B.pay();j++}
   const p=pointPair(n,k,j<k?j:null);ck(p.gates.length<=s);
   for(let [i,b] of samples)ck(K.standardAt(n,p,i,B)===b,'valid adversarial sample candidate');
   return {status:'WITNESS',...p};
  }};
  const P=kernel(Mix,forced,Miter),B=new Mix.Work(100000000);
  const stats={reused:0,probes:0,miters:0,discrepancies:0};
  const z=P.merge(n,s,old,k,1,B,stats);
  ck(z.status==='MATCH'&&stats.discrepancies===Number(k)&&stats.probes===Number(N),'tight refinement count');
  ck(K.standardReplay(n,z.code)===(1n<<k),'original singleton');
  rows.push({n,s,discrepancies:stats.discrepancies,probes:stats.probes,work:100000000-B.left});
 }
 return rows;
}

function globalCampaign(Mix,K,Miter){
 const P=kernel(Mix,K,Miter),rows=[];
 let comparisons=0,low=0,high=0,unknown=0,sourceChecks=0,globalProbes=0;
 function inventory(n,s){let D=new Set();function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}visit([]);return D}
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++){
  let D=inventory(n,s),N=1<<n;
  // Exact retained-selector equivalence on every small seed.
  for(let k=0;k<N;k++)for(let b=0;b<2;b++){
   let old={gates:[],out:0},B=new Mix.Work(2000000),C=K.compileGlobalMerge(n,s,old,BigInt(k),b,B);
   for(let seed=0n;seed<(1n<<BigInt(C.A.inputs.length));seed++){
    let x=C.A.extend(seed).x,p=C.A.decode(x);
    let bad=seq(k).some(i=>K.standardAt(n,p,BigInt(i))!==K.standardAt(n,old,BigInt(i)));
    ck(Mix.valid(C.bad.F,x)===bad,'symbolic quantified projection');sourceChecks++;
   }
  }
  for(let mode of ['global','hybrid']){
   let row={n,s,mode,cases:0,low:0,high:0,unknown:0,work:0,probes:0};
   for(let x=0n;x<(1n<<BigInt(N));x++){
    let z=P.run(n,s,i=>Number(x>>i&1n),2000000,mode),want=D.has(String(x));
    if(z.status==='LOW'){ck(want&&K.standardReplay(n,z.code)===x);low++;row.low++}
    else if(z.status==='HIGH'){ck(!want);high++;row.high++}
    else {unknown++;row.unknown++}
    ck(z.work<=2000000);comparisons++;row.cases++;row.work+=z.work;row.probes+=z.stats.globalProbes??0;
   }
   globalProbes+=row.probes;rows.push(row)
  }
 }
 ck(P.run(2,1,()=>0,0,'global').status==='UNKNOWN');
 ck(P.run(2,1,()=>0,0,'hybrid').status==='UNKNOWN');
 return {comparisons,sourceChecks,low,high,unknown,globalProbes,rows};
}

function factorCampaign(Mix,K,Miter){
 const P=kernel(Mix,K,Miter);let sourceChecks=0,merges=0,mergeCounts={},rows=[],refusals=[];
 for(let n=1;n<=3;n++)for(let s=0;s<=1;s++)for(let k=0;k<1<<n;k++)for(let b=0;b<2;b++){
  let old={gates:[],out:0},B=new Mix.Work(20000000),C=K.compileFactorMerge(n,s,old,BigInt(k),b,B),exists=false;
  for(let seed=0n;seed<1n<<BigInt(C.A.inputs.length);seed++){
   let x=C.A.extend(seed).x,p=C.A.decode(x),bad=seq(k).some(i=>K.standardAt(n,p,BigInt(i))!==K.standardAt(n,old,BigInt(i)));
   ck(C.badAt(x)===bad,'actual factorized address quantifier');if(!bad&&K.standardAt(n,p,BigInt(k))===b)exists=true;sourceChecks++;
  }
  let z=K.solveFactorMerge(n,s,old,BigInt(k),b,B);
  if(z.status==='UNKNOWN')refusals.push({n,s,k,b,exists,work:B.cap-B.left});
  else ck((z.status==='WITNESS')===exists,'factor exact merge');
  if(z.status==='WITNESS')ck(K.standardAt(n,z,BigInt(k))===b&&seq(k).every(i=>K.standardAt(n,z,BigInt(i))===K.standardAt(n,old,BigInt(i))));
  merges++;mergeCounts[z.status]=(mergeCounts[z.status]??0)+1;
 }
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++){
  let D=new Set(),N=1<<n;
  function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}visit([]);
  for(let mode of ['global','factor','factor-hybrid']){
   let row={n,s,mode,low:0,high:0,unknown:0,work:0,peak:0};
   for(let x=0n;x<1n<<BigInt(N);x++){
    let q=P.run(n,s,i=>Number(x>>i&1n),2000000,mode),want=D.has(String(x));
    if(q.status==='LOW'){ck(want&&K.standardReplay(n,q.code)===x);row.low++}else if(q.status==='HIGH'){ck(!want);row.high++}else row.unknown++;
    ck(q.work<=2000000);row.work+=q.work;row.peak=Math.max(row.peak,q.stats.globalPeak??0);
   }rows.push(row)
  }
 }
 ck(P.run(2,1,()=>0,0,'factor-hybrid').status==='UNKNOWN');
 return {sourceChecks,merges,mergeCounts,refusals,rows}
}


function patchCampaign(Mix,K,Miter){
 const P=kernel(Mix,K,Miter);let patches=0,checks=0,refused=0,rows=[];
 for(let n=1;n<=4;n++){
  let codes=[...seq(n).map(out=>({gates:[],out}))];
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let op of [8,14,3])if(op!==3||a===b)codes.push({gates:[[op,a,b]],out:n});
  for(let C of codes)for(let k=0;k<1<<n;k++)for(let b=0;b<2;b++){
   let B=new Mix.Work(1000000),p=P.pointPatch(n,C.gates.length+2*n+1,C,BigInt(k),b,B);ck(p);
   for(let i=0;i<1<<n;i++){ck(K.standardAt(n,p,BigInt(i))===(i===k?b:K.standardAt(n,C,BigInt(i))));checks++}
   patches++;if(!P.pointPatch(n,C.gates.length,C,BigInt(k),b,B))refused++;
  }
 }
 // The exact §38 opponent family: zero prefix, last singleton.
 for(let n=2;n<=10;n++){
  let C={gates:[[3,0,0],[8,0,n]],out:n+1},k=(1n<<BigInt(n))-1n,s=3*n-1,B=new Mix.Work(1000000),stats={reused:0};
  let q=P.mergePatchFactor(n,s,C,k,1,B,stats);ck(q.status==='MATCH'&&stats.patchAccepted===1);
  for(let i=0n;i<=k;i++)ck(K.standardAt(n,q.code,i)===(i===k?1:0));
  rows.push({n,gateCap:s,gates:q.code.gates.length,work:B.cap-B.left})
 }
 // All small original words with the actual complete prefix consumer.
 let counts={LOW:0,HIGH:0,UNKNOWN:0},accepted=0;
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++){
  let D=new Set(),N=1<<n;function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}visit([]);
  for(let x=0n;x<1n<<BigInt(N);x++){
   let z=P.run(n,s,i=>Number(x>>i&1n),2000000,'patch-factor');counts[z.status]++;accepted+=z.stats.patchAccepted??0;
   if(z.status==='LOW')ck(D.has(String(x))&&K.standardReplay(n,z.code)===x);else if(z.status==='HIGH')ck(!D.has(String(x)));
  }
 }
 return {patches,checks,refused,rows,counts,accepted}
}


function affineFactorCampaign(Mix,K,Miter,mode='affine-factor'){
 let P=kernel(Mix,K,Miter),counts={LOW:0,HIGH:0,UNKNOWN:0},work=0,rows=[];
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++){
  let D=new Set();function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}visit([]);
  for(let x=0n;x<1n<<BigInt(1<<n);x++){
   let q=P.run(n,s,i=>Number(x>>i&1n),2000000,mode);counts[q.status]++;work+=q.work;
   if(q.status==='LOW')ck(D.has(String(x))&&K.standardReplay(n,q.code)===x,'literal LOW');
   if(q.status==='HIGH')ck(!D.has(String(x)),'literal HIGH');
   rows.push({n,s,x:String(x),status:q.status,work:q.work});
  }
 }
 return {counts,work,rows}
}


function quantifiedStreamCampaign(Mix,K){
 const P=kernel(Mix,K,null),counts={LOW:0,HIGH:0,UNKNOWN:0},rows=[];
 let calls=0;
 for(let n=1;n<=2;n++)for(let s=0;s<=1;s++){
  const D=new Set();
  function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;
   for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}
  visit([]);
  for(let x=0n;x<1n<<BigInt(1<<n);x++){
   let z=P.run(n,s,i=>Number(x>>i&1n),100000000,'quantified-reference');
   ck(z.status!=='UNKNOWN'&&(z.status==='LOW')===D.has(String(x)),'original stream complete reference');
   if(z.status==='LOW')ck(K.standardReplay(n,z.code)===x);
   counts[z.status]++;calls+=z.stats.quantifiedCalls??0;rows.push({n,s,x:String(x),status:z.status,work:z.work});
  }
 }
 ck(P.run(2,1,()=>0,0,'quantified-reference').status==='UNKNOWN');
 return {counts,calls,rows}
}

module.exports={quantifiedStreamCampaign,affineFactorCampaign,kernel,campaign,adversarialCampaign,globalCampaign,factorCampaign,patchCampaign,pointPair};
if(require.main===module){const Mix=require('./check_pnp_mixed_source_certificate_20261129.js'),K=require('./check_pnp_section103_full_circuit_hit_20261202.js')(Mix),M=require('./check_pnp_section111_compact_miter_20261203.js').kernel(Mix);console.log(JSON.stringify(process.argv[2]==='--quantified'?quantifiedStreamCampaign(Mix,K):process.argv[2]==='--demand-factor'?affineFactorCampaign(Mix,K,M,'demand-factor'):process.argv[2]==='--affine-factor'?affineFactorCampaign(Mix,K,M):process.argv[2]==='--patch'?patchCampaign(Mix,K,M):process.argv[2]==='--factor'?factorCampaign(Mix,K,M):process.argv[2]==='--global'?globalCampaign(Mix,K,M):{ordinary:campaign(Mix,K,M),adversarial:adversarialCampaign(Mix,K,M)}))}
