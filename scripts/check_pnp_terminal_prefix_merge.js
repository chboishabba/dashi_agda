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
 function run(n,s,read,cap){
  const B=new Mix.Work(cap),stats={reused:0,probes:0,miters:0,discrepancies:0};
  let C={gates:[],out:0},k=0n;
  const finish=z=>({...z,consumed:String(k),work:cap-B.left,stats});
  try{
   ck(Number.isSafeInteger(n)&&n>=1&&n<=256&&Number.isSafeInteger(s)&&s>=0,'bounds');
   for(;k<(1n<<BigInt(n));k++){
    B.pay(1+n);let b=read(k),z=merge(n,s,C,k,b,B,stats);
    if(z.status==='EMPTY')return finish({status:'HIGH'});
    if(z.status!=='MATCH')return finish({status:'UNKNOWN'});
    C=z.code;
   }
   return finish({status:'LOW',code:C});
  }catch(e){if(e instanceof Mix.Refusal||e instanceof RangeError)return finish({status:'UNKNOWN'});throw e}
 }
 return {merge,run}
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
module.exports={kernel,campaign};
if(require.main===module){const Mix=require('./check_pnp_mixed_source_certificate_20261129.js'),K=require('./check_pnp_section103_full_circuit_hit_20261202.js')(Mix),M=require('./check_pnp_section111_compact_miter_20261203.js').kernel(Mix);console.log(JSON.stringify(campaign(Mix,K,M)))}
