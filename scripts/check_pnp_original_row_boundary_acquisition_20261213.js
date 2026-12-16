// Original one-row boundary acquisition. Optional reference, not a default solver.
// Donors: dashiCORE 17626a7f (direct owner); existing liveFold/auditHistory.
// Classical articulation/component decomposition and sum-product DP.
"use strict";
const L=require("./check_pnp_ndim_boundary_fabric_20261210.js");
const bit=i=>1n<<BigInt(i), ck=(v,m)=>{if(!v)throw Error(m)};
function acquire(rows,cols,cap=1000000,{history=false,maxStates=4096}={}){
 let work=0,arms=0,peak=0,localCalls=0,cut=-1;
 const pay=(n=1)=>{ck(Number.isSafeInteger(n)&&n>=0,"charge");if(n>cap-work)throw "budget";work+=n};
 const out=(status,x={})=>({status,work,arms,peak,localCalls,cut,...x});
 try{
  ck(Number.isSafeInteger(rows)&&rows>=0&&Number.isSafeInteger(cap)&&cap>=0,"admission");
  const W=1+Math.ceil((rows+cols.length)/32);
  pay(W*(rows+cols.length+1));
  const all=(1n<<BigInt(rows))-1n,post=Array.from({length:rows},()=>[]),supports=[],ids=new Map();
  for(let i=0;i<rows;i++){pay(W);ids.set(bit(i),i)}
  for(let v=0;v<cols.length;v++){
   pay(W);let u=cols[v];ck(typeof u==="bigint"&&u>0n&&!(u&~all),"support");
   let rs=[];while(u){pay(W);let b=u&-u;u^=b;let r=ids.get(b);rs.push(r);post[r].push(v)}supports.push(rs);
  }
  for(let r=0;r<rows;r++){pay();if(!post[r].length)return out("EMPTY",{count:"0"});if(cut<0||post[r].length>post[cut].length)cut=r}
  if(cut<0)return out("UNKNOWN",{reason:"no cut"});
  // Delete only the original shared row; never duplicate a column owner.
  const seenR=new Uint8Array(rows),seenV=new Uint8Array(cols.length),parts=[];
  seenR[cut]=1;
  for(let r=0;r<rows;r++){
   pay();if(seenR[r])continue;let rs=[r],vs=[];seenR[r]=1;
   for(let k=0;k<rs.length;k++)for(const v of post[rs[k]]){
    pay();if(seenV[v])continue;seenV[v]=1;vs.push(v);
    for(const j of supports[v]){pay();if(!seenR[j]){seenR[j]=1;rs.push(j)}}
   }
   parts.push({rs,vs});
  }
  for(let v=0;v<cols.length;v++){pay();if(!seenV[v]){ck(supports[v].length===1&&supports[v][0]===cut,"lost owner");parts.push({rs:[],vs:[v]})}}
  arms=parts.length;
  if(arms<2)return out("UNKNOWN",{reason:"selected row does not split"});
  const b=bit(cut),bank=[];
  function local(p,paid){
   localCalls++;
   let rs=p.rs.slice();if(paid)rs.push(cut);let ix=new Map(rs.map((r,i)=>[r,i])),cs=[],vs=[];
   pay(W*(rs.length+1));
   for(const v of p.vs){pay(W);if(!paid&&(cols[v]&b))continue;let m=0n;for(const r of supports[v]){pay(W);ck(ix.has(r),"local scope");m|=bit(ix.get(r))}ck(m>0n,"local support");cs.push(m);vs.push(v)}
   let z;
   if(!rs.length){ck(!cs.length,"empty scope");z={status:"WITNESS",count:"1",witness:"0",peak:1}}
   else {z=L.liveFold(rs.length,cs,cap-work,{history,maxStates,order:"retire"});pay(z.work);peak=Math.max(peak,z.peak);}
   if(z.status==="UNKNOWN")throw "local refusal";
   let c=BigInt(z.count),w=0n;
   if(c){let t=BigInt(z.witness);for(let i=0;i<vs.length;i++){pay(W);if(t&bit(i))w|=bit(vs[i])}}
   return {c,w,...(history?{rs,vs,columns:cs.map(String),history:z.history??null}: {})};
  }
  // Exact count and one witness for the two possible payments.
  // Full local history mode preserves every path; no global product.
  let c0=1n,c1=0n,w0=0n,w1=0n;
  for(const p of parts){
   const a=local(p,0),d=local(p,1);
   pay(8*W);
   const n0=c0*a.c,n1=c1*a.c+c0*d.c;
   const v0=w0|a.w,v1=c1&&a.c?w1|a.w:w0|d.w;
   c0=n0;c1=n1;w0=v0;w1=v1;
   if(history)bank.push([a,d].map(x=>({...x,c:String(x.c),w:String(x.w)})));
  }
  if(!c1)return out("EMPTY",{count:"0",...(history?{bank}: {})});
  let covered=0n;
  for(let v=0;v<cols.length;v++){pay(W);if(w1&bit(v)){ck(!(covered&cols[v]),"original overlap");covered|=cols[v]}}
  ck(covered===all,"original coverage");
  return out("WITNESS",{count:String(c1),witness:String(w1),...(history?{bank}: {})});
 }catch(e){if(e==="budget"||e==="local refusal")return out("UNKNOWN",{reason:e});throw e}
}
function star(n){
 const cols=[],s=bit(2*n);
 for(let i=0;i<n;i++){const a=bit(i),b=bit(i+n);cols.push(a|b,a,b,a|b|s,a|s)}
 return {rows:2*n+1,cols};
}
function brute(rows,cols){let count=0n,all=bit(rows)-1n;
 function go(i,m){if(i===cols.length){if(m===all)count++;return}go(i+1,m);if(!(m&cols[i]))go(i+1,m|cols[i])}go(0,0n);return count}
// Qualification-only exhaustive reopening of the factored relation.
// Never use this Cartesian traversal in ordinary acquisition.
function checkAllPaths(rows,cols,z){
 const all=bit(rows)-1n,expected=new Set();
 for(let k=0;k<2**cols.length;k++){
  let m=0n,ok=true;for(let v=0;v<cols.length;v++)if(k>>v&1){if(m&cols[v]){ok=false;break}m|=cols[v]}
  if(ok&&m===all)expected.add(String(k));
 }
 let S0=[0n],S1=[];
 for(const arm of z.bank??[]){
  const paths=arm.map(x=>{
   if(x.c==="0")return [];
   if(!x.history){ck(x.rs.length===0&&x.vs.length===0&&x.c==="1","empty local section");return [0n]}
   const cs=x.columns.map(BigInt),A=L.auditHistory(x.rs.length,cs,x.history),out=[];
   for(let i=0n;i<A.count;i++){
    let p=BigInt(L.reopenHistory(x.rs.length,cs,x.history,i,()=>{},A).witness),w=0n;
    for(let j=0;j<x.vs.length;j++)if(p&bit(j))w|=bit(x.vs[j]);out.push(w)
   }
   return out;
  });
  const [a,b]=paths,product=(x,y)=>x.flatMap(u=>y.map(v=>u|v));
  [S0,S1]=[product(S0,a),[...product(S1,a),...product(S0,b)]];
 }
 const found=new Set(S1.map(String));
 ck(found.size===S1.length&&found.size===expected.size&&[...found].every(w=>expected.has(w)),"complete original relation");
 return found.size;
}
function campaign(){
 let seed=1548,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let checked=0,positive=0,empty=0,refused=0,tiny=0,archiveChecks=0,fullRelationPaths=0;
 for(let i=0;i<800;i++){
  const r=1+rnd(7),cols=Array.from({length:1+rnd(11)},()=>BigInt(1+rnd((1<<r)-1))),e=brute(r,cols);
  const z=acquire(r,cols,1000000,{history:true});
  if(z.status==="UNKNOWN"){refused++;continue}
  ck(BigInt(z.count)===e,"random count");checked++;if(e)positive++;else empty++;
  for(const arm of z.bank??[])for(const x of arm)if(x.history){const a=L.auditHistory(x.rs.length,x.columns.map(BigInt),x.history);ck(a.count===BigInt(x.c),"local archive count");archiveChecks++}
  fullRelationPaths+=checkAllPaths(r,cols,z);
  const b=acquire(r,cols,rnd(50),{history:true});if(b.status==="UNKNOWN")tiny++;else ck(BigInt(b.count)===e,"cap correctness");
 }
 let controls=[];
 for(const n of [2,4,8,12,24,48,96]){
  const {rows,cols}=star(n),z=acquire(rows,cols,10000000,{history:true});
  ck(z.status==="WITNESS"&&BigInt(z.count)===BigInt(n)*2n**BigInt(n),"star count");
  let nodes=0,arcs=0;
  for(const arm of z.bank)for(const x of arm)if(x.history){
   const a=L.auditHistory(x.rs.length,x.columns.map(BigInt),x.history);ck(a.count===BigInt(x.c),"star history");
   nodes+=x.history.layers.reduce((a,l)=>a+l.from.length,0);arcs+=x.history.layers.reduce((a,l)=>a+l.arcs.length,0);
  }
  const natural=L.liveFold(rows,cols,1000000,{history:true,order:"retire"}),greedy=L.liveFold(rows,cols,1000000,{history:true,order:"greedy"});
  for(const q of [natural,greedy])if(q.status!=="UNKNOWN")ck(q.count===z.count,"matched source count");
  controls.push({n,count:z.count,work:z.work,arms:z.arms,peak:z.peak,nodes,arcs,retire:{status:natural.status,work:natural.work,peak:natural.peak},greedy:{status:greedy.status,work:greedy.work,peak:greedy.peak}})
 }
 return {checked,positive,empty,refused,tiny,archiveChecks,fullRelationPaths,controls};
}
module.exports={acquire,star,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
