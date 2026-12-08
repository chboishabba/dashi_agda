'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Classical dual-Horn greatest model, original support reverse-search and exact pruning. No uniform SAT claim.
function reverse(K,n,Q,x,cap,maxNodes=4096){
 const B=new K.Work(cap),bit=v=>1n<<BigInt(v-1),ck=(b,m)=>{if(!b)throw Error(m)},all=(1n<<BigInt(n))-1n,stats={nodes:0,forced:0,branches:0,leaves:0,maxDepth:0},nodes=[];
 try{
  ck(Number.isSafeInteger(n)&&n>=1&&x>=0n&&x<=all&&Q.defect>0&&Number.isSafeInteger(maxNodes)&&maxNodes>=0,"source");
  const H=Q.F.slice(0,-1),R=Q.F.at(-1);ck(Array.isArray(R)&&R.length===Q.repair.length&&R.every((l,i)=>l===Q.repair[i]),"repair");
  const rows=[],single=[],multi=[],inc=Array.from({length:n+1},()=>[]);let repair=0n;
  B.pay(1+n+H.length);
  function truth(l){ck(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n,"literal");return Boolean(x&bit(Math.abs(l)))===(l>0)}
  for(let l of R){B.pay(n+1);ck(!truth(l),"false repair");repair|=bit(Math.abs(l))}
  for(let j=0;j<H.length;j++){let T=0n,U=0n,t=[],u=[];for(let l of H[j]){B.pay(n+1);let v=Math.abs(l),b=bit(v);if(truth(l)){if(!(T&b))t.push(v);T|=b}else{if(!(U&b))u.push(v);U|=b}}ck(T!==0n,"retained");rows.push({T,U,t,u});if(t.length===1){single.push(j);for(let v of u){B.pay();inc[v].push(j)}}else multi.push(j)}
  const V=1+n+Q.F.reduce((s,c)=>s+1+c.length*(n+1),0);
  function visit(start,depth){
   B.pay(n+1);if(stats.nodes>=maxNodes)return {status:"UNKNOWN"};stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,depth);
   let S=start,queue=[],forced=[],cnt=new Map();
   for(let j of single){let c=0;for(let v of rows[j].u){B.pay(n+1);if(S&bit(v))c++}B.pay(1);cnt.set(j,c);if(!c)queue.push(j)}
   for(let i=0;i<queue.length;i++){let j=queue[i],v=rows[j].t[0],b=bit(v);B.pay(n+1);if(!(S&b))continue;S^=b;forced.push(j);stats.forced++;for(let q of inc[v]){B.pay(2);let c=cnt.get(q)-1;cnt.set(q,c);if(!c)queue.push(q)}}
   if(!(S&repair)){B.pay(1+forced.length);stats.leaves++;nodes.push({start:String(start),forced,kind:"leaf"});return {status:"EMPTY",id:nodes.length-1}}
   let bad=-1;
   for(let j of multi){B.pay(2*(n+1));let {T,U}=rows[j];if((S&T)===T&&!(S&U)&&(bad<0||rows[j].t.length<rows[bad].t.length))bad=j}
   if(bad<0){let y=x^S;B.pay(V);ck(K.valid(Q.F,y),"original endpoint");return {status:"WITNESS",witness:String(y),support:String(S)}}
   stats.branches++;let children=[];
   for(let v of rows[bad].t){B.pay(n+1);let z=visit(S^bit(v),depth+1);if(z.status!=="EMPTY")return z;children.push({v,id:z.id})}
   B.pay(1+forced.length+children.length*(n+1));nodes.push({start:String(start),forced,kind:"branch",clause:bad,children});return {status:"EMPTY",id:nodes.length-1}
  }
  let z=visit(all,0);return {...z,work:cap-B.left,stats,...(z.status==="EMPTY"?{receipt:{nodes,root:z.id}}:{})}
 }catch(e){if(e instanceof K.Refusal||e instanceof RangeError)return {status:"UNKNOWN",work:cap-B.left,stats};throw e}
}

function replay(K,n,Q,x,P,cap){
 const B=new K.Work(cap),bit=v=>1n<<BigInt(v-1),all=(1n<<BigInt(n))-1n,rows=[],H=Q.F.slice(0,-1);let R=0n;
 try{
  if(!P||!Array.isArray(P.nodes)||P.root!==P.nodes.length-1||P.root<0||!Q.defect||x<0n||x>all)return false;
  if(JSON.stringify(Q.F.at(-1))!==JSON.stringify(Q.repair))return false;
  for(let l of Q.repair){B.pay(n+1);if(!Number.isSafeInteger(l)||!l||Math.abs(l)>n||K.valid([[l]],x))return false;R|=bit(Math.abs(l))}
  for(let c of H){let T=0n,U=0n;for(let l of c){B.pay(n+1);if(!Number.isSafeInteger(l)||!l||Math.abs(l)>n)return false;let b=bit(Math.abs(l));if(K.valid([[l]],x))T|=b;else U|=b}if(!T)return false;rows.push({T,U})}
  let starts=[];const mask=s=>typeof s==="string"&&s.length<=n+1&&/^(0|[1-9]\d*)$/.test(s)?BigInt(s):-1n,broken=(s,j)=>Number.isSafeInteger(j)&&j>=0&&j<rows.length&&(s&rows[j].T)===rows[j].T&&!(s&rows[j].U);
  for(let i=0;i<P.nodes.length;i++){let z=P.nodes[i];B.pay(n+1);if(!z||!Array.isArray(z.forced)||z.forced.length>n)return false;let S=mask(z.start);if(S<0n||S>all)return false;starts.push(S);
   for(let j of z.forced){B.pay(2*(n+1));if(!broken(S,j))return false;let t=rows[j].T;if(t&(t-1n))return false;S^=t}
   if(z.kind==="leaf"){if(S&R)return false}
   else if(z.kind==="branch"){if(!broken(S,z.clause)||!Array.isArray(z.children))return false;let T=rows[z.clause].T,seen=0n;if(!(T&(T-1n)))return false;for(let e of z.children){B.pay(2*(n+1));if(!e||!Number.isSafeInteger(e.v)||e.v<1||e.v>n||!Number.isSafeInteger(e.id)||e.id<0||e.id>=i)return false;let b=bit(e.v);if(!(T&b)||(seen&b)||starts[e.id]!== (S^b))return false;seen|=b}if(seen!==T)return false}
   else return false
  }return starts[P.root]===all
 }catch(e){if(e instanceof K.Refusal||e instanceof RangeError)return false;throw e}
}

function campaign(K){
 const ck=(b,m)=>{if(!b)throw Error(m)},bit=v=>1n<<BigInt(v-1);let seed=127369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},cases=0,points=0,positive=0,negative=0,mutated=0,single=0,zeroBranch=0,rows=[];
 for(let n=1;n<=8;n++)for(let j=0;j<100;j++){
  let F=Array.from({length:1+rnd(5*n)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(2**n)),Q=K.productiveSource(n,F,x,new K.Work(10000000));if(!Q.defect)continue;let z=reverse(K,n,Q,x,10000000),exists=false;
  for(let y=0n;y<1n<<BigInt(n);y++){points++;exists||=K.valid(Q.F,y)}
  ck(z.status===(exists?"WITNESS":"EMPTY"),"complete finite relation");if(exists){positive++;ck(K.valid(Q.F,BigInt(z.witness)),"witness")}else{negative++;ck(replay(K,n,Q,x,z.receipt,10000000),"negative replay");let P=JSON.parse(JSON.stringify(z.receipt));P.nodes[P.root].start="0";ck(!replay(K,n,Q,x,P,10000000),"bad start");mutated++}
  let dual=Q.F.slice(0,-1).every(c=>new Set(c.filter(l=>K.valid([[l]],x)).map(Math.abs)).size===1);if(dual){single++;ck(z.stats.branches===0&&z.stats.nodes===1,"single support")}if(!z.stats.branches)zeroBranch++;cases++
 }
 // Planted exact-one triplets coupled by original signed width-three clauses.
 // Only one actual repair root; no redundant copies, no supplied endpoint.
 for(let k of [8,16,32,64,96])for(let t=0;t<4;t++){
  let n=3*k+1,F=[[n]],y=bit(n);
  for(let i=0;i<k;i++){let a=3*i+1,b=a+1,c=a+2;y|=bit(a+rnd(3));F.push([-n,a,b,c],[-a,-b],[-a,-c],[-b,-c])}
  for(let j=0;j<4*k;j++){let c=[];while(c.length<3){let v=1+rnd(n-1);if(!c.some(l=>Math.abs(l)===v))c.push(rnd(2)?v:-v)}if(c.some(l=>l<0)&&K.valid([c],y))F.push(c)}
  let x=0n,Q=K.productiveSource(n,F,x,new K.Work(10000000));ck(Q.defect===1&&K.valid(F,y),"planted");let cap=1000000,z=reverse(K,n,Q,x,cap),arms={};if(z.status==="WITNESS")ck(K.valid(F,BigInt(z.witness)),"original");
  for(let mode of ["signed-original","implication-factor","cube-support-adaptive-projections","watched"]){let r=K.unitGeometrySolve(n,Q.F,cap,mode);if(r.status==="WITNESS")ck(K.valid(F,BigInt(r.witness)),"arm witness");arms[mode]={status:r.status,work:r.work}}
  rows.push({k,t,n,clauses:F.length,reverse:{status:z.status,work:z.work,stats:z.stats},arms})
 }
 return {cases,points,positive,negative,mutated,single,zeroBranch,rows}
}
module.exports={reverse,replay,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
