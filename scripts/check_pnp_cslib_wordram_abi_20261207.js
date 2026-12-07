// Johl Brown / DASHI source ABI adapter; encoding and cost contract from Matthew Doty and Samuel Schlesinger, CSLib Frontier eb60e0d5 (Apache-2.0). Not a donor solver or tape simulation.
function adapter(){
 const natural=x=>Number.isSafeInteger(x)&&x>=0;
 const check=(b,m)=>{if(!b)throw Error(m)};
 const enc=(n,F)=>{check(natural(n)&&Array.isArray(F),"source inventory");let W=[n];for(const c of F){check(Array.isArray(c),"clause");W.push(c.length);for(const l of c){check(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n&&Math.abs(l)<=Math.floor(Number.MAX_SAFE_INTEGER/2),"literal");W.push(2*(Math.abs(l)-1)+Number(l>0));}}return W};
 const dec=W=>{if(!Array.isArray(W)||!W.length||!W.every(natural))return null;let n=W[0],F=[],i=1;while(i<W.length){let k=W[i++];if(k>W.length-i)return null;let c=[];for(let j=0;j<k;j++){let w=W[i++],v=Math.floor(w/2)+1;if(v>n)return null;c.push(w%2?v:-v);}F.push(c);}return {n,F};};
 const unary=(n,F)=>{enc(n,F);let B=[];for(let c of F){for(let l of c){B.push(1,Number(l>0));for(let j=0;j<Math.abs(l);j++)B.push(1);B.push(0);}B.push(0);}B.push(0);return B;};
 const fromUnary=(n,B)=>{if(!natural(n)||!Array.isArray(B)||!B.length||!B.every(v=>v===0||v===1))return null;let i=0,F=[],c=[];while(i<B.length){if(i===B.length-1)return B[i]===0&&c.length===0?enc(n,F):null;if(B[i++]===0){F.push(c);c=[];continue;}let sign=B[i++],v=0;while(i<B.length&&B[i]===1){v++;i++;}if(v===0||v>n||B[i++]!==0)return null;c.push(sign?v:-v);}return null;};
 const evaluate=(F,x)=>F.every(c=>c.some(l=>Boolean(x[Math.abs(l)-1])===(l>0)));
 // Raw zero output is not a checked negative certificate. Never publish it as EMPTY.
 const receive=(W,A)=>{const d=dec(W);if(!d||!Array.isArray(A))return {status:"REJECTED"};if(A.length===1&&A[0]===0)return {status:"UNKNOWN",reason:"negative-certificate-required"};if(A.length!==d.n+1||A[0]!==1||!A.slice(1).every(v=>v===0||v===1)||!evaluate(d.F,A.slice(1)))return {status:"REJECTED"};return {status:"WITNESS",bits:A.slice(1)};};
 const bound=W=>{let d=dec(W);check(d!==null,"invalid words");let E=BigInt(W.length),N=BigInt(d.n),D=BigInt(new Set(d.F.flat().map(Math.abs)).size);return (1n<<(D+1n))*(37n*E+62n)+10n*N+14n;};

 // CSLib Refutation.lean: address 2 starts original clauses; T=W.length+1.
 // Strict untrusted receiver: unlike the donor's internal total clauseAt,
 // reject non-addresses, never interpret a missing clause as empty.
 const receiveLog=(W,A,cap)=>{
  if(!natural(cap)||!Array.isArray(W)||!Array.isArray(A))return {status:"REJECTED"};
  let work=0;const exhausted=()=>({status:"UNKNOWN",reason:"cap",work});
  const reject=()=>({status:"REJECTED",work});
  const pay=n=>{if(n>cap-work)return false;work+=n;return true};
  if(!pay(W.length+A.length))return exhausted();
  const d=dec(W);if(!d||!A.every(natural)||!A.length)return reject();
  if(A[0]===1){if(!pay(W.length+d.n))return exhausted();return {...receive(W,A),work};}
  if(A[0]!==0)return reject();
  if(A.length===1)return {status:"UNKNOWN",reason:"negative-certificate-required",work};
  const T=W.length+1,db=new Map();let addr=2;
  for(let c of d.F){db.set(addr,c);addr+=1+c.length;}
  const assigned=new Map(),stack=[{tag:0}];let i=1;
  while(stack.length){
   if(!pay(1))return exhausted();
   let e=stack.pop();
   if(e.tag===1){assigned.set(e.v,e.b);continue;}
   if(e.tag===2){assigned.delete(e.v);continue;}
   if(i===A.length)return reject();
   let a=A[i++];
   if(a<T){
    let c=db.get(a);if(c===undefined)return reject();
    for(let l of c){if(!pay(1))return exhausted();let v=Math.abs(l);if(!assigned.has(v)||assigned.get(v)===(l>0))return reject();}
   }else{
    let u=a-T,v=Math.floor(u/2)+1,b=Boolean(u%2);
    if(v>d.n||assigned.has(v))return reject();
    assigned.set(v,b);
    stack.push({tag:2,v},{tag:0},{tag:1,v,b:!b},{tag:0});
   }
  }
  return i===A.length?{status:"EMPTY",work}:reject();
 };
 return {enc,dec,unary,fromUnary,evaluate,receive,receiveLog,bound};
}
function campaign(A,K){
 let seed=952369,rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n,forms=0,points=0,positive=0,negative=0,malformed=0;
 const ck=(p,m)=>{if(!p)throw Error(m)};
 for(let n=0;n<=7;n++)for(let t=0;t<80;t++){
  let F=Array.from({length:rnd(10)},()=>Array.from({length:n?rnd(6):0},()=> (rnd(2)?1:-1)*(rnd(n)+1)));
  let W=A.enc(n,F),B=A.unary(n,F);ck(JSON.stringify(A.dec(W))===JSON.stringify({n,F}),"word round trip");ck(JSON.stringify(A.fromUnary(n,B))===JSON.stringify(W),"original stream round trip");
  ck(W.length===1+F.reduce((s,c)=>s+1+c.length,0),"exact words");
  for(let x=0;x<2**n;x++){let bits=Array.from({length:n},(_,j)=>x>>j&1),ok=K.valid(F,BigInt(x));ck((A.receive(W,[1,...bits]).status==="WITNESS")===ok,"original literal verifier");points++;if(ok)positive++;else negative++;}
  ck(A.receive(W,[0]).status==="UNKNOWN","negative never trusted");ck(A.bound(W)>0n,"cost");
  for(let bad of [[],[n,1],[n,1,2*n],[n,-1],[n,1,0.5]]){ck(A.dec(bad)===null,"bad word reject");malformed++;}
  for(let bad of [[],[1],[1,0,0,0,0],[1,1],[0,1]]){ck(A.fromUnary(n,bad)===null,"bad unary reject");malformed++;}
  forms++;
 }
 return {forms,points,positive,negative,malformed,status:"PASS"};
}

function treeCampaign(A,K){
 let cases=0,trees=0,positive=0,negative=0,malformed=0,refused=0,nodes=0;
 const ck=(p,m)=>{if(!p)throw Error(m)};
 function test(n,F){
  let W=A.enc(n,F),T=W.length+1,db=[],addr=2;
  for(let c of F){db.push([addr,c]);addr+=1+c.length;}
  const assignment=new Map();
  // Independent exhaustive tree producer; it is not CSLib execution.
  function build(v){
   let dead=db.find(([_,c])=>c.every(l=>assignment.has(Math.abs(l))&&assignment.get(Math.abs(l))!==(l>0)));
   if(dead)return [dead[0]];
   if(v>n)return null;
   assignment.set(v,false);let a=build(v+1);
   assignment.set(v,true);let b=build(v+1);
   assignment.delete(v);
   return a&&b?[T+2*(v-1),...a,...b]:null;
  }
  let yes=false;for(let x=0;x<2**n;x++)yes||=K.valid(F,BigInt(x));
  let log=build(1);ck(Boolean(log)===!yes,"exhaustive tree parity");
  if(log){
   let A0=[0,...log];ck(A.receiveLog(W,A0,1000000).status==="EMPTY","verified donor-format tree");
   ck(A.receiveLog(W,[...A0,2],1000000).status==="REJECTED","trailing word");
   ck(A.receiveLog(W,A0.slice(0,-1),1000000).status!=="EMPTY","truncated tree");
   ck(A.receiveLog(W,A0,0).status==="UNKNOWN","cap refusal");
   trees++;nodes+=log.length;malformed+=2;refused++;negative++;
  }else positive++;
  cases++;
 }
 let clauses=Array.from({length:8},(_,k)=>[1,2,3].map((v,j)=>k>>j&1?-v:v));
 for(let k=0;k<256;k++)test(3,clauses.filter((_,i)=>k>>i&1));
 let seed=952369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
 for(let n=0;n<=5;n++)for(let i=0;i<60;i++)test(n,Array.from({length:rnd(10)},()=>Array.from({length:n?rnd(5):0},()=> (rnd(2)?1:-1)*(rnd(n)+1))));
 let W=A.enc(1,[[1],[-1]]),T=W.length+1;
 ck(A.receiveLog(W,[0,T+1,4,2],100).status==="EMPTY","donor true-first branch order");
 for(let bad of [[0,0],[0,3],[0,2],[0,T+2,4,2],[0,T,T,4,2,4],[0,T+1,2,4]]){ck(A.receiveLog(W,bad,100).status==="REJECTED","strict malformed tree");malformed++;}
 ck(A.receiveLog(A.enc(0,[[]]),[0,2],100).status==="EMPTY","actual empty clause");
 ck(A.receiveLog(A.enc(0,[]),[0,2],100).status==="REJECTED","absent clause not empty");
 malformed++;
 return {cases,trees,positive,negative,nodes,malformed,refused,status:"PASS"};
}
if(typeof module!=="undefined"){module.exports=adapter();if(require.main===module)console.log(JSON.stringify({abi:campaign(module.exports,require('./check_pnp_mixed_source_certificate_20261129.js')),tree:treeCampaign(module.exports,require('./check_pnp_mixed_source_certificate_20261129.js'))},null,2));}
