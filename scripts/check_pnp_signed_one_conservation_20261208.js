'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Signed extension of original exact_rows and modular incidence; bounded logical work only.
function signedOneAcquire(n,F,caps={}){
 const cap=caps.work??1000000,stop={},primes=caps.primes??[3,5,7];let work=0,rows=[],attempts=[];
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>cap-work)throw stop;work+=k};
 const done=(status,more={})=>({status,work,rows:rows.length,attempts,...more});
 const norm=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>norm(c).join(",");
 try{
  if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(cap)||cap<0||!primes.every(p=>[2,3,5,7].includes(p)))throw Error("input");
  pay(n+1);const D=new Map();for(let i=0;i<F.length;i++){let c=F[i];pay(1+c.length*c.length);if(!c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n))throw Error("literal");let k=key(c);if(!D.has(k))D.set(k,i)}
  for(const [k,id] of D){let c=norm(F[id]);pay(1+c.length*c.length);if(!c.length)return done("EMPTY",{receipt:{kind:"empty-clause",id}});if(new Set(c.map(Math.abs)).size!==c.length)continue;let pairs=[],ok=true;
   for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){let u=D.get(key([-c[i],-c[j]]));if(u===undefined)ok=false;else pairs.push(u)}
   if(ok)rows.push({id,pairs,terms:c.map(l=>[Math.abs(l)-1,Math.sign(l)]),rhs:1-c.filter(l=>l<0).length})
  }
  for(let p of primes){
   let mod=x=>(x%p+p)%p,inv=x=>{for(let i=1;i<p;i++)if(mod(x*i)===1)return i;throw Error("inverse")},E=new Map(),st={p,rank:0};attempts.push(st);
   function put(M,k,b){pay(1);let a=mod((M.get(k)??0)+b);if(a)M.set(k,a);else M.delete(k)}
   for(let i=0;i<rows.length;i++){let r=rows[i],A=new Map(r.terms.map(([j,b])=>[j,mod(b)])),C=new Map([[i,1]]),b=mod(r.rhs);pay(1+A.size);
    while(A.size){let j=Infinity;for(let k of A.keys()){pay(1);j=Math.min(j,k)}let a=A.get(j),e=E.get(j);if(e){for(let [k,v] of e.A)put(A,k,-a*v);for(let [k,v] of e.C)put(C,k,-a*v);b=mod(b-a*e.b)}else{let s=inv(a);pay(1+A.size+C.size);for(let [k,v] of A)A.set(k,mod(v*s));for(let [k,v] of C)C.set(k,mod(v*s));E.set(j,{A,C,b:mod(b*s)});st.rank++;break}}
    if(!A.size&&b)return done("EMPTY",{receipt:{kind:"modular",p,rows,terms:[...C],rhs:b}})
   }
   let order=[...E.keys()].sort((a,b)=>{pay(1);return b-a}),x=Array(n).fill(0);pay(n);
   for(let j of order){let e=E.get(j);for(let k of [...e.A.keys()]){pay(1);if(k===j||!E.has(k))continue;let a=e.A.get(k)??0;if(!a)continue;let f=E.get(k);for(let [v,b] of f.A)put(e.A,v,-a*b);for(let [v,b] of f.C)put(e.C,v,-a*b);e.b=mod(e.b-a*f.b)}
    if(e.A.size===1&&e.b>1)return done("EMPTY",{receipt:{kind:"nonboolean",p,rows,terms:[...e.C],coord:j,rhs:e.b}});
    x[j]=e.b
   }
   pay(1+n+F.reduce((a,c)=>a+1+c.length,0));if(x.every(b=>b===0||b===1)&&F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0))))return done("WITNESS",{model:x});
  }return done("UNKNOWN")
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}

function verifySignedOne(n,F,receipt,cap=1000000){
 let work=0;const stop={},bad={},pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>cap-work)throw stop;work+=k},ck=b=>{if(!b)throw bad},norm=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>norm(c).join(",");
 const done=status=>({status,work});
 try{
  ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(F)&&receipt);pay(1+n);
  for(let c of F){pay(1+c.length);ck(c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n))}
  const clause=i=>{ck(Number.isInteger(i)&&i>=0&&i<F.length);return F[i]};
  if(receipt.kind==="empty-clause"){ck(clause(receipt.id).length===0);return done("VERIFIED_EMPTY")}
  let {p,rows,terms,rhs,coord,kind}=receipt;ck([2,3,5,7].includes(p)&&Array.isArray(rows)&&Array.isArray(terms)&&Number.isInteger(rhs)&&rhs>0&&rhs<p);const mod=x=>(x%p+p)%p,A=Array(n).fill(0);let b=0,seen=new Set();
  for(let [i,w] of terms){pay(1);ck(Number.isInteger(i)&&i>=0&&i<rows.length&&!seen.has(i)&&Number.isInteger(w)&&w>0&&w<p);seen.add(i);let r=rows[i],c=norm(clause(r.id));pay(1+c.length*c.length);ck(c.length>0&&new Set(c.map(Math.abs)).size===c.length&&Array.isArray(r.pairs)&&r.pairs.length===c.length*(c.length-1)/2);let k=0;for(let u=0;u<c.length;u++)for(let v=u+1;v<c.length;v++){let d=clause(r.pairs[k++]);pay(1+d.length*d.length);ck(key(d)===key([-c[u],-c[v]]))}
   for(let l of c)A[Math.abs(l)-1]=mod(A[Math.abs(l)-1]+w*Math.sign(l));b=mod(b+w*(1-c.filter(l=>l<0).length));
  }pay(n);ck(b===rhs);
  if(kind==="modular")ck(A.every(v=>v===0));else{ck(kind==="nonboolean"&&rhs>1&&Number.isInteger(coord)&&coord>=0&&coord<n&&A.every((v,i)=>v===Number(i===coord)))}
  return done("VERIFIED_EMPTY")
 }catch(e){if(e===stop)return done("UNKNOWN");if(e===bad||e instanceof TypeError)return done("REJECTED");throw e}
}

function campaign(K,M,G,P,Q,R,D){
 const cap=1000000,caps={work:cap,cells:500000,width:8,coarse:4,gaussEquations:3},stats={cases:0,allRefuse:0,improved:0,negative:0,positive:0,unknown:0,by:{},controls:0},cases=[];
 let seed=369119,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 function make(n,extra){let bits=Array.from({length:n},()=>rnd(2)),F=[];for(let j=0;j<extra;j++){let v=[];while(v.length<3){let i=1+rnd(n);if(!v.includes(i))v.push(i)}let trueAt=rnd(3),c=v.map((i,k)=>bits[i-1]===Number(k===trueAt)?i:-i);F.push(c,[-c[0],-c[1]],[-c[0],-c[2]],[-c[1],-c[2]])}return {n,F,bits}}
 function check(n,F,expected,label){
  const S=K.compile(n,F,cap),query=[...F.map(c=>[-n-1,...c]),[n+1]],a=signedOneAcquire(n,F,caps);
  if(a.status==="WITNESS"&&!K.originalWitness(S,a.model))throw Error("original");
  if(a.status==="EMPTY"&&verifySignedOne(n,F,a.receipt,cap).status!=="VERIFIED_EMPTY")throw Error("negative replay");
  if(expected&&a.status!=="UNKNOWN"&&a.status!==expected)throw Error("truth");
  const signed=K.hyperfabricSource(S,{...caps,work:cap-S.work,goal:"witness"});
  const sparse=G.portfolio(n,F,K,P,Q,R,caps),affine=M.affineFlatSolve(n,F,cap);
  const C=K.codeRows(S,caps.cells),proj=C?P.projectiveAcquire(C.m,C.H.map(r=>r.flatMap((b,i)=>b?[[i,b]]:[])),caps,K.hyperfabricAcquire):{status:"UNKNOWN"};
  const dual=K.codeAcquire(S,D,{cells:caps.cells,algebra:cap,dual:cap});
  const rowSpan=C?R.rowSpanAcquire(C.m,[...C.H.map(r=>({c:0,l:r.flatMap((b,i)=>b?[[i,b]]:[]),q:[]})),...Array.from({length:C.m},(_,i)=>({c:-1,l:[],q:[[i,i,1]]}))],caps,P,K,Q):{status:"UNKNOWN"};
  const routes={signed:signed.status,sparse:sparse.status,affine:affine.status,projective:proj.status,fourier:dual.status,quadratic:rowSpan.status};
  for(let [k,v] of Object.entries(routes)){stats.by[k]??={};stats.by[k][v]=(stats.by[k][v]??0)+1;if(expected&&v!=="UNKNOWN"&&v!==expected)throw Error("baseline "+k)}
  let all=Object.values(routes).every(v=>v==="UNKNOWN");stats.allRefuse+=+all;stats.improved+=+(all&&a.status!=="UNKNOWN");stats.cases++;stats[a.status==="WITNESS"?"positive":a.status==="EMPTY"?"negative":"unknown"]++;
  const seedBits=Array(n).fill(0);if(query.filter(c=>!c.some(l=>[...seedBits,0][Math.abs(l)-1]===Number(l>0))).length!==1)throw Error("debt seed");
  if(a.model&&!query.every(c=>c.some(l=>[...a.model,1][Math.abs(l)-1]===Number(l>0))))throw Error("query pull");
  cases.push({label,n,F,query,expected,all,route:a.status,work:a.work,rank:a.attempts,routes,baselineWork:{signed:signed.work,sparse:sparse.work,affine:affine.work,projective:proj.work,dual:dual.dual,quadratic:rowSpan.work},receipt:a.receipt,model:a.model})
 }
 for(let n of [16,24,32])for(let k=0;k<2;k++){let e=make(n,2*n);check(n,e.F,"WITNESS","planted-signed-one");}
 // Exact negative from duplicate signed-one scopes with incompatible target:
 // x+y+z=1 and (1-x)+(1-y)+(1-z)=1, impossible over integers.
 for(let n of [16,24]){let e=make(n,2*n),c=[1,2,3];check(n,[...e.F,c,[-1,-2],[-1,-3],[-2,-3],c.map(x=>-x),[1,2],[1,3],[2,3]],"EMPTY","opposed-signed-one");}
 return {stats,cases}
}
function scaleCampaign(K,M,G,P,Q,R,D){
 const cap=1000000,caps={work:cap,cells:500000,width:8,coarse:4,gaussEquations:3},stats={cases:0,allRefuse:0,improved:0,negative:0,positive:0,unknown:0,by:{},controls:0},cases=[];
 let seed=369119,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 function make(n,extra){let bits=Array.from({length:n},()=>rnd(2)),F=[];for(let j=0;j<extra;j++){let v=[];while(v.length<3){let i=1+rnd(n);if(!v.includes(i))v.push(i)}let trueAt=rnd(3),c=v.map((i,k)=>bits[i-1]===Number(k===trueAt)?i:-i);F.push(c,[-c[0],-c[1]],[-c[0],-c[2]],[-c[1],-c[2]])}return {n,F,bits}}
 function check(n,F,expected,label){
  const S=K.compile(n,F,cap),query=[...F.map(c=>[-n-1,...c]),[n+1]],a=signedOneAcquire(n,F,caps);
  if(a.status==="WITNESS"&&!K.originalWitness(S,a.model))throw Error("original");
  if(a.status==="EMPTY"&&verifySignedOne(n,F,a.receipt,cap).status!=="VERIFIED_EMPTY")throw Error("negative replay");
  if(expected&&a.status!=="UNKNOWN"&&a.status!==expected)throw Error("truth");
  const signed=K.hyperfabricSource(S,{...caps,work:cap-S.work,goal:"witness"});
  const sparse=G.portfolio(n,F,K,P,Q,R,caps),affine=M.affineFlatSolve(n,F,cap);
  const C=K.codeRows(S,caps.cells),proj=C?P.projectiveAcquire(C.m,C.H.map(r=>r.flatMap((b,i)=>b?[[i,b]]:[])),caps,K.hyperfabricAcquire):{status:"UNKNOWN"};
  const dual=K.codeAcquire(S,D,{cells:caps.cells,algebra:cap,dual:cap});
  const rowSpan=C?R.rowSpanAcquire(C.m,[...C.H.map(r=>({c:0,l:r.flatMap((b,i)=>b?[[i,b]]:[]),q:[]})),...Array.from({length:C.m},(_,i)=>({c:-1,l:[],q:[[i,i,1]]}))],caps,P,K,Q):{status:"UNKNOWN"};
  const routes={signed:signed.status,sparse:sparse.status,affine:affine.status,projective:proj.status,fourier:dual.status,quadratic:rowSpan.status};
  for(let [k,v] of Object.entries(routes)){stats.by[k]??={};stats.by[k][v]=(stats.by[k][v]??0)+1;if(expected&&v!=="UNKNOWN"&&v!==expected)throw Error("baseline "+k)}
  let all=Object.values(routes).every(v=>v==="UNKNOWN");stats.allRefuse+=+all;stats.improved+=+(all&&a.status!=="UNKNOWN");stats.cases++;stats[a.status==="WITNESS"?"positive":a.status==="EMPTY"?"negative":"unknown"]++;
  const seedBits=Array(n).fill(0);if(query.filter(c=>!c.some(l=>[...seedBits,0][Math.abs(l)-1]===Number(l>0))).length!==1)throw Error("debt seed");
  if(a.model&&!query.every(c=>c.some(l=>[...a.model,1][Math.abs(l)-1]===Number(l>0))))throw Error("query pull");
  cases.push({label,n,F,query,expected,all,route:a.status,work:a.work,rank:a.attempts,routes,baselineWork:{signed:signed.work,sparse:sparse.work,affine:affine.work,projective:proj.work,dual:dual.dual,quadratic:rowSpan.work},receipt:a.receipt,model:a.model})
 }
 for(let n of [64,96,128,160])for(let k=0;k<1;k++){let e=make(n,2*n);check(n,e.F,"WITNESS","planted-signed-one");}
 // Exact negative from duplicate signed-one scopes with incompatible target:
 // x+y+z=1 and (1-x)+(1-y)+(1-z)=1, impossible over integers.
 for(let n of []){let e=make(n,2*n),c=[1,2,3];check(n,[...e.F,c,[-1,-2],[-1,-3],[-2,-3],c.map(x=>-x),[1,2],[1,3],[2,3]],"EMPTY","opposed-signed-one");}
 for(let n of [24,32]){let bits=Array.from({length:n},()=>rnd(2)),F=[];for(let j=0;j<4*n;j++){let v=[];while(v.length<3){let i=1+rnd(n);if(!v.includes(i))v.push(i)}let c=v.map(i=>rnd(2)?i:-i);if(!c.some(l=>bits[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];F.push(c)}check(n,F,'WITNESS','planted-general-3CNF')};return {stats,cases}
}

function productiveSignedOneAcquire(n,Q,caps={}){
 const cap=caps.work??1000000;let work=0;
 if(!Number.isSafeInteger(n)||n<1||!Number.isSafeInteger(cap)||cap<0||!Array.isArray(Q))throw Error("source");
 const pay=k=>{if(k>cap-work)return false;work+=k;return true};
 if(!pay(n+1))return {status:"UNKNOWN",work};let F=[],units=0;
 for(let c of Q){if(!Array.isArray(c)||!c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n))throw Error("source");
  if(!pay(1+c.length))return {status:"UNKNOWN",work};
  if(c.length===1&&c[0]===n){units++;continue}
  if(c[0]!==-n||c.slice(1).some(l=>Math.abs(l)===n))return {status:"UNKNOWN",work,reason:"not admitted one-defect shape"};
  F.push(c.slice(1))
 }
 if(units!==1)return {status:"UNKNOWN",work,reason:"unit switch"};
 let a=signedOneAcquire(n-1,F,{...caps,work:cap-work});work+=a.work;
 if(a.status==="EMPTY"){let v=verifySignedOne(n-1,F,a.receipt,cap-work);work+=v.work;if(v.status!=="VERIFIED_EMPTY")return {status:"UNKNOWN",work,reason:"receipt"};return {...a,work,verification:v.status}}
 if(a.status==="WITNESS"){let model=[...a.model,1];if(!pay(n+Q.reduce((s,c)=>s+1+c.length,0)))return {status:"UNKNOWN",work,reason:"replay"};if(!Q.every(c=>c.some(l=>model[Math.abs(l)-1]===Number(l>0))))throw Error("query replay");return {...a,model,work}}
 return {...a,work}
}
module.exports={signedOneAcquire,verifySignedOne,campaign,scaleCampaign,productiveSignedOneAcquire};
if(require.main===module){const names=["check_pnp_f3_functional_motif_20261208.js","check_pnp_mixed_source_certificate_20261129.js","check_pnp_sparse_moment_portfolio_20261208.js","check_pnp_projective_column_witness_20261208.js","check_pnp_simultaneous_quadratic_fibre_20261208.js","check_pnp_quadratic_row_span_20261208.js","check_pnp_colour_tension_20261208.js"];console.log(JSON.stringify(campaign(...names.map(n=>require('./'+n))),null,2));}
