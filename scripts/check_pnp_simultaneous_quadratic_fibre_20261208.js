'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Balanced F3 simultaneous quadratic fibres.
function quadraticAcquire(n,input,caps={}){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)},limit=caps.work??5e7,mem=caps.cells??5e6,cap=caps.coarse??6;
 ck([n,limit,mem,cap].every(Number.isSafeInteger)&&n>=0&&Number.isSafeInteger(n*n)&&limit>=0&&mem>=0&&cap>=0&&cap<=12,"limits");
 let work=0,cells=0,radical=0,fibre=0,coarse=0,trials=0;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k};
 const reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,radical,fibre,coarse,trials,...extra});
 const vec=()=>{reserve(n);return Array(n).fill(0)};
 const axis=i=>{const v=vec();v[i]=1;return v};
 const dot=(x,y)=>{pay(1+x.size);let a=0;for(const [i,b] of x)a=mod(a+b*y[i]);return a};
 try{
  // Upper-triangular monomial inventory. Multiple occurrences add modulo 3.
  pay(1+n+input.length);const F=input.map(f=>{
   ck(Number.isSafeInteger(f.c)&&Array.isArray(f.l)&&Array.isArray(f.q),"polynomial");
   const Q=new Map(),L=new Map();reserve(1);
   for(const [i,a] of f.l){pay(1);ck(Number.isInteger(i)&&i>=0&&i<n&&Number.isSafeInteger(a),"linear term");if(!L.has(i))reserve(1);L.set(i,mod((L.get(i)??0)+mod(a)))}
   for(const [i,j,a] of f.q){pay(1);ck(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&i<=j&&j<n&&Number.isSafeInteger(a),"quadratic term");const k=i*n+j;if(!Q.has(k))reserve(1);Q.set(k,mod((Q.get(k)??0)+mod(a)))}
   const l=[...L].filter(([,a])=>a),q=[...Q].filter(([,a])=>a).map(([k,a])=>[Math.floor(k/n),k%n,a]);reserve(l.length*2+q.length*3);return {c:mod(f.c),l,q}
  });
  function ev(f,x,hom=false){pay(1+f.q.length+(hom?0:f.l.length));let a=hom?0:f.c;if(!hom)for(const [i,b] of f.l)a=mod(a+b*x[i]);for(const [i,j,b] of f.q)a=mod(a+b*x[i]*x[j]);return a}
  function polar(f,v){const z=new Map();pay(1+f.q.length);function add(i,a){const b=mod((z.get(i)??0)+a);if(b){if(!z.has(i))reserve(1);z.set(i,b)}else z.delete(i)}for(const [i,j,a] of f.q){add(i,a*v[j]);add(j,a*v[i])}return z}
  // Deterministic online echelon. Each inserted row is reduced against earlier pivots.
  function echelon(d){const P=Array(d).fill(null);reserve(d);
   function insert(v,b=0){pay(1+d);reserve(d+1);let a=v.slice(),t=b;
    for(let i=0;i<d;i++){pay(1);if(!a[i])continue;let c=a[i];if(P[i]){pay(d-i+1);for(let j=i;j<d;j++)a[j]=mod(a[j]-c*P[i].a[j]);t=mod(t-c*P[i].b)}
     else{pay(d-i+1);for(let j=i;j<d;j++)a[j]=mod(c*a[j]);P[i]={a,b:mod(c*t)};return 1}}
    return t? -1:0
   }
   function section(free=null){reserve(d);let x=free?free.slice():Array(d).fill(0);for(let i=d-1;i>=0;i--){pay(1);if(P[i]){let t=P[i].b;pay(d-i);for(let j=i+1;j<d;j++)t=mod(t-P[i].a[j]*x[j]);x[i]=t}}return x}
   return {P,insert,section}
  }
  // Stack the actual polar rows. Their common nullspace is coordinate invariant.
  const R=echelon(n),degree=Array(n).fill(0);reserve(n);
  for(const f of F){const rows=new Map();for(const [i,j,a] of f.q){pay(1);if(!rows.has(i))rows.set(i,vec());if(!rows.has(j))rows.set(j,vec());let x=rows.get(i),y=rows.get(j);x[j]=mod(x[j]+a);y[i]=mod(y[i]+a);degree[i]++;degree[j]++}
   for(const v of rows.values())R.insert(v)}
  const K=[],P=echelon(n);
  for(let i=0;i<n;i++)if(!R.P[i]){const v=R.section(axis(i));ck(P.insert(v)===1,"radical basis");K.push(v)}
  radical=K.length;
  // Greedily extend a verified common isotropic subspace, not merely
  // individually isotropic vectors. Try low-incidence coordinate directions.
  const indices=Array.from({length:n},(_,i)=>i).sort((a,b)=>{pay(1);return degree[a]-degree[b]||a-b});
  const supplied=caps.directions??[];ck(Array.isArray(supplied),"directions");
  for(const v of supplied)ck(v.length===n&&v.every(a=>Number.isInteger(a)&&a>=-1&&a<=2),"direction");
  for(const v0 of [...supplied,...indices]){
   const v=typeof v0==="number"?axis(v0):v0.map(mod);let ok=true;
   for(const f of F){if(ev(f,v,true)!==0){ok=false;break}const b=polar(f,v);if(b.size)for(const k of K){if(dot(b,k)!==0){ok=false;break}}if(!ok)break}
   if(ok&&P.insert(v)===1)K.push(v);
  }
  fibre=K.length;
  // Complete to a basis, then certify every common fibre pair explicitly.
  const C=[];for(let i=0;i<n;i++){const v=axis(i);if(P.insert(v)===1)C.push(v)}
  coarse=C.length;ck(coarse+fibre===n,"basis");
  for(const f of F)for(let i=0;i<K.length;i++){ck(ev(f,K[i],true)===0,"isotropy");const b=polar(f,K[i]);if(b.size)for(let j=0;j<i;j++)ck(dot(b,K[j])===0,"common polar");}
  if(coarse>cap)return done("UNKNOWN",{reason:"coarse dimension"});
  // Precompute the affine coefficient on each fibre axis and its coarse
  // dependence. No evaluation oracle or guessed cancellation is used.
  const prepared=F.map(f=>K.map(v=>{let b=polar(f,v),a=0;pay(1+f.l.length);for(const [i,c] of f.l)a=mod(a+c*v[i]);reserve(C.length+1);return [a,...C.map(u=>dot(b,u))]}));
  for(let trial=0;trial<3**coarse;trial++){trials++;pay(1+coarse);const t=[];let z=trial;for(let i=0;i<coarse;i++){t.push(z%3);z=Math.floor(z/3)}
   const x=vec();for(let j=0;j<coarse;j++){pay(n);for(let i=0;i<n;i++)x[i]=mod(x[i]+t[j]*C[j][i])}
   const E=echelon(fibre);let ok=true;
   for(let j=0;j<F.length;j++){reserve(fibre);const a=prepared[j].map(([b,...v])=>{pay(1+coarse);return mod(v.reduce((s,c,i)=>s+c*t[i],b))});
    if(E.insert(a,mod(-ev(F[j],x)))<0){ok=false;break}}
   if(!ok)continue;
   const y=E.section();for(let j=0;j<fibre;j++){pay(n);for(let i=0;i<n;i++)x[i]=mod(x[i]+y[j]*K[j][i])}
   ck(F.every(f=>ev(f,x)===0),"original polynomial replay");
   return done("WITNESS",{word:x.map(a=>a===2?-1:a)});
  }
  return done("EMPTY")
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function campaign(){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:2e8,cells:2e7,coarse:6};
 const evalF=(f,x)=>mod(f.c+f.l.reduce((s,[i,a])=>s+a*x[i],0)+f.q.reduce((s,[i,j,a])=>s+a*x[i]*x[j],0));
 let seed=369113,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,yes=0,no=0;
 for(let n=0;n<=6;n++)for(let k=0;k<48;k++){let F=Array.from({length:rnd(6)},()=>{let l=[],q=[];for(let i=0;i<n;i++){if(rnd(2))l.push([i,rnd(3)-1]);for(let j=i;j<n;j++)if(rnd(3)===0)q.push([i,j,rnd(3)-1])}return {c:rnd(3)-1,l,q}});
  let want=false;for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);points++;if(F.every(f=>evalF(f,x)===0))want=true}
  let q=quadraticAcquire(n,F,caps);ck(q.status===(want?"WITNESS":"EMPTY"),"random oracle "+JSON.stringify(q));if(want){ck(F.every(f=>evalF(f,q.word)===0),"balanced original");yes++}else no++;cases++
 }
 const family=[];
 // All quadratic polar rows together have zero radical, but the n-1
 // axes excluding x0 are a common isotropic subspace.
 for(let n of [8,16,32,64]){const F=Array.from({length:n-1},(_,i)=>({c:-1,l:[],q:[[0,i+1,1]]}));
  let p=quadraticAcquire(n,F,{...caps,coarse:1}),bad=quadraticAcquire(n,[...F,{c:0,l:[],q:[[0,1,1]]}],{...caps,coarse:1});
  ck(p.status==="WITNESS"&&bad.status==="EMPTY"&&p.radical===0&&p.fibre===n-1&&bad.trials===3,"bilinear family");family.push({n,positive:p.work,negative:bad.work,fibre:p.fibre,trials:p.trials,negativeTrials:bad.trials})
 }
 // Dense rank-one polar form with a non-coordinate common radical.
 const dense=[];
 for(let n of [8,16,32,64]){let q=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++)q.push([i,j,i===j?1:-1]);const F=[{c:-1,l:[],q},{c:0,l:[[0,1],[1,-1]],q:[]}];
  let p=quadraticAcquire(n,F,{...caps,coarse:1});ck(p.status==="WITNESS"&&p.radical===n-1&&p.coarse===1,"dense radical");dense.push({n,radical:p.radical,coarse:p.coarse,work:p.work,trials:p.trials})
 }
 // A common isotropic subspace need not exist despite each individual
 // equation having a huge radical. These n rank-one squares jointly force K=0.
 const F=Array.from({length:8},(_,i)=>({c:-1,l:[],q:[[i,i,1]]}));
 let p=quadraticAcquire(8,F,{...caps,coarse:1});ck(p.status==="UNKNOWN"&&p.radical===0&&p.fibre===0,"common obstruction");
 for(const key of ["work","cells"])ck(quadraticAcquire(1,[],{...caps,[key]:0}).status==="UNKNOWN","budget");
 return {cases,points,yes,no,family,dense,obstruction:{status:p.status,fibre:p.fibre,coarse:p.coarse}}
}
function rankOneAcquire(n,input,caps,P,K){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)},limit=caps.work??5e7,mem=caps.cells??5e6;
 ck([n,limit,mem].every(Number.isSafeInteger)&&n>=0&&Number.isSafeInteger(n*n)&&limit>=0&&mem>=0,"limits");
 let work=0,cells=0,squares=0,equalities=0,nonzeros=0,m=2*n+1;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k},reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,squares,equalities,nonzeros,...extra});
 try{
  pay(1+n+input.length);reserve(m);const rows=[];
  function put(M,k,a){pay(1);const z=mod((M.get(k)??0)+mod(a));if(z){if(!M.has(k))reserve(1);M.set(k,z)}else M.delete(k)}
  function emit(L,h,active){const R=new Map();for(const [i,a] of L){put(R,2*i,a);put(R,2*i+1,a)}if(h)put(R,2*n,h);if(active){put(R,m++,2);nonzeros++}else equalities++;const row=[...R].sort((a,b)=>{pay(1);return a[0]-b[0]});reserve(1+2*row.length);rows.push(row)}
  for(const f of input){ck(Number.isSafeInteger(f.c)&&Array.isArray(f.l)&&Array.isArray(f.q),"polynomial");const Q=new Map(),B=new Map();
   for(const [i,a] of f.l){ck(Number.isInteger(i)&&i>=0&&i<n&&Number.isSafeInteger(a),"linear");put(B,i,a)}
   for(const [i,j,a] of f.q){ck(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&i<=j&&j<n&&Number.isSafeInteger(a),"quadratic");put(Q,i*n+j,a)}
   if(!Q.size){emit(B,mod(f.c),false);continue}
   let p=-1,a=0;for(const [k,v] of Q){pay(1);let i=Math.floor(k/n);if(i===k%n){p=i;a=v;break}}
   if(p<0)return done("UNKNOWN",{reason:"non-square quadratic"});
   const L=new Map([[p,1]]);reserve(1);
   for(const [k,b] of Q){pay(1);let i=Math.floor(k/n),j=k%n;if(i!==j&&(i===p||j===p))put(L,i===p?j:i,2*a*b)}
   // Verify all nonzero quadratic coefficients, including absent terms.
   const terms=[...L].sort((x,y)=>{pay(1);return x[0]-y[0]});let count=terms.length*(terms.length+1)/2;
   if(Q.size!==count)return done("UNKNOWN",{reason:"non-square quadratic"});
   for(let i=0;i<terms.length;i++)for(let j=i;j<terms.length;j++){pay(1);const [u,v]=terms[i],[w,z]=terms[j];if(Q.get(u*n+w)!==mod(a*v*z*(i===j?1:2)))return done("UNKNOWN",{reason:"non-square quadratic"})}
   const b=B.get(p)??0;if(B.size!==(b?L.size:0))return done("UNKNOWN",{reason:"transverse linear part"});
   for(const [i,v] of L){pay(1);if((B.get(i)??0)!==mod(b*v))return done("UNKNOWN",{reason:"transverse linear part"})}
   // a L^2 + b L + c = a (L+h)^2 + c-a h^2, h=2ab.
   const h=mod(2*a*b),d=mod(h*h-a*mod(f.c));squares++;
   if(d===2)return done("EMPTY",{reason:"nonsquare target"});
   emit(L,h,d===1)
  }
  const q=P.projectiveAcquire(m,rows,{...caps,work:limit-work,cells:mem-cells,width:caps.width??10,goal:"witness"},K.hyperfabricAcquire);
  pay(q.work);reserve(q.cells);if(q.status!=="WITNESS")return done(q.status,{reason:"signed receiver"});
  const t=q.word[2*n],word=Array.from({length:n},(_,i)=>{pay(1);let x=mod(t*(q.word[2*i]+q.word[2*i+1]));return x===2?-1:x});reserve(n);
  for(const f of input){pay(1+f.l.length+f.q.length);ck(mod(mod(f.c)+f.l.reduce((s,[i,a])=>mod(s+mod(a)*word[i]),0)+f.q.reduce((s,[i,j,a])=>mod(s+mod(a)*word[i]*word[j]),0))===0,"original quadratic replay")}
  return done("WITNESS",{word})
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function quadraticPortfolio(n,F,caps,P,K){
 const q=rankOneAcquire(n,F,caps,P,K);if(q.status!=="UNKNOWN")return {...q,route:"signed-square"};
 const cap=caps.work??5e7,mem=caps.cells??5e6,a=quadraticAcquire(n,F,{...caps,work:cap-q.work,cells:mem-q.cells});return {...a,work:q.work+a.work,cells:q.cells+a.cells,route:"common-fibre"}
}

function signedCampaign(P,K){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:2e8,cells:2e7,coarse:6,width:12};
 const ev=(f,x)=>mod(f.c+f.l.reduce((s,[i,a])=>s+a*x[i],0)+f.q.reduce((s,[i,j,a])=>s+a*x[i]*x[j],0));
 let seed=369114,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,admitted=0,unknown=0;
 for(let n=1;n<=5;n++)for(let k=0;k<60;k++){
  const F=Array.from({length:rnd(7)},()=>{let v=Array.from({length:n},()=>rnd(3)-1),a=rnd(3)-1,b=rnd(3)-1,l=v.flatMap((v,i)=>v?[[i,b*v]]:[]),q=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++)if(v[i]&&v[j]&&a)q.push([i,j,a*v[i]*v[j]*(i===j?1:2)]);return {c:rnd(3)-1,l,q}});
  let yes=false;for(let i=0;i<3**n;i++){let x=Array.from({length:n},(_,j)=>Math.floor(i/3**j)%3);points++;if(F.every(f=>ev(f,x)===0))yes=true}
  let q=rankOneAcquire(n,F,caps,P,K);if(q.status==="UNKNOWN")unknown++;else{ck(q.status===(yes?"WITNESS":"EMPTY"),"signed oracle");admitted++}
  let p=quadraticPortfolio(n,F,caps,P,K);ck(p.status===(yes?"WITNESS":"EMPTY"),"portfolio oracle");cases++
 }
 let family=[];for(let n of [8,32,128,512]){let F=Array.from({length:n},(_,i)=>({c:-1,l:[],q:[[i,i,1]]}));let q=quadraticPortfolio(n,F,{...caps,coarse:0,width:0},P,K);ck(q.status==="WITNESS"&&q.route==="signed-square"&&q.word.every(a=>a*a===1),"independent square");
  let bad=quadraticPortfolio(n,[...F,{c:0,l:[],q:[[0,0,1]]}],{...caps,coarse:0,width:0},P,K);ck(bad.status==="EMPTY","square contradiction");family.push({n,work:q.work,negativeWork:bad.work,route:q.route})}
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){let F=[{c,l:[[0,b]],q:[[0,0,a]]}],q=quadraticPortfolio(1,F,caps,P,K);ck(q.status===([0,1,2].some(x=>ev(F[0],[x])===0)?"WITNESS":"EMPTY"),"single axis")}
 return {cases,points,admitted,unknown,family,axis:27}
}
module.exports={quadraticAcquire,campaign,rankOneAcquire,quadraticPortfolio,signedCampaign};
if(require.main===module)console.log(JSON.stringify({fibre:campaign(),signed:signedCampaign(require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js'))},null,2));
