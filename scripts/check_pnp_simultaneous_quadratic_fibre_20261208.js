'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Balanced F3 simultaneous quadratic fibres.
function quadraticAcquire(n,input,caps={},deps=null){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)},limit=caps.work??5e7,mem=caps.cells??5e6,cap=caps.coarse??6;
 ck([n,limit,mem,cap].every(Number.isSafeInteger)&&n>=0&&Number.isSafeInteger(n*n)&&limit>=0&&mem>=0&&cap>=0&&cap<=12,"limits");
 let work=0,cells=0,radical=0,fibre=0,coarse=0,trials=0,signedRows=0,signedTrials=0,refusedFibres=0,unarySolved=0,isotropicProbes=0,isotropicExtensions=0;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k};
 const reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,radical,fibre,coarse,trials,signedRows,signedTrials,refusedFibres,unarySolved,isotropicProbes,isotropicExtensions,...extra});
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
  const hard=[],soft=[];
  function squareChart(f){
   if(!f.q.length)return null;
   const p=f.q.find(([i,j])=>i===j);pay(1+f.q.length);if(!p)return null;
   const [i,,a]=p,L=new Map([[i,1]]),Q=new Map(f.q.map(([j,k,b])=>[j*n+k,b])),B=new Map(f.l);reserve(1+Q.size+B.size);
   for(const [j,k,b] of f.q){pay(1);if(j!==k&&(j===i||k===i)){reserve(1);L.set(j===i?k:j,mod(2*a*b))}}
   const terms=[...L].sort((a,b)=>{pay(1);return a[0]-b[0]});
   if(Q.size!==terms.length*(terms.length+1)/2)return null;
   for(let j=0;j<terms.length;j++)for(let k=j;k<terms.length;k++){pay(1);const [u,v]=terms[j],[w,z]=terms[k];if(Q.get(u*n+w)!==mod(a*v*z*(j===k?1:2)))return null}
   const b=B.get(i)??0;if(B.size!==(b?L.size:0))return null;
   for(const [j,v] of L){pay(1);if((B.get(j)??0)!==mod(b*v))return null}
   const h=mod(2*a*b),d=mod(h*h-a*f.c);return {L:terms,h,d}
  }
  for(const f of F){pay(1);const a=deps?squareChart(f):null;
   if(a){signedRows++;if(a.d===2)return done("EMPTY",{reason:"nonsquare target"});soft.push(a);reserve(1)}
   else{hard.push(f);reserve(1)}}
  // Stack the actual polar rows. Their common nullspace is coordinate invariant.
  const R=echelon(n),degree=Array(n).fill(0);reserve(n);
  for(const f of hard){const rows=new Map();for(const [i,j,a] of f.q){pay(1);if(!rows.has(i))rows.set(i,vec());if(!rows.has(j))rows.set(j,vec());let x=rows.get(i),y=rows.get(j);x[j]=mod(x[j]+a);y[i]=mod(y[i]+a);degree[i]++;degree[j]++}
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
   for(const f of hard){if(ev(f,v,true)!==0){ok=false;break}const b=polar(f,v);if(b.size)for(const k of K){if(dot(b,k)!==0){ok=false;break}}if(!ok)break}
   if(ok&&P.insert(v)===1)K.push(v);
  }
  // Optional common orthogonal quotient extension on the actual hard
  // quadratic rows. The concurrent soft signed-square receiver is retained.
  const width=caps.isotropicSearch??0;
  ck(Number.isSafeInteger(width)&&width>=0&&width<=10,"isotropic search width");
  if(width){
   const active=hard.filter(f=>f.q.length);pay(1+hard.length);
   while(K.length<n){
    const A=echelon(n),J=echelon(n);for(const v of K){ck(J.insert(v)===1,"existing fibre basis");
     for(const f of active){const row=vec();for(const [i,a] of polar(f,v))row[i]=a;A.insert(row)}}
    const W=[];for(let i=0;i<n&&W.length<width;i++)if(!A.P[i]){
     const v=A.section(axis(i));if(J.insert(v)===1)W.push(v)}
    if(!W.length)break;
    let found=null;
    for(let t=1;t<3**W.length;t++){
     pay(1);let z=t;while(z%3===0){pay(1);z=Math.floor(z/3)}if(z%3===2)continue;
     const v=vec();z=t;
     for(const w of W){const a=z%3;z=Math.floor(z/3);pay(1+n);for(let j=0;j<n;j++)v[j]=mod(v[j]+a*w[j])}
     isotropicProbes++;if(active.every(f=>ev(f,v,true)===0)){found=v;break}
    }
    if(!found)break; // bounded slice refusal is not maximality
    for(const f of active){const b=polar(f,found);ck(K.every(k=>dot(b,k)===0),"extension orthogonality")}
    ck(P.insert(found)===1,"independent extension");K.push(found);isotropicExtensions++;
   }
  }
  fibre=K.length;
  // Complete to a basis, then certify every common fibre pair explicitly.
  const C=[];for(let i=0;i<n;i++){const v=axis(i);if(P.insert(v)===1)C.push(v)}
  coarse=C.length;ck(coarse+fibre===n,"basis");
  for(const f of hard)for(let i=0;i<K.length;i++){ck(ev(f,K[i],true)===0,"isotropy");const b=polar(f,K[i]);if(b.size)for(let j=0;j<i;j++)ck(dot(b,K[j])===0,"common polar");}
  if(coarse>cap)return done("UNKNOWN",{reason:"coarse dimension"});
  // Precompute the affine coefficient on each fibre axis and its coarse
  // dependence. No evaluation oracle or guessed cancellation is used.
  const prepared=hard.map(f=>K.map(v=>{let b=polar(f,v),a=0;pay(1+f.l.length);for(const [i,c] of f.l)a=mod(a+c*v[i]);reserve(C.length+1);return [a,...C.map(u=>dot(b,u))]}));
  const restricted=soft.map(g=>{const dotL=v=>{pay(1+g.L.length);return mod(g.L.reduce((a,[i,b])=>a+b*v[i],0))};reserve(1+K.length+C.length);
   return {d:g.d,h:g.h,k:K.map(dotL),c:C.map(dotL)}});
  for(let trial=0;trial<3**coarse;trial++){trials++;pay(1+coarse);const t=[];let z=trial;for(let i=0;i<coarse;i++){t.push(z%3);z=Math.floor(z/3)}
   const x=vec();for(let j=0;j<coarse;j++){pay(n);for(let i=0;i<n;i++)x[i]=mod(x[i]+t[j]*C[j][i])}
   const E=echelon(fibre);let ok=true;
   for(let j=0;j<hard.length;j++){reserve(fibre);const a=prepared[j].map(([b,...v])=>{pay(1+coarse);return mod(v.reduce((s,c,i)=>s+c*t[i],b))});
    if(E.insert(a,mod(-ev(hard[j],x)))<0){ok=false;break}}
   if(!ok)continue;
   let y;
   if(!soft.length)y=E.section();
   else{
    const base=E.section(),free=[];for(let j=0;j<fibre;j++){pay(1);if(!E.P[j])free.push(j)}
    const basis=free.map(j=>{reserve(2*fibre);const u=Array(fibre).fill(0);u[j]=1;return E.section(u).map((a,i)=>{pay(1);return mod(a-base[i])})});
    const D=new Uint8Array(free.length).fill(7),coupled=[],incident=new Set();reserve(free.length);
    for(const g of restricted){
     const dot=(v,w)=>{pay(1+v.length);return mod(v.reduce((a,b,i)=>a+b*w[i],0))};
     const h=mod(g.h+dot(g.c,t)+dot(g.k,base)),L=basis.map(v=>dot(g.k,v));
     const nz=L.flatMap((a,i)=>a?[[i,a]]:[]);pay(1+L.length);reserve(1+2*nz.length);
     if(!nz.length){if(mod(h*h)!==g.d){ok=false;break}continue}
     if(nz.length===1){const [i,a]=nz[0];let mask=0;for(let z=0;z<3;z++){pay(1);if(mod((h+a*z)**2)===g.d)mask|=1<<z}D[i]&=mask;if(!D[i]){ok=false;break}continue}
     coupled.push({nz,h,d:g.d});for(const [i] of nz){pay(1);incident.add(i)}
    }
    if(!ok)continue;
    const values=Array(free.length).fill(0),ids=new Map(),system=[];reserve(2*free.length);
    for(let i=0;i<free.length;i++){pay(1);if(incident.has(i)){ids.set(i,ids.size);continue}values[i]=[0,1,2].find(a=>D[i]>>a&1);unarySolved++}
    // Exact unary masks are either one value, two values (one excluded),
    // or unrestricted. Keep them as actual affine square restrictions.
    function emit(nz,h,d){const l=[],q=[];if(d===0){for(const [i,a] of nz){pay(1);l.push([i,a])}system.push({c:h,l,q})}
     else{for(const [i,a] of nz){pay(1);if(h)l.push([i,mod(2*h*a)])}for(let i=0;i<nz.length;i++)for(let j=i;j<nz.length;j++){pay(1);reserve(3);q.push([nz[i][0],nz[j][0],mod(nz[i][1]*nz[j][1]*(i===j?1:2))])}system.push({c:mod(h*h-1),l,q})}reserve(1+2*l.length+q.length)}
    for(const [i,j] of ids){const a=[0,1,2].filter(z=>D[i]>>z&1);pay(1);if(a.length===1)emit([[j,1]],mod(-a[0]),0);else if(a.length===2)emit([[j,1]],mod(-[0,1,2].find(z=>!a.includes(z))),1)}
    for(const g of coupled)emit(g.nz.map(([i,a])=>[ids.get(i),a]),g.h,g.d);
    if(ids.size){
     signedTrials++;const a=rankOneAcquire(ids.size,system,{...caps,work:limit-work,cells:mem-cells},deps.P,deps.K);
     pay(a.work);reserve(a.cells);if(a.status==="UNKNOWN"){refusedFibres++;continue}if(a.status==="EMPTY")continue;
     ck(a.status==="WITNESS"&&a.word.length===ids.size,"signed fibre");for(const [i,j] of ids){pay(1);values[i]=mod(a.word[j])}
    }
    const u=Array(fibre).fill(0);reserve(fibre);for(let j=0;j<free.length;j++){pay(1);u[free[j]]=values[j]}y=E.section(u);
   }
   for(let j=0;j<fibre;j++){pay(n);for(let i=0;i<n;i++)x[i]=mod(x[i]+y[j]*K[j][i])}
   ck(F.every(f=>ev(f,x)===0),"original polynomial replay");
   return done("WITNESS",{word:x.map(a=>a===2?-1:a)});
  }
  return refusedFibres?done("UNKNOWN",{reason:"unresolved signed fibre"}):done("EMPTY")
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

function mixedCampaign(P,K){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:2e8,cells:2e7,coarse:6,width:12};
 const ev=(f,x)=>mod(f.c+f.l.reduce((s,[i,a])=>s+a*x[i],0)+f.q.reduce((s,[i,j,a])=>s+a*x[i]*x[j],0));
 let seed=369115,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,yes=0,no=0,refused=0;
 for(let n=1;n<=6;n++)for(let k=0;k<60;k++){let F=Array.from({length:1+rnd(7)},()=>{let l=[],q=[],v=Array.from({length:n},()=>rnd(3)-1),a=rnd(3)-1,b=rnd(3)-1;
  if(rnd(2)){for(let i=0;i<n;i++){if(v[i]&&b)l.push([i,b*v[i]]);for(let j=i;j<n;j++)if(v[i]&&v[j]&&a)q.push([i,j,a*v[i]*v[j]*(i===j?1:2)])}}
  else for(let i=0;i<n;i++){if(rnd(2))l.push([i,rnd(3)-1]);for(let j=i;j<n;j++)if(rnd(3)===0)q.push([i,j,rnd(3)-1])}
  return {c:rnd(3)-1,l,q}});
  let want=false;for(let i=0;i<3**n;i++){let x=Array.from({length:n},(_,j)=>Math.floor(i/3**j)%3);points++;if(F.every(f=>ev(f,x)===0))want=true}
  let q=quadraticAcquire(n,F,caps,{P,K});if(q.status==="UNKNOWN")refused++;else{ck(q.status===(want?"WITNESS":"EMPTY"),"mixed oracle");if(want){yes++;ck(F.every(f=>ev(f,q.word)===0),"mixed replay")}else no++}cases++
 }
 const family=[];for(let k of [4,8,16,32]){const n=1+2*k,F=[];
  for(let i=1;i<=k;i++){F.push({c:-1,l:[],q:[[0,i,1]]},{c:-1,l:[],q:[[k+i,k+i,1]]},{c:-1,l:[],q:[[i,i,1],[i,k+i,2],[k+i,k+i,1]]})}
  const c={...caps,coarse:1,width:0},old=quadraticPortfolio(n,F,c,P,K),p=quadraticAcquire(n,F,c,{P,K}),bad=quadraticAcquire(n,[...F,{c:0,l:[],q:[[1,1,1],[1,k+1,2],[k+1,k+1,1]]}],c,{P,K});
  ck(old.status==="UNKNOWN"&&p.status==="WITNESS"&&bad.status==="EMPTY"&&p.coarse===1,"mixed family "+JSON.stringify({old,p,bad}));
  family.push({n,work:p.work,negativeWork:bad.work,coarse:p.coarse,signedRows:p.signedRows,trials:p.trials,unarySolved:p.unarySolved})
 }
 const F=[{c:-1,l:[],q:[[0,1,1]]},{c:-1,l:[],q:[[2,2,1],[2,3,2],[3,3,1]]}];
 const refuse={...P,projectiveAcquire:()=>({status:"UNKNOWN",work:0,cells:0})};
 let q=quadraticAcquire(4,F,{...caps,coarse:1},{P:refuse,K});ck(q.status==="UNKNOWN"&&q.refusedFibres===2,"unknown propagation");
 let z=quadraticAcquire(4,F,{...caps,coarse:1},{P,K});ck(z.status==="WITNESS"&&z.signedTrials>0,"actual coupled delegate");
 return {cases,points,yes,no,refused,family,refusal:q.refusedFibres,coupled:z.signedTrials}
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
module.exports={quadraticAcquire,campaign,rankOneAcquire,quadraticPortfolio,signedCampaign,mixedCampaign};
if(require.main===module)console.log(JSON.stringify({fibre:campaign(),signed:signedCampaign(require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js'))},null,2));
