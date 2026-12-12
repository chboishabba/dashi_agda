'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Signed pair conservation chart and exact original make/break replay. Classical signed graph quotient and focused walk.
function pairChart(n,F,cap){
 let B={left:cap},stop={},pay=w=>{if(!Number.isSafeInteger(w)||w<0||w>B.left)throw stop;B.left-=w},norm=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>norm(c).join(",");
 try{
  if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(cap)||cap<0)throw Error("source");
  pay(1+3*n);let parent=Array.from({length:n+1},(_,i)=>i),phase=Array(n+1).fill(0),size=Array(n+1).fill(1),D=new Map(),proof=[];
  function root(i){let p=0;while(parent[i]!==i){pay(1);p^=phase[i];i=parent[i]}return [i,p]}
  for(let i=0;i<F.length;i++){let c=F[i];pay(1+c.length*c.length);if(!c.every(l=>Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n))throw Error("literal");let a=norm(c);if(a.length===2&&Math.abs(a[0])!==Math.abs(a[1]))D.set(a.join(","),i)}
  for(let [k,i] of D){pay(1);let [a,b]=norm(F[i]),j=D.get(key([-a,-b]));if(j===undefined)continue;let [u,s]=root(Math.abs(a)),[v,t]=root(Math.abs(b)),p=1^Number(a<0)^Number(b<0)^s^t;
   if(u===v){if(p)return {status:"UNKNOWN",reason:"inconsistent pair chart",work:cap-B.left};continue}
   if(size[u]<size[v])[u,v]=[v,u];parent[v]=u;phase[v]=p;size[u]+=size[v];proof.push([i,j]);pay(1)
  }
  let ids=new Map(),owner=[];for(let i=1;i<=n;i++){pay(1);let [u,p]=root(i);if(!ids.has(u))ids.set(u,ids.size+1);owner.push([ids.get(u),p])}
  return {status:"CHART",n:ids.size,owner,proof,work:cap-B.left}
 }catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",work:cap-B.left}}
}

function verifyChart(n,F,C,cap){
 let work=0,stop={},bad={},pay=w=>{if(!Number.isSafeInteger(w)||w<0||w>cap-work)throw stop;work+=w},ck=b=>{if(!b)throw bad},norm=c=>[...new Set(c)].sort((a,b)=>a-b);
 try{
  ck(Number.isSafeInteger(n)&&n>=0&&Number.isSafeInteger(C.n)&&C.n>=0&&C.n<=n&&Array.isArray(C.owner)&&C.owner.length===n&&Array.isArray(C.proof)&&C.proof.length===n-C.n);
  pay(1+3*n);let adj=Array.from({length:n},()=>[]),seen=new Set();
  for(let [i,j] of C.proof){pay(1);ck(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&j>=0&&i<F.length&&j<F.length);
   let a=norm(F[i]),b=norm(F[j]);pay(1+F[i].length**2+F[j].length**2);ck(a.length===2&&Math.abs(a[0])!==Math.abs(a[1])&&a.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=n)&&b.join(",")===norm(a.map(l=>-l)).join(","));
   let u=Math.abs(a[0])-1,v=Math.abs(a[1])-1,p=1^Number(a[0]<0)^Number(a[1]<0);adj[u].push([v,p]);adj[v].push([u,p])
  }
  for(let i=0;i<n;i++){pay(1);let [r,p]=C.owner[i];ck(Number.isInteger(r)&&r>=1&&r<=C.n&&(p===0||p===1));if(seen.has(i))continue;let roots=new Set(),q=[[i,0]],vmap=new Map([[i,0]]);seen.add(i);
   for(let h=0;h<q.length;h++){let [v,s]=q[h];pay(1);ck(C.owner[v][0]===r&&(C.owner[v][1]^p)===s);roots.add(v);for(let [w,t] of adj[v]){pay(1);if(vmap.has(w)){ck(vmap.get(w)===(s^t));continue}ck(!seen.has(w));seen.add(w);vmap.set(w,s^t);q.push([w,s^t])}}
   ck(q.some(([v])=>C.owner[v][1]===0));
  }
  ck(new Set(C.owner.map(x=>x[0])).size===C.n);
  // Each chart component must be distinct, not just consistent within itself.
  let groups=Array.from({length:n},()=>-1),k=0;for(let i=0;i<n;i++)if(groups[i]<0){let q=[i];groups[i]=k;for(let h=0;h<q.length;h++)for(let [j] of adj[q[h]]){pay(1);if(groups[j]<0){groups[j]=k;q.push(j)}}k++}
  ck(k===C.n);let relation=new Map();for(let i=0;i<n;i++){pay(1);let r=C.owner[i][0];if(relation.has(r))ck(relation.get(r)===groups[i]);else relation.set(r,groups[i])}
  return {status:"VERIFIED_CHART",work}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work};if(e===bad||e instanceof TypeError)return {status:"REJECTED",work};throw e}
}

function quotientWalk(n,F,M,cap=1000000,seed=null){
 let work=0,stop={},pay=w=>{if(!Number.isSafeInteger(w)||w<0||w>cap-work)throw stop;work+=w},done=(status,extra={})=>({status,work,...extra});
 const truth=(c,x)=>c.some(l=>x[Math.abs(l)-1]===Number(l>0));
 try{
  let C=pairChart(n,F,cap-work);pay(C.work);if(C.status!=="CHART")return done("UNKNOWN",{reason:C.reason});
  let V=verifyChart(n,F,C,cap-work);pay(V.work);if(V.status!=="VERIFIED_CHART")return done("UNKNOWN",{reason:"chart replay"});
  let G=[],ids=[];for(let i=0;i<F.length;i++){let c=F[i];pay(1+c.length*c.length);let a=[...new Set(c.map(l=>{let [j,p]=C.owner[Math.abs(l)-1];return (Number(l>0)^p)?j:-j}))];if(a.some(l=>a.includes(-l)))continue;G.push(a);ids.push(i)}
  let start=null,D0=null,H=G;
  if(seed!==null){if(!Array.isArray(seed)||seed.length!==n||seed.some(v=>v!==0&&v!==1))throw Error("seed");start=Array(C.n).fill(-1);pay(n);for(let i=0;i<n;i++){let [j,p]=C.owner[i],v=seed[i]^p;if(start[j-1]!==-1&&start[j-1]!==v)return done("UNKNOWN",{reason:"seed outside pair fibre"});start[j-1]=v}
   let retained=[],repair=new Set();D0=0;for(let c of G){pay(1+c.length);if(truth(c,start))retained.push(c);else{D0++;for(let l of c)repair.add(l)}}
   if(!D0)return done("WITNESS",{model:seed,dimension:C.n,defect:0});
   H=[...retained,[...repair]]
  }
  let q=M.unitGeometrySolve(C.n,H,cap-work,"signed-original");pay(q.work);
  if(q.status!=="WITNESS"&&seed!==null){q=M.unitGeometrySolve(C.n,H,cap-work,"implication-factor");pay(q.work)}
  if(q.status!=="WITNESS")return done("UNKNOWN",{dimension:C.n,clauses:G.length,reason:"delegate"});
  let w=BigInt(q.witness),z=Array.from({length:C.n},(_,i)=>Number(w>>BigInt(i)&1n)),x=C.owner.map(([j,p])=>z[j-1]^p);pay(1+n+C.n);
  let defect=0,old=0,make=0,br=0,changed=0;for(let i=0;i<F.length;i++){let c=F[i];pay(1+c.length);let b=truth(c,x);if(!b)defect++;if(seed!==null){let a=truth(c,seed);old+=+!a;make+=+(!a&&b);br+=+(a&&!b)}}
  if(seed===null&&defect!==0||seed!==null&&(old!==D0||defect>=old||br!==0||old-defect!==make-br))throw Error("literal replay");
  if(seed!==null){for(let i=0;i<n;i++){pay(1);changed+=+(seed[i]!==x[i])}}
  return done(seed===null||defect===0?"WITNESS":"PRODUCTIVE",{model:x,dimension:C.n,clauses:G.length,defect,old,make,break:br,changed,chart:C.proof.length});
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function campaign(M,K,G,P,Q,R,D){
 const cap=1000000,caps={work:cap,cells:500000,width:8,coarse:4,gaussEquations:3},rows=[],strict=[],controls={cases:0,points:0,charts:0,rejected:0};
 let seed=369120,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)};
 function fixture(k){let F=[];for(let i=0;i<k;i++){let a=2*i+1,b=a+1;F.push([a,b],[-a,-b],[-a,2*((i+1)%k)+1])}F.push([1,3,5]);return F}
 for(let k of [3,4,8,16,32,64,128]){let F=fixture(k),x=Array.from({length:2*k},(_,i)=>i%2),a=quotientWalk(2*k,F,M,cap,x);if(a.status!=="WITNESS"||a.changed!==2*k||a.old!==1||a.make!==1||a.break!==0)throw Error("strict family");
  if(k<=8)for(let i=0;i<2**k;i++){let y=Array.from({length:2*k},(_,j)=>(i>>Math.floor(j/2)&1)^(j%2));controls.points++;if(F.every(c=>c.some(l=>y[Math.abs(l)-1]===Number(l>0)))&&i!==2**k-1)throw Error("strict radius")}
  strict.push({k,n:2*k,work:a.work,changed:a.changed,defect:a.defect})
 }
 for(let n=1;n<=7;n++)for(let t=0;t<24;t++){let F=[];for(let j=0;j<n*2;j++){if(n===1)break;let a=1+rnd(n),b=1+rnd(n-1);if(b>=a)b++;a*=rnd(2)?1:-1;b*=rnd(2)?1:-1;F.push([a,b],[-a,-b])}
  let C=pairChart(n,F,cap);controls.cases++;if(C.status!=="CHART")continue;let v=verifyChart(n,F,C,cap);if(v.status!=="VERIFIED_CHART")throw Error("chart");controls.charts++;
  for(let i=0;i<2**n;i++){let x=Array.from({length:n},(_,j)=>i>>j&1),z=Array(C.n).fill(-1),ok=true;for(let j=0;j<n;j++){let [r,p]=C.owner[j],b=x[j]^p;if(z[r-1]>=0&&z[r-1]!==b)ok=false;z[r-1]=b}let sat=F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0)));controls.points++;if(sat!==ok)throw Error("exact chart")}
  if(C.proof.length){let b=JSON.parse(JSON.stringify(C));b.owner[0][1]^=1;if(verifyChart(n,F,b,cap).status==="REJECTED")controls.rejected++}
 }
 for(let [k,w] of [[16,8],[24,12],[32,16]]){let plant=Array.from({length:k},()=>rnd(2)),core=[];for(let j=0;j<Math.round(4.26*k);j++){let I=new Set();while(I.size<3)I.add(1+rnd(k));let c=[...I].map(i=>rnd(2)?i:-i);if(!c.some(l=>plant[Math.abs(l)-1]===Number(l>0)))c[0]*=-1;core.push(c)}
  let n=k*w,ph=Array.from({length:n},()=>rnd(2)),lit=(g,i)=>((g*w+i)+1)*(ph[g*w+i]?-1:1),F=[];
  for(let g=0;g<k;g++)for(let i=0;i<w;i++)for(let j=i+1;j<w;j++){let a=lit(g,i),b=lit(g,j);F.push([a,-b],[-a,b])}
  for(let c of core)F.push(c.map(l=>Math.sign(l)*lit(Math.abs(l)-1,rnd(w))));
  let x=Array.from({length:n},(_,i)=>plant[Math.floor(i/w)]^ph[i]);if(!F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0))))throw Error("plant");
  let a=quotientWalk(n,F,M,cap),comparators={};for(let mode of ["signed-original","signed-break","flat-walk","affine-flat","implication-factor","break-first","cube-support-adaptive-projections"]){let b=M.unitGeometrySolve(n,F,cap,mode);if(b.status==="WITNESS"&&!M.valid(F,BigInt(b.witness)))throw Error("baseline");comparators[mode]={status:b.status,work:b.work}}
  const S=K.compile(n,F,cap),C=K.codeRows(S,caps.cells);let b=K.hyperfabricSource(S,{...caps,work:cap-S.work,goal:"witness"}),g=G.portfolio(n,F,K,P,Q,R,caps);comparators.signed={status:b.status,work:b.work};comparators.sparse={status:g.status,work:g.work};let d=K.codeAcquire(S,D,{cells:caps.cells,algebra:cap,dual:cap});comparators.fourier={status:d.status,work:d.dual};let p=C?P.projectiveAcquire(C.m,C.H.map(r=>r.flatMap((v,i)=>v?[[i,v]]:[])),caps,K.hyperfabricAcquire):{status:"UNKNOWN"};comparators.projective={status:p.status,work:p.work};let r=C?R.rowSpanAcquire(C.m,[...C.H.map(r=>({c:0,l:r.flatMap((b,i)=>b?[[i,b]]:[]),q:[]})),...Array.from({length:C.m},(_,i)=>({c:-1,l:[],q:[[i,i,1]]}))],caps,P,K,Q):{status:"UNKNOWN"};comparators.quadratic={status:r.status,work:r.work};
  if(a.status==="WITNESS"&&!F.every(c=>c.some(l=>a.model[Math.abs(l)-1]===Number(l>0))))throw Error("quotient");rows.push({k,w,n,clauses:F.length,F,plant:x,answer:a,comparators})
 }
 return {controls,strict,rows}
}
function productiveQueryWalk(n,Q,M,cap=1000000){
 let work=0,stop={},pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>cap-work)throw stop;work+=k};
 try{
  if(!Number.isSafeInteger(n)||n<1||!Number.isSafeInteger(cap)||cap<0)throw Error("source");
  pay(n+1);let F=[],units=0;
  for(let c of Q){pay(1+c.length);if(!c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n))throw Error("literal");if(c.length===1&&c[0]===n){units++;continue}if(c[0]!==-n||c.slice(1).some(l=>Math.abs(l)===n))return {status:"UNKNOWN",work,reason:"not admitted query"};F.push(c.slice(1))}
  if(units!==1)return {status:"UNKNOWN",work,reason:"switch unit"};
  let q=quotientWalk(n-1,F,M,cap-work);pay(q.work);
  if(q.status!=="WITNESS")return {...q,work};
  let x=[...q.model,1];pay(n+Q.reduce((s,c)=>s+1+c.length,0));
  if(!Q.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0))))throw Error("query replay");
  return {...q,work,model:x}
 }catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",work,reason:"budget"}}
}
function plantedChartControls(A){
 let seed=120,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)},stats={cases:0,points:0,verified:0,tamper:0};
 for(let n=2;n<=8;n++)for(let t=0;t<32;t++){
  let F=[],x=Array.from({length:n},()=>rnd(2));for(let j=1;j<n;j++){if(j>1&&rnd(3)===0)continue;let i=rnd(j),a=x[i]?i+1:-i-1,b=x[j]?-j-1:j+1;F.push([a,b],[-a,-b])}
  let C=A.pairChart(n,F,1e6),v=A.verifyChart(n,F,C,1e6);if(v.status!=="VERIFIED_CHART")throw Error("planted chart");
  for(let j=0;j<2**n;j++){let y=Array.from({length:n},(_,i)=>j>>i&1),z=Array(C.n).fill(-1),ok=true;for(let i=0;i<n;i++){let [r,p]=C.owner[i],s=y[i]^p;if(z[r-1]>=0&&z[r-1]!==s)ok=false;z[r-1]=s}let sat=F.every(c=>c.some(l=>y[Math.abs(l)-1]===Number(l>0)));if(sat!==ok)throw Error("chart oracle");stats.points++}
  let c=JSON.parse(JSON.stringify(C)),first=F[C.proof[0][0]][0];c.owner[Math.abs(first)-1][1]^=1;if(A.verifyChart(n,F,c,1e6).status!=="REJECTED")throw Error("tamper");stats.tamper++;stats.cases++;stats.verified++
 }return stats
}
module.exports={pairChart,verifyChart,quotientWalk,campaign,productiveQueryWalk,plantedChartControls};
if(require.main===module){const names=["check_pnp_mixed_source_certificate_20261129.js","check_pnp_f3_functional_motif_20261208.js","check_pnp_sparse_moment_portfolio_20261208.js","check_pnp_projective_column_witness_20261208.js","check_pnp_simultaneous_quadratic_fibre_20261208.js","check_pnp_quadratic_row_span_20261208.js","check_pnp_colour_tension_20261208.js"];console.log(JSON.stringify(campaign(...names.map(n=>require('./'+n))),null,2));}
