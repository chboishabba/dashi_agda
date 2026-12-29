'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Exact anchor-cut certificate, independent replay, bounded candidate portfolio. Logical meters, not native machine clock.
function certifiedContract(H,n,caps={}){
 const mod=x=>(x%3+3)%3,stop={},limit=caps.work??3e7,mem=caps.cells??5e6;
 let work=0,cells=0,steps=[],rows=H.map(r=>r.slice()),B=null;
 const pay=(w,c=0)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)throw stop;work+=w;cells+=c};
 const done=(status,reason,extra={})=>({status,reason,work,cells,steps,rows,basis:B,...extra});
 function dot(a,b){pay(a.length+1);return mod(a.reduce((s,x,i)=>mod(s+x*b[i]),0))}
 function rr(A,d,proof=false){
  let r=A.length;pay((r+1)*(d+1)+(proof?r*r:0),(r+1)*(d+1)+(proof?r*r:0));
  let M=A.map((v,i)=>proof?[...v,...Array.from({length:r},(_,j)=>+(i===j))]:v.slice()),p=[];
  for(let j=0;j<d&&p.length<r;j++){let h=p.length,i=h;while(i<r&&!M[i][j]){pay(1);i++}pay(1);if(i===r)continue;
   [M[h],M[i]]=[M[i],M[h]];let a=M[h][j];pay(M[h].length);M[h]=M[h].map(x=>mod(a*x));
   for(let t=0;t<r;t++){pay(1);if(t!==h&&M[t][j]){let a=M[t][j];pay(M[t].length);M[t]=M[t].map((x,l)=>mod(x-a*M[h][l]))}}
   p.push(j);
  }return {M,p};
 }
 function kernel(A,d){let R=rr(A,d),f=Array.from({length:d},(_,i)=>i).filter(i=>!R.p.includes(i));pay((d+1)*(f.length+1),(d+1)*(f.length+1));return f.map(j=>{let v=Array(d).fill(0);v[j]=1;R.p.forEach((i,h)=>v[i]=mod(-R.M[h][j]));return v})}
 function keys(k){pay(k*(k+1),k*(k+1));let K=[];for(let i=0;i<k;i++)for(let j=i;j<k;j++)K.push([i,j]);return K}
 function prod(a,b,K){pay(K.length+1,K.length+1);return [...K.map(([i,j])=>mod(a[i]*b[j]+(i===j?0:a[j]*b[i]))),0]}
 try{
  pay((H.length+1)*(n+1),(H.length+1)*(n+1));
  if(!Number.isSafeInteger(n)||n<0||!H.every(r=>r.length===n&&r.every(x=>[0,1,2].includes(x))))throw Error("source");
  if(n===0)return done("WITNESS","empty source",{word:[]});
  for(;;){
   const R=rr(rows,n,true),free=Array.from({length:n},(_,i)=>i).filter(i=>!R.p.includes(i)),k=free.length;
   pay(n*(k+1),n*(k+1));B=Array.from({length:n},(_,i)=>free.map(j=>i===j?1:R.p.includes(i)?mod(-R.M[R.p.indexOf(i)][j]):0));
   const chart={free,pivots:R.p.map((i,h)=>({i,coeff:R.M[h].slice(n)})),B};
   let step={chart,cuts:[]};steps.push(step);
   if(B.some(b=>b.every(x=>!x))){step.end="zero";return done("EMPTY","zero form")}
   const K=keys(k),m=K.length,A=B.map(b=>{let v=prod(b,b,K);v[m]=2;return v}),G=rr(A,m+1,true);
   if(G.p.includes(m)){step.end="constant";step.coeff=G.M[G.p.indexOf(m)].slice(m+1);return done("EMPTY","diagonal contradiction")}
   let y=Array(m).fill(0);G.p.forEach((j,i)=>y[j]=mod(-G.M[i][m]));
   const D=kernel(A.map(r=>r.slice(0,m)),m);
   function col(v,a){pay(m+k,k);let c=Array(k).fill(0);K.forEach(([i,j],l)=>{c[i]=mod(c[i]+v[l]*a[j]);if(i!==j)c[j]=mod(c[j]+v[l]*a[i])});return c}
   function combine(v){let t=v.slice(),coeff=Array(n).fill(0);pay(n+m+1,n+m+1);G.p.forEach((j,h)=>{let a=t[j];if(a){pay(m+n+1);t=t.map((v,i)=>mod(v-a*G.M[h][i]));coeff=coeff.map((v,i)=>mod(v+a*G.M[h][m+1+i]))}});if(t.some(Boolean))throw Error("not in diagonal span");return coeff}
   let selected=[];
   for(let a=0;a<n;a++){let C=[y,...D].map(v=>col(v,B[a])),word=B.map(b=>dot(b,C[0]));if(word.every(Boolean)){if(!rows.every(r=>dot(r,word)===0))throw Error("witness");return done("WITNESS","anchor column",{word})}
    for(let u of kernel(C,k)){
     let r=rr([...selected,u],k);if(r.p.length===selected.length)continue;
     let coeff=combine(prod(u,B[a],K)),row=Array(n).fill(0);free.forEach((j,i)=>row[j]=u[i]);pay(n+k+1,n+k+1);
     selected.push(u);step.cuts.push({anchor:a,u,coeff,row});
     if(selected.length===k)break;
    }if(selected.length===k)break;
   }
   if(!selected.length){step.end="fixed";return done("UNKNOWN","fixed point")}
   rows.push(...step.cuts.map(c=>c.row));step.end="contract";
  }
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN","budget")}
}

function replay(H,n,steps,caps={}){
 const mod=x=>(x%3+3)%3,stop={},bad={},limit=caps.work??3e7,mem=caps.cells??5e6;let work=0,cells=0,rows=H.map(r=>r.slice()),basis=null;
 const pay=(w,c=0)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)throw stop;work+=w;cells+=c},ck=b=>{if(!b)throw bad};
 const done=(status)=>({status,work,cells,rows,basis});
 const vec=(a,d)=>Array.isArray(a)&&a.length===d&&a.every(v=>v===0||v===1||v===2);
 function sum(A,c,d){pay((A.length+1)*(d+1),d);ck(vec(c,A.length));let s=Array(d).fill(0);A.forEach((r,i)=>r.forEach((v,j)=>s[j]=mod(s[j]+c[i]*v)));return s}
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 function dot(a,b){pay(a.length+1);return mod(a.reduce((s,v,i)=>mod(s+v*b[i]),0))}
 try{
  ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(steps)&&steps.length<=n+1&&rows.every(r=>vec(r,n)));
  for(let t=0;t<steps.length;t++){let s=steps[t],{free,pivots,B}=s.chart,k=free.length;pay((n+1)*(k+1),(n+1)*(k+1));ck(B.length===n&&B.every(b=>vec(b,k))&&new Set(free).size===k&&free.every(i=>Number.isInteger(i)&&i>=0&&i<n));
   let seen=new Set(free);free.forEach((j,l)=>ck(B[j].every((v,i)=>v===+(i===l))));
   for(let {i,coeff} of pivots){ck(Number.isInteger(i)&&i>=0&&i<n&&!seen.has(i));seen.add(i);let want=Array(n).fill(0);want[i]=1;free.forEach((j,l)=>want[j]=mod(-B[i][l]));ck(eq(sum(rows,coeff,n),want))}
   ck(seen.size===n);for(let r of rows)for(let j=0;j<k;j++)ck(dot(r,B.map(b=>b[j]))===0);basis=B;
   if(s.end==="zero"){ck(t===steps.length-1&&B.some(b=>b.every(v=>!v)));return done("VERIFIED_EMPTY")}
   let K=[];pay(k*(k+1),k*(k+1));for(let i=0;i<k;i++)for(let j=i;j<k;j++)K.push([i,j]);
   function poly(a,b,c){pay(K.length+1,K.length+1);return [...K.map(([i,j])=>mod(a[i]*b[j]+(i===j?0:a[j]*b[i]))),c]}
   const A=B.map(b=>poly(b,b,2));
   if(s.end==="constant"){ck(t===steps.length-1&&eq(sum(A,s.coeff,K.length+1),[...K.map(()=>0),1]));return done("VERIFIED_EMPTY")}
   ck(Array.isArray(s.cuts));for(let c of s.cuts){ck(Number.isInteger(c.anchor)&&c.anchor>=0&&c.anchor<n&&vec(c.u,k)&&c.u.some(Boolean));ck(eq(sum(A,c.coeff,K.length+1),poly(c.u,B[c.anchor],0)));let r=Array(n).fill(0);free.forEach((j,l)=>r[j]=c.u[l]);ck(eq(r,c.row));rows.push(r)}
   if(s.end==="fixed"){ck(t===steps.length-1&&s.cuts.length===0);return done("VERIFIED_RESIDUAL")}
   ck(s.end==="contract"&&s.cuts.length>0);
  }
  return done("INCOMPLETE");
 }catch(e){if(e===stop)return done("UNKNOWN");if(e===bad||e instanceof TypeError)return done("REJECTED");throw e}
}

function portfolio(n,F,K,P,Q,R,caps={}){
 const limit=caps.work??3e7,mem=caps.cells??5e6,mod=x=>(x%3+3)%3;let work=0,cells=0,route="compile",a,v;
 const charge=(w,c)=>{if(!Number.isSafeInteger(w)||!Number.isSafeInteger(c)||w<0||c<0||w>limit-work||c>mem-cells)return false;work+=w;cells+=c;return true};
 const done=(status,more={})=>({status,work,cells,route,contraction:a?.reason,verification:v?.status,...more});
 let S=K.compile(n,F,limit);if(!charge(S.work,0)||S.status!=="SYSTEM")return done("UNKNOWN");
 const inventory=(S.variables+2)*(S.rows.length+1);
 if(!charge(inventory,inventory))return done("UNKNOWN");
 let C=K.codeRows(S,inventory);if(!C)return done("UNKNOWN");
 const share=caps.preShare??0.25;
 a=certifiedContract(C.H,C.m,{work:Math.floor((limit-work)*share),cells:Math.floor((mem-cells)*share)});if(!charge(a.work,a.cells))throw Error("contract charge");
 function finish(word){const cost=1+S.variables+12*S.gates.length+F.reduce((s,c)=>s+c.length+1,0)+S.rows.reduce((s,r)=>s+r.terms.length+1,0);if(!charge(cost,S.variables))return done("UNKNOWN");let x=K.codeReopen(S,word.map(mod)),model=x.slice(0,n);if(!K.originalWitness(S,model)||!K.lift(S,model).every((v,i)=>v===x[i]))throw Error("source replay");return done("WITNESS",{model})}
 if(a.status==="WITNESS"){route="anchor-column";return finish(a.word)}
 if(a.status==="EMPTY"||a.reason==="fixed point"){
  v=replay(C.H,C.m,a.steps,{work:Math.floor((limit-work)*share),cells:Math.floor((mem-cells)*share)});if(!charge(v.work,v.cells))throw Error("replay charge");
  if(v.status==="VERIFIED_EMPTY"){route="anchor-certificate";return done("EMPTY",{certificate:a.steps})}
  if(v.status==="VERIFIED_RESIDUAL"&&R&&v.rows.length>C.H.length){
   let B=v.basis,k=B[0].length,cost=B.length*(k*(k+1)/2+1);
   if(charge(cost,3*cost)){let polys=B.map(b=>({c:-1,l:[],q:b.flatMap((x,i)=>b.slice(i).flatMap((y,j)=>{let c=mod(x*y*(j?2:1));return c?[[i,i+j,c]]:[]}))}));
    route="contracted-quadratic";let q=R.rowSpanAcquire(k,polys,{...caps,work:Math.floor((limit-work)/2),cells:Math.floor((mem-cells)/2)},P,K,Q);
    if(!charge(q.work,q.cells))throw Error("delegate charge");
    if(q.status==="WITNESS"){let z=B.map(b=>mod(b.reduce((s,x,i)=>mod(s+x*mod(q.word[i])),0)));return finish(z)}
    // A semantic delegated EMPTY is not an independent negative receipt.
    if(q.status==="EMPTY")return done("EMPTY",{negative:"semantic delegate, not receipt"});
   }
  }
 }
 route="original-signed-fallback";let q=K.hyperfabricSource(S,{...caps,width:caps.width??8,goal:"witness",work:limit-work,cells:mem-cells});if(!charge(q.work,q.cells))throw Error("fallback charge");
 if(q.status==="WITNESS")return finish(q.word);
 return done(q.status,{negative:q.status==="EMPTY"?"semantic fallback, not receipt":undefined})
}

function campaign(K,P,Q,R){
 let stats={cases:0,decided:0,unknown:0,baseUnknown:0,routes:{},work:0,baseWork:0,certificate:0};const caps={work:3e7,cells:5e6,width:8,coarse:4,gaussEquations:3};
 const C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>i>>j&1?-v:v));
 for(let m=0;m<256;m++){let F=C.filter((_,i)=>m>>i&1),S=K.compile(3,F,caps.work),base=K.hyperfabricSource(S,{...caps,work:caps.work-S.work,goal:"witness"}),a=portfolio(3,F,K,P,Q,R,caps);let yes=Array.from({length:8},(_,j)=>[j&1,j>>1&1,j>>2&1]).some(b=>K.originalWitness(S,b));
  if(a.status!=="UNKNOWN"&&(a.status==="WITNESS")!==yes)throw Error("CNF oracle");if(base.status!=="UNKNOWN"&&(base.status==="WITNESS")!==yes)throw Error("baseline");
  stats.cases++;stats[a.status==="UNKNOWN"?"unknown":"decided"]++;stats.baseUnknown+=+(base.status==="UNKNOWN");stats.routes[a.route]=(stats.routes[a.route]??0)+1;stats.work+=a.work;stats.baseWork+=base.work+S.work;stats.certificate+=+(a.verification==="VERIFIED_EMPTY")
 }return stats
}
module.exports={certifiedContract,replay,portfolio,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_f3_functional_motif_20261208.js'),require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_simultaneous_quadratic_fibre_20261208.js'),require('./check_pnp_quadratic_row_span_20261208.js')),null,2));
