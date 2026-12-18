'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Exact affine consequence extraction.
function rowSpanAcquire(n,input,caps,P,K,Q){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)},limit=caps.work??5e7,mem=caps.cells??5e6;
 ck([n,limit,mem].every(Number.isSafeInteger)&&n>=0&&Number.isSafeInteger(n*n+n+1)&&limit>=0&&mem>=0,"limits");
 let work=0,cells=0,linearRank=0,quadraticRank=0,rounds=0,hidden=0;const trace=[],cert=caps.certificate===true;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k};
 const reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,linearRank,quadraticRank,rounds,hidden,...extra});
 try{
  pay(1+n+input.length);reserve(n);
  function put(A,k,b){pay(1);const a=mod((A.get(k)??0)+mod(b));if(a){if(!A.has(k))reserve(1);A.set(k,a)}else A.delete(k)}
  function normalize(f,d){const A=new Map();ck(Number.isSafeInteger(f.c)&&Array.isArray(f.l)&&Array.isArray(f.q),"polynomial");
   put(A,d*d+d,f.c);for(const [i,a] of f.l){ck(Number.isInteger(i)&&i>=0&&i<d&&Number.isSafeInteger(a),"linear");put(A,d*d+i,a)}
   for(const [i,j,a] of f.q){ck(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&i<=j&&j<d&&Number.isSafeInteger(a),"quadratic");put(A,i*d+j,a)}return A}
  function decode(A,d){const l=[],q=[];let c=0;for(const [k,a] of A){pay(1);if(k<d*d)q.push([Math.floor(k/d),k%d,a]);else if(k<d*d+d)l.push([k-d*d,a]);else c=a}reserve(1+2*l.length+3*q.length);return {c,l,q}}
  let F=input.map(f=>normalize(f,n)),d=n;const original=F.slice(),history=[];reserve(F.length);
  function echelon(rows){const piv=new Map(),proof=new Map();let linear=0,quad=0;for(let rowId=0;rowId<rows.length;rowId++){const A0=rows[rowId],A=new Map(A0),C=cert?new Map([[rowId,1]]):null;reserve(A.size+(cert?1:0));pay(1+A.size);
    while(A.size){let k=Infinity;for(const i of A.keys()){pay(1);if(i<k)k=i}
     const a=A.get(k);if(k===d*d+d)return {bad:true,coeff:cert?[...C]:null};
     if(piv.has(k)){for(const [j,b] of piv.get(k))put(A,j,-a*b);if(cert)for(const [j,b] of proof.get(k))put(C,j,-a*b)}
     else{for(const [j,b] of A){pay(1);A.set(j,mod(a*b))}if(cert){for(const [j,b] of C){pay(1);C.set(j,mod(a*b))}proof.set(k,C);reserve(1)}piv.set(k,A);reserve(1);if(k<d*d)quad++;else linear++;break}
    }
   }return {piv,proof,linear,quad,bad:false}}
  while(true){
   const E=echelon(F);rounds++;if(E.bad){if(cert){reserve(1+2*E.coeff.length);trace.push({kind:"contradiction",coeff:E.coeff});return done("EMPTY",{reason:"row-span constant contradiction",certificate:trace})}return done("EMPTY",{reason:"row-span constant contradiction"})}
   quadraticRank=E.quad;if(!E.linear)break;
   linearRank+=E.linear;
   const explicit=F.filter(A=>{pay(1+A.size);return [...A.keys()].every(k=>k>=d*d)}).length;hidden+=Math.max(0,E.linear-explicit);
   const free=[],forms=Array(d);reserve(d);
   for(let i=0;i<d;i++){pay(1);if(!E.piv.has(d*d+i)){free.push(i);forms[i]=new Map([[free.length,1]]);reserve(2)}}
   for(let i=d-1;i>=0;i--){pay(1);if(forms[i])continue;const M=new Map(),A=E.piv.get(d*d+i);
    for(const [j,a] of A){pay(1);if(j===d*d+i)continue;if(j===d*d+d)put(M,0,-a);else for(const [k,b] of forms[j-d*d])put(M,k,-a*b)}forms[i]=M}
   if(cert){const pivots=[];for(let i=0;i<d;i++){pay(1);if(E.piv.has(d*d+i)){const coeff=[...E.proof.get(d*d+i)];reserve(1+2*coeff.length);pivots.push({pivot:i,coeff})}}trace.push({kind:'affine',pivots});reserve(1)}
   const e=free.length,constant=e*e+e;
   function mul(A,U,V,b){for(const [i,a] of U)for(const [j,c] of V){pay(1);const k=i===0?j===0?constant:e*e+j-1:j===0?e*e+i-1:Math.min(i-1,j-1)*e+Math.max(i-1,j-1);put(A,k,a*b*c)}}
   const next=[];for(const A of F){const M=new Map();for(const [k,a] of A){pay(1);if(k<d*d)mul(M,forms[Math.floor(k/d)],forms[k%d],a);
    else if(k<d*d+d){for(const [i,b] of forms[k-d*d])put(M,i===0?constant:e*e+i-1,a*b)}else put(M,constant,a)}
    if(M.size){next.push(M);reserve(1)}}
   history.push({forms,free:e});reserve(1);F=next;d=e;
  }
  const reduced=F.map(A=>decode(A,d));let a=null;
  if(caps.gaussEquations!==undefined){
   a=require('./pnp_quadratic_gauss_count_20261208.js').acquire(d,reduced,{equations:caps.gaussEquations,work:limit-work,cells:mem-cells});
   if(a.status==="UNKNOWN"){pay(a.work);reserve(a.cells);a=null}
  }
  if(!a)a=Q.quadraticAcquire(d,reduced,{...caps,directions:[],work:limit-work,cells:mem-cells},{P,K});
  pay(a.work);reserve(a.cells);if(a.status!=="WITNESS")return done(a.status,{residualDimension:d,reason:a.reason??"residual decision"});
  let x=a.word.map(mod);for(let i=history.length-1;i>=0;i--){const {forms}=history[i];x=forms.map(M=>{let a=0;for(const [j,b] of M){pay(1);a=mod(a+b*(j===0?1:x[j-1]))}return a});reserve(x.length)}
  ck(x.length===n,"reconstruction");for(const A of original){let z=0;for(const [k,a] of A){pay(1);z=mod(z+a*(k<n*n?x[Math.floor(k/n)]*x[k%n]:k<n*n+n?x[k-n*n]:1))}ck(z===0,"original replay")}
  return done("WITNESS",{word:x.map(a=>a===2?-1:a),residualDimension:d,coarse:a.coarse,signedRows:a.signedRows,gaussSolutions:a.solutions})
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function campaign(P,K,Q){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:2e8,cells:2e7,coarse:6,width:12};
 let seed=369116,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,yes=0,no=0,refused=0;
 const ev=(f,x)=>mod(f.c+f.l.reduce((a,[i,b])=>a+b*x[i],0)+f.q.reduce((a,[i,j,b])=>a+b*x[i]*x[j],0));
 for(let n=0;n<=6;n++)for(let k=0;k<48;k++){let F=Array.from({length:rnd(8)},()=>{let l=[],q=[];for(let i=0;i<n;i++){if(rnd(2))l.push([i,rnd(3)-1]);for(let j=i;j<n;j++)if(rnd(3)===0)q.push([i,j,rnd(3)-1])}return {c:rnd(3)-1,l,q}});
  let want=false;for(let t=0;t<3**n;t++){let x=Array.from({length:n},(_,j)=>Math.floor(t/3**j)%3);points++;if(F.every(f=>ev(f,x)===0))want=true}
  let a=rowSpanAcquire(n,F,caps,P,K,Q);if(a.status==="UNKNOWN")refused++;else{ck(a.status===(want?"WITNESS":"EMPTY"),"oracle");if(want){yes++;ck(F.every(f=>ev(f,a.word)===0),"replay")}else no++}cases++}
 const family=[];for(let n of [8,16,32,64]){const q=[];for(let i=0;i<n;i++)q.push([i,i,1]);const F=[{c:-1,l:[],q}];for(let i=1;i<n;i++)F.push({c:-1,l:[[i,1]],q});
  const c={...caps,coarse:0,width:0},old=Q.quadraticAcquire(n,F,c,{P,K}),p=rowSpanAcquire(n,F,c,P,K,Q),bad=rowSpanAcquire(n,[...F,{c:0,l:[],q}],c,P,K,Q);
  ck(old.status==="UNKNOWN"&&p.status==="WITNESS"&&bad.status==="EMPTY"&&p.linearRank===n-1&&p.residualDimension===1,"hidden affine family");
  family.push({n,rank:p.linearRank,hidden:p.hidden,residual:p.residualDimension,work:p.work,negativeWork:bad.work})}
 const f=[{c:0,l:[[0,1]],q:[]},{c:0,l:[[1,1]],q:[[0,2,1]]},{c:-1,l:[],q:[[1,2,1],[2,2,1]]}];
 const a=rowSpanAcquire(3,f,{...caps,coarse:0,width:0},P,K,Q);ck(a.status==="WITNESS"&&a.linearRank===2&&a.rounds===3,"iterated linearization");
 for(const key of ["work","cells"])ck(rowSpanAcquire(1,f.slice(0,1),{...caps,[key]:0},P,K,Q).status==="UNKNOWN","budget");
 return {cases,points,yes,no,refused,family,iteratedRounds:a.rounds}
}
function replayContradiction(n,input,trace,caps={}){
 const mod=x=>(x%3+3)%3,limit=caps.work??5e7,mem=caps.cells??5e6;let work=0,cells=0;
 const stop={},reject={};const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k},reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k},ck=b=>{if(!b)throw reject};
 const done=status=>({status,work,cells});
 try{
  ck(Number.isSafeInteger(n)&&n>=0&&Number.isSafeInteger(n*n+n+1)&&Array.isArray(input)&&Array.isArray(trace)&&trace.length<=n+1);
  // Independent sparse term representation: sorted coordinate strings,
  // no row-echelon or original producer invoked.
  const add=(M,key,a)=>{pay(1+key.length);const b=mod((M.get(key)??0)+mod(a));if(b){if(!M.has(key))reserve(1+key.length);M.set(key,b)}else M.delete(key)};
  let d=n,F=[];for(const f of input){pay(1);ck(Number.isSafeInteger(f.c)&&Array.isArray(f.l)&&Array.isArray(f.q));const A=new Map();add(A,"",f.c);
   for(const [i,a] of f.l){ck(Number.isInteger(i)&&i>=0&&i<d&&Number.isSafeInteger(a));add(A,String(i),a)}
   for(const [i,j,a] of f.q){ck(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&i<=j&&j<d&&Number.isSafeInteger(a));add(A,i+","+j,a)}
   F.push(A)}
  function combination(coeff){ck(Array.isArray(coeff)&&coeff.length>0&&coeff.length<=F.length);const A=new Map(),seen=new Set();for(const item of coeff){pay(1);ck(Array.isArray(item)&&item.length===2);const [i,a]=item;ck(Number.isInteger(i)&&i>=0&&i<F.length&&!seen.has(i)&&(a===1||a===2));seen.add(i);for(const [key,b] of F[i])add(A,key,a*b)}return A}
  for(let k=0;k<trace.length;k++){pay(1);const step=trace[k];ck(step&&typeof step==="object");
   if(step.kind==="contradiction"){ck(k===trace.length-1);const A=combination(step.coeff);ck(A.size===1&&Boolean(A.get("")));return done("VERIFIED_EMPTY")}
   ck(step.kind==="affine"&&Array.isArray(step.pivots)&&step.pivots.length>0&&step.pivots.length<=d);
   const rows=new Map(),free=[];for(const r of step.pivots){pay(1);const i=r.pivot;ck(Number.isInteger(i)&&i>=0&&i<d&&!rows.has(i));const A=combination(r.coeff);ck(A.get(String(i))===1);
    for(const key of A.keys()){pay(1+key.length);ck(!key.includes(",")&&(key===""||Number(key)>=i))}rows.set(i,A)}
   const forms=Array(d);reserve(d);
   for(let i=0;i<d;i++){pay(1);if(!rows.has(i)){forms[i]=new Map([[String(free.length),1]]);reserve(2);free.push(i)}}
   for(let i=d-1;i>=0;i--){pay(1);if(forms[i])continue;const M=new Map();for(const [key,a] of rows.get(i)){pay(1);if(key===String(i))continue;if(key==="")add(M,"",-a);else for(const [v,b] of forms[Number(key)])add(M,v,-a*b)}forms[i]=M}
   const next=[];for(const row of F){const A=new Map();for(const [key,a] of row){pay(1+key.length);if(key===""){add(A,"",a);continue}
     const parts=key.split(",").map(Number);if(parts.length===1){for(const [u,b] of forms[parts[0]])add(A,u,a*b);continue}
     for(const [u,b] of forms[parts[0]])for(const [v,c] of forms[parts[1]]){pay(1);const key=u===""?v:v===""?u:[Number(u),Number(v)].sort((x,y)=>x-y).join(",");add(A,key,a*b*c)}}
    if(A.size)next.push(A)}F=next;d=free.length
  }
  return done("INVALID")
 }catch(e){if(e===stop)return done("UNKNOWN");if(e===reject)return done("INVALID");throw e}
}

function certificateCampaign(P,K,Q,R){
 const ck=(b,s)=>{if(!b)throw Error(s)},caps={work:2e8,cells:2e7,coarse:0,width:0,certificate:true};let verified=0,invalid=0,steps=0,work=0;
 const fs=[
 {n:2,F:[{c:0,l:[],q:[[0,1,1]]},{c:1,l:[],q:[[0,1,1]]}]},
 {n:2,F:[{c:0,l:[[0,1]],q:[]},{c:1,l:[],q:[[0,1,1]]}]},
 {n:3,F:[{c:0,l:[[0,1]],q:[]},{c:0,l:[[1,1]],q:[[0,2,1]]},{c:1,l:[],q:[[1,2,1]]}]}
 ];
 for(let n of [8,16,32,64]){const q=Array.from({length:n},(_,i)=>[i,i,1]),F=[{c:-1,l:[],q}];for(let i=1;i<n;i++)F.push({c:-1,l:[[i,1]],q});F.push({c:0,l:[],q});fs.push({n,F})}
 for(const {n,F} of fs){const q=R.rowSpanAcquire(n,F,caps,P,K,Q);ck(q.status==="EMPTY"&&q.certificate,"certificate generation");const a=R.replayContradiction(n,F,q.certificate,caps);ck(a.status==="VERIFIED_EMPTY","replay");verified++;steps+=q.certificate.length;work+=a.work;
  const bad=JSON.parse(JSON.stringify(q.certificate));bad.at(-1).coeff[0][0]=1e9;ck(R.replayContradiction(n,F,bad,caps).status==="INVALID","bad origin");invalid++;
  ck(R.replayContradiction(n,F,q.certificate.slice(0,-1),caps).status==="INVALID","missing terminal");invalid++;
  ck(R.replayContradiction(n,F,q.certificate,{...caps,work:0}).status==="UNKNOWN","validator budget");
 }
 // Reject a syntactically valid but mathematically unjustified linear pivot.
 const a=R.rowSpanAcquire(3,fs[2].F,caps,P,K,Q),bad=JSON.parse(JSON.stringify(a.certificate));bad[0].pivots[0].coeff=[[1,1]];
 ck(R.replayContradiction(3,fs[2].F,bad,caps).status==="INVALID","nonlinear pivot");invalid++;
 return {verified,invalid,steps,work}
}
module.exports={rowSpanAcquire,campaign,replayContradiction,certificateCampaign};
if(require.main===module)console.log(JSON.stringify((()=>{const P=require('./check_pnp_projective_column_witness_20261208.js'),K=require('./check_pnp_f3_functional_motif_20261208.js'),Q=require('./check_pnp_simultaneous_quadratic_fibre_20261208.js');return {rowSpan:campaign(P,K,Q),certificates:certificateCampaign(P,K,Q,module.exports)}})(),null,2));
