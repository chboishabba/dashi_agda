'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Exact projective column witness contraction.
function projectiveAcquire(m,rows,caps,receiver){
 const mod=x=>(x%3+3)%3, stop={}, ck=(b,s)=>{if(!b)throw Error(s)};
 ck(Number.isSafeInteger(m)&&m>=0&&['work','cells','width'].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0),"parameters");
 ck((caps.goal??"witness")==="witness","witness-only contraction");
 let work=0,cells=0,groups=0,singletons=0,pivots=0;
 const pay=n=>{if(!Number.isSafeInteger(n)||n<0||n>caps.work-work)throw stop;work+=n};
 const reserve=n=>{if(!Number.isSafeInteger(n)||n<0||n>caps.cells-cells)throw stop;cells+=n};
 const done=(status,extra={})=>({status,work,cells,groups,singletons,pivots,...extra});
 try{
  pay(1+m+rows.length);reserve(m);
  const columns=Array.from({length:m},()=>[]);
  rows.forEach((row,r)=>{let last=-1;for(const [j,a] of row){pay(1);reserve(1);ck(Number.isSafeInteger(j)&&j>last&&j<m&&(a===1||a===2),"sparse row");last=j;columns[j].push([r,a])}});
  const gs=[],byKey=new Map(),word=Array(m).fill(1);reserve(m);
  for(let j=0;j<m;j++){let c=columns[j];pay(1+c.length);if(!c.length)continue;
   const s=c[0][1],v=c.map(([r,a])=>[r,mod(a*s)]),key=v.map(([r,a])=>r+":"+a).join(",");pay(1+key.length);reserve(1+key.length);
   let g=byKey.get(key);if(!g){g={v,occ:[]};byKey.set(key,g);gs.push(g)}g.occ.push([j,s]);
  }
  // Only the canonical group columns are materialized, never the original dense chart.
  const free=gs.filter(g=>g.occ.length>=2),restricted=gs.filter(g=>g.occ.length===1),all=[...free,...restricted];groups=all.length;singletons=restricted.length;
  const f=free.length,n=groups,r=rows.length;pay(1+r*(n+1));reserve(r*(n+1));
  const A=Array.from({length:r},()=>Array(n).fill(0));
  all.forEach((g,j)=>g.v.forEach(([i,a])=>{pay(1);A[i][j]=a}));
  const pivot=[];
  for(let j=0,p=0;j<f&&p<r;j++){
   let k=p;while(k<r&&!A[k][j]){pay(1);k++}pay(1);if(k===r)continue;
   [A[p],A[k]]=[A[k],A[p]];const s=A[p][j];
   pay(n+1);A[p]=A[p].map(x=>mod(s*x));
   for(let i=p+1;i<r;i++){pay(1);const a=A[i][j];if(a){pay(n+1);A[i]=A[i].map((x,l)=>mod(x-a*A[p][l]))}}
   pivot.push(j);p++;
  }
  pivots=pivot.length;const residual=[];
  for(let i=pivots;i<r;i++){pay(n+1);ck(A[i].slice(0,f).every(a=>a===0),"free eliminated");const row=[];for(let j=f;j<n;j++)if(A[i][j])row.push([j-f,A[i][j]]);if(row.length){reserve(row.length);residual.push(row)}}
  let z=Array(n).fill(0);reserve(n);pay(n+1);
  if(residual.length){const q=receiver(singletons,residual,{...caps,goal:"witness",work:caps.work-work,cells:caps.cells-cells});ck(Number.isSafeInteger(q.work)&&q.work>=0&&q.work<=caps.work-work&&Number.isSafeInteger(q.cells)&&q.cells>=0&&q.cells<=caps.cells-cells,"delegate accounting");pay(q.work);reserve(q.cells);
   if(q.status!=="WITNESS"){ck(q.status==="EMPTY"||q.status==="UNKNOWN","delegate status");return done(q.status)}
   ck(q.word.length===singletons&&q.word.every(a=>a===1||a===2),"delegate witness");for(let j=f;j<n;j++)z[j]=q.word[j-f];
  }else for(let j=f;j<n;j++)z[j]=1;
  for(let i=pivots-1;i>=0;i--){const j=pivot[i];pay(n+1);let t=0;for(let l=j+1;l<n;l++)t=mod(t+A[i][l]*z[l]);z[j]=mod(-t)}
  for(let j=0;j<n;j++){const occ=all[j].occ,k=occ.length;pay(k+1);
   if(k===1){word[occ[0][0]]=mod(z[j]*occ[0][1]);continue}
   // Reopen using k-2 positive signs and the exact two-sign section.
   for(let i=0;i<k-2;i++)word[occ[i][0]]=occ[i][1];
   const t=mod(z[j]-(k-2)%3),pair=t===0?[1,2]:t===1?[2,2]:[1,1];
   for(let i=0;i<2;i++){const [id,s]=occ[k-2+i];word[id]=mod(s*pair[i])}
  }
  for(const row of rows){pay(1+row.length);ck(mod(row.reduce((t,[j,a])=>mod(t+a*word[j]),0))===0,"original row replay")}
  ck(word.every(a=>a===1||a===2),"original support");
  return done("WITNESS",{word});
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}

function projectiveSource(S,caps,K){
 let rows=[],work=0,cells=0;
 const charge=(w,c)=>{if(w>caps.work-work||c>caps.cells-cells)return false;work+=w;cells+=c;return true};
 const unknown=()=>({status:"UNKNOWN",work,cells});
 if(!charge(1+S.variables+S.rows.length,S.rows.length))return unknown();
 for(const row of S.rows){if(!charge(2+row.terms.length,1+row.terms.length))return unknown();let a=row.terms.map(t=>t.slice()),h=((-row.target-a.reduce((s,[,v])=>s+v,0))%3+3)%3;if(h)a.push([S.variables,h]);rows.push(a)}
 const q=projectiveAcquire(S.variables+1,rows,{...caps,work:caps.work-work,cells:caps.cells-cells},K.hyperfabricAcquire);q.work+=work;q.cells+=cells;if(q.status!=="WITNESS")return q;
 const replay=1+S.variables+S.gates.length*12+S.source.reduce((s,a)=>s+1+a.length,0)+S.rows.reduce((s,a)=>s+1+a.terms.length,0);
 if(replay>caps.work-q.work)return {...q,status:"UNKNOWN",word:undefined};q.work+=replay;
 const x=K.codeReopen(S,q.word),bits=x.slice(0,S.n);if(!K.originalWitness(S,bits)||!K.lift(S,bits).every((v,i)=>v===x[i]))throw Error("original source replay");return {...q,model:bits}
}

function campaign(K){
 const ck=(b,s)=>{if(!b)throw Error(s)},caps={work:2e7,cells:2e6,width:10,goal:"witness"},mod=x=>(x%3+3)%3;
 let seed=369105,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,cnfs=0;
 for(let m=0;m<=9;m++)for(let t=0;t<45;t++){
  const H=Array.from({length:rnd(7)},()=>Array.from({length:m},()=>rnd(3))),R=H.map(a=>a.flatMap((v,i)=>v?[[i,v]]:[]));let found=false;
  for(let b=0;b<2**m;b++){points++;let x=Array.from({length:m},(_,i)=>1+(b>>i&1));if(H.every(a=>mod(a.reduce((s,v,j)=>s+v*x[j],0))===0))found=true}
  let q=projectiveAcquire(m,R,caps,K.hyperfabricAcquire);ck(q.status===(found?"WITNESS":"EMPTY"),"random exact");cases++;
 }
 const C=Array.from({length:8},(_,i)=>[1,2,3].map((a,j)=>(i>>j&1)?-a:a));
 for(let mask=0;mask<256;mask++){let F=C.filter((_,i)=>mask>>i&1),S=K.compile(3,F),found=false;for(let b=0;b<8;b++)if(K.originalWitness(S,[b&1,b>>1&1,b>>2&1]))found=true;let q=projectiveSource(S,caps,K);ck(q.status===(found?"WITNESS":"EMPTY"),"actual CNF");cnfs++}
 let family=[];
 for(let k of [2,4,8,16,32,64,128,256]){
  // Full-rank canonical columns, each with k identical/projectively opposite copies.
  const r=8,m=r*k,R=Array.from({length:r},(_,i)=>Array.from({length:m},(_,j)=>[j,mod((j%r>=i?1:0)*(j%2?2:1))]).filter(a=>a[1]));
  let q=projectiveAcquire(m,R,caps,K.hyperfabricAcquire);ck(q.status==="WITNESS"&&q.singletons===0&&q.pivots===r,"dense repeated columns");family.push({k,m,groups:q.groups,pivots:q.pivots,work:q.work,cells:q.cells});
 }
 for(const cap of ["work","cells"]){const q=projectiveAcquire(2,[[[0,1],[1,1]]],{...caps,[cap]:0},K.hyperfabricAcquire);ck(q.status==="UNKNOWN","budget refusal")}
 for(let cap of [0,1,10]){const q=projectiveSource(K.compile(3,[[1,2,3]]),{...caps,work:cap,cells:cap},K);ck(q.status==="UNKNOWN"&&q.work<=cap&&q.cells<=cap,"source admission")}
 return {cases,points,cnfs,family};
}
module.exports={projectiveAcquire,projectiveSource,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_f3_functional_motif_20261208.js')),null,2));
