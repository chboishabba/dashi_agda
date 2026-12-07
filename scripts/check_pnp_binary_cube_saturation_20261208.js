'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Six distinct sign columns cover a rank-three ternary cube.
function cubeAcquire(m,rows,caps,P,K){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)};
 ck(Number.isSafeInteger(m)&&m>=0&&['work','cells','width'].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0)&&(caps.goal??"witness")==="witness","parameters");
 let work=0,cells=0,blocks=0,projectiveRounds=0;
 const pay=n=>{if(!Number.isSafeInteger(n)||n<0||n>caps.work-work)throw stop;work+=n};
 const reserve=n=>{if(!Number.isSafeInteger(n)||n<0||n>caps.cells-cells)throw stop;cells+=n};
 const done=(status,extra={})=>({status,work,cells,blocks,projectiveRounds,...extra});
 const absorb=q=>{ck(q.work>=0&&q.work<=caps.work-work&&q.cells>=0&&q.cells<=caps.cells-cells,"delegate accounting");pay(q.work);reserve(q.cells);blocks+=q.blocks??0;projectiveRounds+=q.projectiveRounds??0;return q};
 const remaining=()=>({...caps,work:caps.work-work,cells:caps.cells-cells,goal:"witness"});
 try{
  const r=rows.length;pay(1+m+r*(m+1));reserve(m+r*(m+1));
  const cols=Array.from({length:m},()=>Array(r).fill(0));
  rows.forEach((row,i)=>{let last=-1;for(let [j,a] of row){pay(1);ck(Number.isSafeInteger(j)&&j>last&&j<m&&(a===1||a===2),"row");last=j;cols[j][i]=a}});
  const norm=v=>{pay(1+3*r);const s=v.find(x=>x!==0)??0;return s?{key:v.map(x=>mod(s*x)).join(""),s}:null};
  const by=new Map(),reps=[];
  for(let j=0;j<m;j++){let v=norm(cols[j]);if(v&&!by.has(v.key)){reserve(1+r);by.set(v.key,{j,s:v.s});reps.push(j)}}
  // Canonical projective lookup, with original signed orientation retained.
  const sum=(a,b,s,t)=>{pay(1+r);return a.map((v,i)=>mod(s*v+t*b[i]))};
  const lookup=v=>{let n=norm(v);return n?by.get(n.key)?.j:undefined};
  let ids=null;
  outer:for(let a=0;a<reps.length;a++)for(let b=a+1;b<reps.length;b++){
   let i=reps[a],j=reps[b];
   for(let sj of [1,2]){
    let ij=lookup(sum(cols[i],cols[j],1,sj));if(ij===undefined)continue;
    for(let c=b+1;c<reps.length;c++)for(let sk of [1,2]){
     pay(1);let k=reps[c],ik=lookup(sum(cols[i],cols[k],1,sk)),jk=lookup(sum(cols[j],cols[k],sj,sk));
     if(ik===undefined||jk===undefined)continue;
     let q=[i,j,k,ij,ik,jk];if(new Set(q).size!==6)continue;
     // Six distinct directions in F3 force rank >=3 (a plane has four).
     // All consistent signed sums are in the span of the first three.
     ids=q;break outer;
    }
   }
  }
  if(!ids){
   let childBlocks=0,childRounds=0;
   const q=absorb(P.projectiveAcquire(m,rows,remaining(),(n,R,c)=>{
    if(n<m){let t=cubeAcquire(n,R,c,P,K);childBlocks+=t.blocks;childRounds+=t.projectiveRounds;return t}
    return K.hyperfabricAcquire(n,R,c)
   }));
   blocks+=childBlocks;projectiveRounds+=childRounds+Number(q.singletons<m);
   return done(q.status,q.status==="WITNESS"?{word:q.word}:{});
  }
  blocks++;
  const [i,j,k]=ids,keep=Array.from({length:m},(_,u)=>u).filter(u=>!ids.includes(u)),n=keep.length;
  // First three columns form a basis of the six-column motif.
  const order=[i,j,k,...keep];pay(1+r*(n+4));reserve(r*(n+4)+n);
  const A=Array.from({length:r},(_,u)=>order.map(v=>cols[v][u]));
  for(let p=0;p<3;p++){let t=p;while(t<r&&!A[t][p]){pay(1);t++}pay(1);ck(t<r,"independent motif");[A[p],A[t]]=[A[t],A[p]];const s=A[p][p];pay(n+4);A[p]=A[p].map(v=>mod(s*v));
   for(let u=0;u<r;u++)if(u!==p){pay(1);let s=A[u][p];if(s){pay(n+4);A[u]=A[u].map((v,l)=>mod(v-s*A[p][l]))}}
  }
  const residual=[];for(let u=3;u<r;u++){pay(n+4);const row=[];for(let l=0;l<n;l++)if(A[u][l+3])row.push([l,A[u][l+3]]);if(row.length){reserve(row.length);residual.push(row)}}
  let z=Array(n).fill(1);reserve(n+m);
  if(residual.length){let q=absorb(cubeAcquire(n,residual,remaining(),P,K));if(q.status!=="WITNESS")return done(q.status);z=q.word}
  const word=Array(m).fill(1);keep.forEach((id,l)=>word[id]=z[l]);
  const target=Array(r).fill(0);reserve(r);pay(1+r*(n+1));for(let u=0;u<r;u++)for(let l=0;l<n;l++)target[u]=mod(target[u]-cols[keep[l]][u]*z[l]);
  // Exact constant-size section of the ACTUAL six columns, including scales.
  let found=false;
  for(let b=0;b<64;b++){pay(1+7*r);let s=ids.map((_,l)=>1+((b>>l)&1));if(target.every((v,u)=>mod(ids.reduce((a,id,l)=>a+cols[id][u]*s[l],0))===v)){ids.forEach((id,l)=>word[id]=s[l]);found=true;break}}
  ck(found,"total cube section");
  for(let row of rows){pay(1+row.length);ck(mod(row.reduce((s,[id,a])=>s+a*word[id],0))===0,"original replay")}
  return done("WITNESS",{word});
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}

// Original signed-CNF adapter: do not duplicate source conversion or final replay.
function cubeSource(S,caps,P,K){
 return P.projectiveSource(S,caps,{...K,hyperfabricAcquire:(n,R,c)=>cubeAcquire(n,R,c,P,K)})
}

function campaign(P,K){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:10000000,cells:1000000,width:10,goal:"witness"};
 let seed=369106,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,blocks=0,cnfs=0;
 const rows=H=>H.map(a=>a.flatMap((v,i)=>v?[[i,v]]:[]));
 const fixture=[[1,0,0,1,1,0],[0,1,0,1,0,1],[0,0,1,0,1,1]];
 for(let m=0;m<=10;m++)for(let t=0;t<35;t++){
  let H=Array.from({length:rnd(6)},()=>Array.from({length:m},()=>rnd(3))),yes=false;
  for(let b=0;b<2**m;b++){points++;if(H.every(a=>mod(a.reduce((s,v,j)=>s+v*(1+((b>>j)&1)),0))===0))yes=true}
  let q=cubeAcquire(m,rows(H),caps,P,K);ck(q.status===(yes?"WITNESS":"EMPTY"),"exact code decision");blocks+=q.blocks;cases++;
 }
 // Use the original §105 Boolean adapter; the callback is the new recursive receiver.
 const C=Array.from({length:8},(_,i)=>[1,2,3].map((a,j)=>(i>>j&1)?-a:a));
 for(let mask=0;mask<256;mask++){let F=C.filter((_,i)=>mask>>i&1),S=K.compile(3,F),yes=false;for(let b=0;b<8;b++)if(K.originalWitness(S,[b&1,b>>1&1,b>>2&1]))yes=true;let q=cubeSource(S,caps,P,K);ck(q.status===(yes?"WITNESS":"EMPTY"),"original CNF");cnfs++}
 let family=[];
 for(let t of [1,2,4,8,16]){
  // Disjoint rank-three cubes coupled by an invertible dense row shear.
  // No two original columns proportional; the whole source has rank 3t.
  let r=3*t,m=6*t,H=Array.from({length:r},(_,i)=>Array.from({length:m},(_,j)=>Math.floor(i/3)===Math.floor(j/6)?fixture[i%3][j%6]:0));
  for(let i=1;i<r;i++)H[i]=H[i].map((v,j)=>mod(v+H[i-1][j]));
  let q=cubeAcquire(m,rows(H),{...caps,width:0},P,K);
  let old=P.projectiveAcquire(m,rows(H),{...caps,width:0},K.hyperfabricAcquire);
  ck(old.status==="UNKNOWN"&&q.status==="WITNESS"&&q.blocks===t,"coupled distinct cube");
  family.push({t,m,blocks:q.blocks,work:q.work,cells:q.cells,old:old.status})
 }
 // Rediscovery: after the repeated e1 directions disappear, e2 and e1+e2 coalesce.
 let R=rows([[1,1,0,1,0],[0,0,1,1,0],[0,0,0,0,1]]);
 let q=cubeAcquire(5,R,caps,P,K);ck(q.status==="EMPTY","repeated quotient with contradictory singleton");
 let R2=rows([[1,1,0,1],[0,0,1,1]]);
 let t2=cubeAcquire(4,R2,{...caps,width:0},P,K);
 ck(t2.status==="WITNESS"&&t2.projectiveRounds===2,"positive repeated quotient rediscovery");
 for(let mask=0;mask<64;mask++){
  let H=fixture.map(a=>a.map((v,i)=>mod(v*(1+((mask>>i)&1)))));
  let t=cubeAcquire(6,rows(H),{...caps,width:0},P,K);
  ck(t.status==="WITNESS"&&t.blocks===1,"sign orientation invariance");
 }
 for(let k of ["work","cells"])ck(cubeAcquire(6,rows(fixture),{...caps,[k]:0},P,K).status==="UNKNOWN","cap");
 return {cases,points,cnfs,blocks,signOrientations:64,rediscoveryRounds:t2.projectiveRounds,family};
}
module.exports={cubeAcquire,cubeSource,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js')),null,2));
