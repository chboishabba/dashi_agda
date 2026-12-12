'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Fixed-rank missing-set acquisition with original signed reopening.
function spanAcquire(m,rows,caps,P,K,C){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)};
 ck(Number.isSafeInteger(m)&&m>=0&&["work","cells","width"].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0)&&(caps.goal??"witness")==="witness","parameters");
 const lo=caps.spanMin??3,hi=caps.spanRank??5;ck(Number.isInteger(lo)&&Number.isInteger(hi)&&lo>=3&&lo<=hi&&hi<=5,"span limits");
 let work=0,cells=0,blocks=0,charts=0,ranks=[],lastHole=null;
 const pay=n=>{if(!Number.isSafeInteger(n)||n<0||n>caps.work-work)throw stop;work+=n};
 const reserve=n=>{if(!Number.isSafeInteger(n)||n<0||n>caps.cells-cells)throw stop;cells+=n};
 const remaining=()=>({...caps,work:caps.work-work,cells:caps.cells-cells,goal:"witness"});
 const done=(status,more={})=>({status,work,cells,blocks,charts,ranks,lastHole,...more});
 const absorb=q=>{pay(q.work);reserve(q.cells);blocks+=q.blocks??0;charts+=q.charts??0;ranks.push(...(q.ranks??[]));return q};
 try{
  const r=rows.length;pay(1+m+r*(m+1));reserve(m+r*(m+1));
  const cols=Array.from({length:m},()=>Array(r).fill(0));
  rows.forEach((row,i)=>{let last=-1;for(let [j,a] of row){pay(1);ck(Number.isSafeInteger(j)&&j>last&&j<m&&(a===1||a===2),"row");last=j;cols[j][i]=a}});
  const keys=cols.map(v=>{pay(1+r);reserve(1+r);return v.join("")});
  const reps=[],seen=new Set();
  for(let j=0;j<m;j++){pay(1+2*r);const s=cols[j].find(x=>x!==0);if(!s)continue;const key=cols[j].map(x=>mod(s*x)).join("");if(!seen.has(key)){reserve(1+r);seen.add(key);reps.push(j)}}
  function extend(B,j){pay(1+r);if(B.map.has(keys[j]))return null;
   const old=B.vectors,next=[],map=new Map();reserve(3*old.length*(2*r+1));
   for(let s=0;s<3;s++)for(const v of old){pay(1+2*r);const t=v.map((x,i)=>mod(x+s*cols[j][i]));map.set(t.join(""),next.length);next.push(t)}
   ck(map.size===next.length,"independent chart");return {ids:[...B.ids,j],vectors:next,map};
  }
  reserve(2*r+1);const zero=Array(r).fill(0),root={ids:[],vectors:[zero],map:new Map([[zero.join(""),0]])};
  function evaluate(B){
   const d=B.ids.length,N=3**d,ids=[],coord=[];charts++;let outside=0;
   for(let j=0;j<m;j++){pay(1+r);const t=B.map.get(keys[j]);if(t===undefined)outside++;else if(t!==0){reserve(2);ids.push(j);coord.push(t)}}
   if(outside&&ids.length<Math.ceil(Math.log2(N)))return null;
   reserve(N);let D=new Uint8Array(N).fill(1);D[0]=0;const hist=[];
   function shift(t,v,s){let out=0,p=1;for(let i=0;i<d;i++){out+=mod(t%3+s*(v%3))*p;t=Math.floor(t/3);v=Math.floor(v/3);p*=3}return out}
   for(let v of coord){pay(1+N*(4*d+5));reserve(2*N);const next=new Uint8Array(N),choice=new Uint8Array(N);
    for(let t=0;t<N;t++){let p=shift(t,v,-1),q=shift(t,v,1);next[t]=D[p]&D[q];choice[t]=!D[p]?1:!D[q]?2:0}
    hist.push(choice);D=next;
   }
   pay(N);let holes=D.reduce((a,b)=>a+b,0);lastHole={rank:d,columns:ids.length,holes};
   return holes&&outside?null:{B,ids,coord,hist,shift,holes,whole:outside===0,originMissing:D[0]===1};
  }
  let greedy=root,selected=null;
  for(let j of reps){let e=extend(greedy,j);if(!e)continue;greedy=e;if(e.ids.length>=lo){selected=evaluate(e);if(selected)break}if(e.ids.length===hi)break}
  function search(B,start,depth){
   if(B.ids.length===depth)return evaluate(B);
   for(let i=start;i<reps.length;i++){pay(1);if(reps.length-i<depth-B.ids.length)break;const e=extend(B,reps[i]);if(!e)continue;let q=search(e,i+1,depth);if(q)return q}return null
  }
  if(!selected&&caps.spanSearch===true)for(let d=lo;d<=greedy.ids.length&&!selected;d++)selected=search(root,0,d);
  if(!selected){const q=C.cubeAcquire(m,rows,remaining(),P,K);pay(q.work);reserve(q.cells);return done(q.status,q.status==="WITNESS"?{word:q.word}:{});}
  const {B,ids,coord,hist,shift,holes,whole,originMissing}=selected,d=B.ids.length;
  if(whole&&originMissing)return done("EMPTY",{wholeRank:d});
  if(!holes){blocks++;ranks.push(d)}
  pay(1+m);reserve(2*m);const used=new Set(ids),keep=Array.from({length:m},(_,i)=>i).filter(i=>!used.has(i)),n=keep.length;
  pay(1+r*(n+d+1));reserve(r*(n+d+1));const order=[...B.ids,...keep],A=Array.from({length:r},(_,i)=>order.map(j=>cols[j][i]));
  for(let p=0;p<d;p++){let t=p;while(t<r&&!A[t][p]){pay(1);t++}pay(1);ck(t<r,"basis pivot");[A[p],A[t]]=[A[t],A[p]];const s=A[p][p];pay(n+d+1);A[p]=A[p].map(v=>mod(s*v));for(let i=0;i<r;i++)if(i!==p){pay(1);const a=A[i][p];if(a){pay(n+d+1);A[i]=A[i].map((v,j)=>mod(v-a*A[p][j]))}}}
  const R=[];for(let i=d;i<r;i++){pay(n+d+1);let row=[];for(let j=0;j<n;j++)if(A[i][j+d])row.push([j,A[i][j+d]]);if(row.length){reserve(row.length);R.push(row)}}
  reserve(n);let y=Array(n).fill(1);
  if(R.length){let q=absorb(spanAcquire(n,R,remaining(),P,K,C));if(q.status!=="WITNESS")return done(q.status);y=q.word}
  reserve(m);const word=Array(m).fill(1);for(let j=0;j<n;j++)word[keep[j]]=y[j];
  let target=0,pow=1;for(let i=0;i<d;i++){let t=0;pay(n+1);for(let j=0;j<n;j++)t=mod(t-A[i][j+d]*y[j]);target+=pow*t;pow*=3}
  for(let j=ids.length-1;j>=0;j--){pay(1+2*d);const s=hist[j][target];ck(s===1||s===2,"section");word[ids[j]]=s;target=shift(target,coord[j],-s)}
  ck(target===0,"section origin");for(let row of rows){pay(1+row.length);ck(mod(row.reduce((s,[j,a])=>s+a*word[j],0))===0,"original replay")}
  return done("WITNESS",{word,...(whole?{wholeRank:d}:{})});
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN")}
}

function campaign(P,K,C){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:3e7,cells:4e6,width:10,goal:"witness"};
 const rows=H=>H.map(a=>a.flatMap((v,i)=>v?[[i,v]]:[]));
 const graph=n=>{let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);return Array.from({length:n-1},(_,i)=>edges.map(([u,v])=>mod(Number(i+1===u)-Number(i+1===v))))};
 let fixtures=[];
 for(let n of [4,5,6]){
  const H=graph(n),m=H[0].length,q=spanAcquire(m,rows(H),{...caps,width:0,spanMin:n-1,spanRank:n-1},P,K,C);
  if(n===4)ck(q.blocks===0&&q.lastHole.holes===1&&q.status==="EMPTY","K4 must not saturate");
  else ck(q.status==="WITNESS"&&q.ranks[0]===n-1,"complete graph saturation "+JSON.stringify(q));
  fixtures.push({n,m,status:q.status,rank:q.ranks,holes:q.lastHole?.holes,work:q.work})
 }
 let H=graph(4);H=H.map(r=>[...r,1]);let filled=spanAcquire(7,rows(H),{...caps,width:0},P,K,C);ck(filled.status==="WITNESS"&&filled.ranks[0]===3,"K4 hole filled");
 let seed=369107,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0;
 for(let m=0;m<=10;m++)for(let t=0;t<35;t++){
  const H=Array.from({length:rnd(7)},()=>Array.from({length:m},()=>rnd(3)));let yes=false;
  for(let b=0;b<2**m;b++){points++;if(H.every(a=>mod(a.reduce((s,v,j)=>s+v*(1+((b>>j)&1)),0))===0))yes=true}
  const q=spanAcquire(m,rows(H),caps,P,K,C);ck(q.status===(yes?"WITNESS":"EMPTY"),"exact random decision");cases++
 }
 let cnfs=0;const F=Array.from({length:8},(_,i)=>[1,2,3].map((a,j)=>(i>>j&1)?-a:a));
 for(let mask=0;mask<256;mask++){const A=F.filter((_,i)=>mask>>i&1),S=K.compile(3,A);let yes=false;for(let b=0;b<8;b++)if(K.originalWitness(S,[b&1,b>>1&1,b>>2&1]))yes=true;
  const q=P.projectiveSource(S,caps,{...K,hyperfabricAcquire:(n,R,c)=>spanAcquire(n,R,c,P,K,C)});ck(q.status===(yes?"WITNESS":"EMPTY"),"CNF replay");cnfs++}
 let family=[];
 for(let t of [1,2,4,8]){
  const G=graph(5),r=4*t,m=10*t,H=Array.from({length:r},(_,i)=>Array.from({length:m},(_,j)=>Math.floor(i/4)===Math.floor(j/10)?G[i%4][j%10]:0));
  for(let i=1;i<r;i++)H[i]=H[i].map((v,j)=>mod(v+H[i-1][j]));
  const q=spanAcquire(m,rows(H),{...caps,width:0,spanRank:4},P,K,C);
  ck(q.status==="WITNESS"&&q.blocks===t&&q.ranks.every(d=>d===4),"row-sheared K5");
  family.push({m,blocks:q.blocks,work:q.work,cells:q.cells})
 }
 const G=[[1,0,0,1,1,0],[0,1,0,1,0,1],[0,0,1,0,1,1]];
 const H2=[[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],...G.map(a=>[0,0,...a])];
 const q2=spanAcquire(8,rows(H2),{...caps,spanRank:3,spanSearch:true},P,K,C);
 ck(q2.status==="EMPTY"&&q2.blocks===1&&q2.charts>1,"non-greedy chart rediscovery");
 for(let k of ["work","cells"])ck(spanAcquire(10,rows(graph(5)),{...caps,[k]:0},P,K,C).status==="UNKNOWN","cap");
 return {cases,points,cnfs,fixtures,family,nonGreedy:{status:q2.status,charts:q2.charts,blocks:q2.blocks},filled:{status:filled.status,rank:filled.ranks,work:filled.work}};
}
module.exports={spanAcquire,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js'),require('./check_pnp_binary_cube_saturation_20261208.js')),null,2));
