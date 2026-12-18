#!/usr/bin/env node
"use strict";
// Exact integer differential tests; not Agda kernel acceptance.
function main(log) {
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  let seed=0x45d9f3b;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const z=0n, one=1n;
  const matrix=(n,m)=>Array.from({length:n},()=>Array.from({length:m},()=>BigInt(rnd(13)-6)));
  const eq=(a,b)=>a.length===b.length&&a.every((r,i)=>r.length===b[i].length&&r.every((x,j)=>x===b[i][j]));
  const dense=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s+x*b[k][j],z)));
  const add=(a,b,sign=one)=>a.map((r,i)=>r.map((x,j)=>x+sign*b[i][j]));
  let mult=0,adds=0;
  const plus=(a,b,s=one)=>{adds+=a.length*a.length;return add(a,b,s)};
  const strassen=(a,b)=>{
    let n=a.length;if(n===1){mult++;return [[a[0][0]*b[0][0]]]}
    const h=n/2,split=x=>[x.slice(0,h).map(r=>r.slice(0,h)),x.slice(0,h).map(r=>r.slice(h)),x.slice(h).map(r=>r.slice(0,h)),x.slice(h).map(r=>r.slice(h))];
    const [A,B,C,D]=split(a),[E,F,G,H]=split(b);
    const p=strassen(plus(A,D),plus(E,H)),q=strassen(plus(C,D),E),r=strassen(A,plus(F,H,-one)),s=strassen(D,plus(G,E,-one)),t=strassen(plus(A,B),H),u=strassen(plus(C,A,-one),plus(E,F)),v=strassen(plus(B,D,-one),plus(G,H));
    const X=plus(plus(plus(p,s),t,-one),v),Y=plus(r,t),Z=plus(q,s),W=plus(plus(plus(p,q,-one),r),u);
    return X.map((r,i)=>r.concat(Y[i])).concat(Z.map((r,i)=>r.concat(W[i])));
  };
  const report={strassen:0,matching:0,weighted:0,lp:0,distinctSAT:0,negativeControls:0};
  for(let k=0;k<=5;k++){let n=2**k;for(let t=0;t<12;t++){let a=matrix(n,n),b=matrix(n,n);mult=adds=0;assert(eq(strassen(a,b),dense(a,b)),"strassen");assert(mult===7**k,"multiplication count");let expected=0;for(let j=0;j<k;j++)expected+=18*7**j*4**(k-j-1);assert(adds===expected,"addition count");report.strassen++}}
  function channels(a) {
    const n=a.length,memo=new Map();
    function rec(mask){if(mask===0)return [one,z];if(memo.has(mask))return memo.get(mask);let row=n-mask.toString(2).replace(/0/g,"").length;let p=z,q=z,position=0;
      for(let c=0;c<n;c++)if(mask&(1<<c)){let [e,o]=rec(mask^(1<<c));if(position++%2)[e,o]=[o,e];p+=a[row][c]*e;q+=a[row][c]*o}
      const out=[p,q];memo.set(mask,out);return out}
    return rec((1<<n)-1);
  }
  function reference(a){const n=a.length;let p=z,q=z;function walk(xs,used,product,odd){if(xs.length===n){if(odd)q+=product;else p+=product;return}for(let c=0;c<n;c++)if(!(used&(1<<c))){const flips=xs.filter(x=>x>c).length%2;walk(xs.concat(c),used|(1<<c),product*a[xs.length][c],odd^flips)}}walk([],0,one,0);return [p,q]}
  for(let n=0;n<=8;n++)for(let i=0;i<16;i++){let a=matrix(n,n),[p,q]=channels(a),[r,s]=reference(a);assert(p===r&&q===s,"matching parity");report.matching++}
  for(let i=0;i<256;i++){const n=5,es=Array.from({length:9},()=>{let u=rnd(n),v=(u+1+rnd(n-1))%n;return [u,v,rnd(2),BigInt(rnd(13)-6)]});for(let mask=0;mask<1<<n;mask++){let orig=z,offset=z,cut=z;for(const [u,v,s,w] of es){const d=((mask>>u)^(mask>>v))&1;if(d===s)orig+=w;if(!s)offset+=w;if(d)cut+=s?w:-w;}assert(orig===offset+cut,"weighted score");report.weighted++}}
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],z);
  for(let m=0;m<=7;m++)for(let n=0;n<=7;n++)for(let t=0;t<12;t++){const a=matrix(m,n),x=Array.from({length:n},()=>BigInt(rnd(8))),y=Array.from({length:m},()=>BigInt(rnd(8))),sl=Array.from({length:m},()=>BigInt(rnd(8))),sr=Array.from({length:n},()=>BigInt(rnd(8)));
    const ax=a.map(r=>dot(r,x)),aty=Array.from({length:n},(_,j)=>a.reduce((s,r,i)=>s+r[j]*y[i],z)),b=ax.map((v,i)=>v+sl[i]),c=aty.map((v,i)=>v-sr[i]),gap=dot(b,y)-dot(c,x);assert(gap===dot(y,sl)+dot(x,sr)&&gap>=z,"LP dual gap");report.lp++}
  const ids=[0n,7n,10n**30n,10n**30n+1n,42n];
  function sat(cnf,vars){for(let mask=0;mask<2**vars.length;mask++){const env=new Map();vars.forEach((v,i)=>{if(!env.has(v))env.set(v,!!(mask&(1<<i)))});if(cnf.every(c=>c.some(([v,s])=>env.get(v)===s)))return true}return false}
  for(let t=0;t<1024;t++){const cnf=Array.from({length:rnd(5)},()=>Array.from({length:rnd(4)},()=>[ids[rnd(ids.length)],!!rnd(2)]));const occ=cnf.flat().map(x=>x[0]),ds=[...new Set(occ)];assert(sat(cnf,ds)===sat(cnf,occ),"distinct SAT");report.distinctSAT++}
  const all=[[one,one],[one,one]];let [p,q]=channels(all);assert(p+q===2n&&p-q===z,"permanent determinant separation");report.negativeControls++;
  assert(1n+(-1n)===0n&&1n-(-1n)===2n,"signed negative weight distinction");report.negativeControls++;
  assert(sat([[[ids[2],true]],[[ids[2],false]]],[ids[2]])===false,"repeated label conflict");report.negativeControls++;
  assert(sat([[[ids[2],true]]],[ids[2]])===true,"large variable ID");report.negativeControls++;
  log(JSON.stringify(report));
}
main(console.log);
