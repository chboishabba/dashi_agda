'use strict';
// Johl Brown / DASHI, agent-assisted cross-domain construction. Classical
// CAT(0) quadrilateral inequality via CSLib Frontier Vincent Liew 39bf4f39;
// price completion Anthropic/Christian Reitwiessner; Vrana–Zuiddam
// arXiv:2611.34664 (noncrossing positive theorem); Schoenberg DOI
// 10.1090/S0002-9947-1938-1501980-0, classical negative type; Walsh Fourier.
// Integer controls, not spectral-point existence or native kernel proof.
function campaign(){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const chi=(a,x)=>1-2*parity(a&x);
 function table(w){return w.map((_,x)=>w.reduce((s,v,a)=>s+v*parity(a&x),0))}
 function four(d,a,b,c,e){return d[a^b]**2+d[b^c]**2+d[c^e]**2+d[e^a]**2-d[a^c]**2-d[b^e]**2}
 function coeff(w){let W=w.reduce((a,b)=>a+b,0);return w.map((v,k)=>(k===0?W*W:-2*W*v)+w.reduce((s,u,a)=>s+u*w[a^k],0))}
 let fourCases=0,coeffChecks=0,embeddingChecks=0,quadChecks=0,hilbertCases=0,nonHilbertCases=0;
 for(let i=0;i<4**7;i++){
  let z=i,ws=Array.from({length:7},()=>{let a=z%4;z=Math.floor(z/4);return a});
  const [a,b,c,...s]=ws;
  const d=(u,v)=>u===v?0:s[u]+s[v]+a*Number(Boolean((u^v)&1))+b*Number(Boolean((u^v)&2))+c*parity(u^v);
  const D=d(0,1)**2+d(1,3)**2+d(3,2)**2+d(2,0)**2-d(0,3)**2-d(1,2)**2;
  const S=s.reduce((u,v)=>u+v,0),Q=(s[0]-s[3])**2+(s[1]-s[2])**2+2*(s[0]+s[3])*(s[1]+s[2]);
  ck(D===4*(c*(a+b)+c*c-a*b)+4*c*S+Q,'four cell decomposition');fourCases++;
 }
 let seed=68001;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const candidates=[];
 for(let n=1;n<=6;n++)for(let t=0;t<30;t++){let N=2**n,w=Array.from({length:N},(_,i)=>i?rnd(5):0);candidates.push(w);candidates.push(w.map((v,i)=>i?v+N:0))}
 for(let a=0;a<=7;a++)for(let b=0;b<=7;b++)for(let c=0;c<=7;c++)candidates.push([0,a,b,c]);
 const example=[0,1,1,1,1,1,1,0];candidates.push(example);
 for(const w of candidates){
  const N=w.length,d=table(w),C=coeff(w);
  for(let k=0;k<N;k++){
   const raw=d.reduce((s,v,x)=>s+v*v*chi(k,x),0);
   ck(4*raw===N*C[k],'Walsh coefficient');coeffChecks++;
  }
  const h=C.slice(1).every(x=>x<=0);
  if(h){
   hilbertCases++;
   for(let x=0;x<N;x++){
    ck(4*d[x]**2===C.reduce((s,v,k)=>s+(k?(-v)*(1-chi(k,x)):0),0),'exact squared embedding');embeddingChecks++;
   }
  }else nonHilbertCases++;
 }
 const d=table(example),C=coeff(example);let min=Infinity,minDistinct=Infinity;
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)for(let e=0;e<8;e++){
  let v=four(d,a,b,c,e);min=Math.min(min,v);
  if(new Set([a,b,c,e]).size===4)minDistinct=Math.min(minDistinct,v);
  ck(v>=0,'local quadrilateral example');quadChecks++;
 }
 ck(C[7]===6,'missing parity mode');
 return {fourCases,coeffChecks,embeddingChecks,hilbertCases,nonHilbertCases,quadChecks,example:{distances:d,scaledWalsh:C,minQuad:min,minDistinctQuad:minDistinct}};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign()));
