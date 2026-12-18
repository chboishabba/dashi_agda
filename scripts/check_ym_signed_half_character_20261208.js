'use strict';
// JMD/DASHI integration of P.313/P.91, classical Walsh and affine duality.
// Exact integer finite parity law, not continuous Wilson integration.
const ck=(b,m)=>{if(!b)throw Error(m)};
function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
function add(M,k,v){const a=(M.get(k)||0n)+v;if(a)M.set(k,a);else M.delete(k)}
function mul(A,B){const C=new Map();for(const [a,u] of A)for(const [b,v] of B)add(C,a^b,u*v);return C}
function keep(A,B){return new Map([...A].filter(([x])=>!(x&~B)))}
function pairFactor(mask,b,k,diff,base,active){
 const r=mask&diff,sgn=parity(mask&base)===b?1n:-1n,K=BigInt(k);
 if(!r||parity(r)){
  const v=2n*(parity(r)?K:sgn===1n?K*K:1n);
  return active?{P:new Map(),row:0}:{P:new Map([[0,v]]),row:0}
 }
 if(!active)return {P:new Map([[0,2n]]),row:0};
 const c=K*K-1n;return {P:new Map([[0,c],[r,c*sgn]]),row:r}
}
function half(factors,bits,diff,base,E){
 let P=new Map([[0,1n]]),rows=[];
 for(let j=0;j<factors.length;j++){
  const [mask,b,k]=factors[j],f=pairFactor(mask,b,k,diff,base,bits>>j&1);
  // exterior orientation already fixed in base; remove its Walsh coordinate
  const p=new Map();for(const [r,v] of f.P)add(p,r&~E,v);
  P=mul(P,p);if(f.row)rows.push(f.row&~E)
 }
 return {P,rows}
}
// Original §38.1-2 affine rank/phase receiver. Avoid expanding full half
// polynomials for a fixed admitted label set. Exact integer mass in this fixture.
function rankHalf(factors,bits,diff,base,E){
 const piv=new Map();let mass=1n,bad=false;
 for(let j=0;j<factors.length;j++){
  const [m,b,k]=factors[j],K=BigInt(k),row=m&diff,active=bits>>j&1;
  let e=parity(m&base)^b;
  if(!row||parity(row)){if(active){bad=true;continue}mass*=2n*(parity(row)?K:e?1n:K*K);continue}
  if(!active){mass*=2n;continue}
  mass*=2n*(K*K-1n);let r=row&~E;
  while(r){const q=r.toString(2).length-1;if(!piv.has(q)){piv.set(q,[r,e]);break}const [u,v]=piv.get(q);r^=u;e^=v}
  if(!r&&e)bad=true;
 }
 if(bad)return ()=>0n;
 const den=1n<<BigInt(piv.size);ck(mass%den===0n,'fixture integer scale');mass/=den;
 return v=>{let e=0;while(v){const q=v.toString(2).length-1;if(!piv.has(q))return 0n;const [r,b]=piv.get(q);v^=r;e^=b}return e?-mass:mass}
}
function span(rows){const s=new Set([0]);for(const r of rows)for(const x of [...s])s.add(x^r);return s}
function markPoly(mark,diff,base,E){
 const M=new Map();for(const [m,c] of mark)if(parity(m&diff))add(M,m&diff&~E,2n*BigInt(c)*(parity(m&base)?-1n:1n));return M
}
function dot(A,B){let v=0n;for(const [k,a] of A)v+=a*(B.get(k)||0n);return v}
function at(P,x){let v=0n;for(const [m,c] of P)v+=parity(m&x)?-c:c;return v}
// Each half factor is represented with an overall factor 2 per original factor.
// Sum over active labels restores exactly twice the original paired factor weight.
function bruteHalf(factors,bits,x,y,diff){
 let v=1n;
 for(let j=0;j<factors.length;j++){
  const [m,b,k]=factors[j],K=BigInt(k),r=m&diff,fav=parity(m&x)===b,fy=parity(m&y)===b;
  const original=(fav?K:1n)*(fy?K:1n);
  if(r&&!parity(r))v*=bits>>j&1?2n*(original-1n):2n;
  else v*=bits>>j&1?0n:2n*original;
 }return v
}
function submasks(m){const v=[];for(let x=m;;x=(x-1)&m){v.push(x);if(!x)return v}}
function campaign(){
 const E=1,B=6,S=24,U=32,V=64,n=7,all=(1<<n)-1;
 let seed=36925;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const count={charts:0,labelPairs:0,positiveMass:0,obstructions:0,zeroSignedObstructions:0,coefficientChecks:0,rankPhaseChecks:0,bruteOrientations:0,unlabelledChecks:0};
 for(let t=0;t<72;t++){
  const diff=t<12?all:rnd(128),base=(rnd(128)&~diff)|(rnd(128)&diff&E),free=diff&~E;
  const bmask=B&diff,smask=S&diff,up=U&diff,vm=V&diff;
  let plus=[[1|8,0,2],[2|8,1,3],[4|16|32,0,2]],minus=[[1|64,0,3],[2|64,0,2],[4|64,1,2]];
  if(t>=12){plus=Array.from({length:3},()=>[rnd(64)||8,rnd(2),2+rnd(3)]);minus=Array.from({length:3},()=>[((rnd(8)|(rnd(2)*64))||64),rnd(2),2+rnd(3)])}
  const mark=[[8,1],[16,-1],[24,2]];const F=markPoly(mark,diff,base,E);
  let sumZ=0n,sumC=0n;
  for(let a=0;a<8;a++)for(let b=0;b<8;b++){
   const p=half(plus,a,diff,base,E),q=half(minus,b,diff,base,E);
   const P=keep(p.P,bmask),Q=keep(q.P,bmask),A=keep(mul(p.P,F),bmask);
   const rp=rankHalf(plus,a,diff,base,E),rq=rankHalf(minus,b,diff,base,E);
   for(const v of submasks(bmask)){
    let u=0n;for(const [k,c] of F)u+=c*rp(v^k);
    ck((P.get(v)||0n)===rp(v)&& (Q.get(v)||0n)===rq(v) && (A.get(v)||0n)===u,'rank phase coefficient');
    count.rankPhaseChecks+=3;
   }
   const O=new Set([...span(p.rows)].filter(r=>!(r&up)&&parity(r&smask)).map(r=>r&bmask));
   const L=new Set([...span(q.rows)].filter(r=>!(r&vm)).map(r=>r&bmask));
   ck([...A.keys()].every(r=>O.has(r)),'odd support');ck([...Q.keys()].every(r=>L.has(r)),'negative support');
   const R=[...O].some(r=>L.has(r)),Z=dot(P,Q),C=dot(A,Q);ck(Z>=0n,'positive mass');ck(R||C===0n,'erasure');
   let zz=0n,cc=0n;
   for(const x of submasks(free)){
    const u=base^x,y=u^diff,w=bruteHalf(plus,a,u,y,diff)*bruteHalf(minus,b,u,y,diff);
    let df=0n;for(const [m,k] of mark)df+=BigInt(k)*BigInt((parity(m&u)?-1:1)-(parity(m&y)?-1:1));
    zz+=w;cc+=w*df;count.bruteOrientations++;
   }
   const d=BigInt(2**parityCount(free));
   ck(zz===d*Z&&cc===d*C,'original labelled orientation sum');count.coefficientChecks+=4;
   count.labelPairs++;count.positiveMass+=Number(Z>0n);count.obstructions+=Number(Z>0n&&R);
   count.zeroSignedObstructions+=Number(Z>0n&&R&&C===0n);sumZ+=Z;sumC+=C;
  }
  let zz=0n,cc=0n;const d=BigInt(2**parityCount(free));
  for(const x of submasks(free)){
   const u=base^x,y=u^diff;let w=64n,df=0n;
   for(const [m,b,k] of [...plus,...minus])w*=BigInt(k)**BigInt(Number(parity(m&u)===b)+Number(parity(m&y)===b));
   for(const [m,k] of mark)df+=BigInt(k)*BigInt((parity(m&u)?-1:1)-(parity(m&y)?-1:1));
   zz+=w;cc+=w*df;
  }
  ck(zz===d*sumZ&&cc===d*sumC,'unlabelled original paired product');count.unlabelledChecks+=2;count.charts++;
 }
 ck(count.zeroSignedObstructions>0,'cancellation control');return count
}
function parityCount(x){let n=0;while(x){n++;x&=x-1}return n}
module.exports={campaign,mul,keep,dot,half,markPoly};
if(require.main===module)console.log(JSON.stringify(campaign()));
