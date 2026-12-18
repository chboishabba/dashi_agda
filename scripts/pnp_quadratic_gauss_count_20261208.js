'use strict';
// Johl Brown / DASHI integration. Classical additive-character orthogonality,
// finite-field quadratic Gauss sums and exact counting self-reduction.
// Exponential in equation rank, not a general polynomial MQ algorithm.
const mod=x=>(x%3+3)%3,ck=(b,m)=>{if(!b)throw Error(m)};
function acquire(n,input,caps={}){
 const limit=caps.work??50000000,mem=caps.cells??5000000,width=caps.equations??6,stop={};
 ck([n,limit,mem,width].every(Number.isSafeInteger)&&n>=0&&Number.isSafeInteger(n*n+n+1)&&limit>=0&&mem>=0&&width>=0&&width<=10,'caps');
 let work=0,cells=0,rank=0,characters=0,counts=0,pivots=0;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k};
 const reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,rank,characters,counts,pivots,...extra});
 function norm(d,f){
  ck(Number.isSafeInteger(f.c)&&Array.isArray(f.l)&&Array.isArray(f.q),'polynomial');
  const R=new Map();reserve(1);
  function put(k,v){pay(1);let a=mod((R.get(k)||0)+mod(v));if(a){if(!R.has(k))reserve(1);R.set(k,a)}else R.delete(k)}
  put(d*d+d,f.c);
  for(const [i,a] of f.l){ck(Number.isSafeInteger(i)&&i>=0&&i<d&&Number.isSafeInteger(a),'linear');put(d*d+i,a)}
  for(const [i,j,a] of f.q){ck(Number.isSafeInteger(i)&&Number.isSafeInteger(j)&&i>=0&&i<=j&&j<d&&Number.isSafeInteger(a),'quadratic');put(i*d+j,a)}
  return R
 }
 function reduce(d,F){
  const P=new Map();
  for(const row of F){const R=new Map(row);reserve(1+R.size);
   while(R.size){let k=Infinity;for(const j of R.keys()){pay(1);if(j<k)k=j}
    let a=R.get(k);
    if(k===d*d+d)return null;
    if(!P.has(k)){for(const [j,b] of R){pay(1);R.set(j,mod(a*b))}P.set(k,R);reserve(1);break}
    for(const [j,b] of P.get(k)){pay(1);let x=mod((R.get(j)||0)-a*b);if(x){if(!R.has(j))reserve(1);R.set(j,x)}else R.delete(j)}
   }
  }return [...P.values()]
 }
 // Z[omega], omega^2=-1-omega. Logical limb charge is conservative
 // at this reference level; BigInt implementation clock not certified.
 function mul([a,b],[c,d]){pay(1+Math.ceil((n+1)/8));return [a*c-b*d,a*d+b*c-b*d]}
 const phase=a=>a===0?[1n,0n]:a===1?[0n,1n]:[-1n,-1n];
 function gauss(d,F,t){
  reserve(d*d+d+1);pay(d*d+d+1);
  const A=Array.from({length:d},()=>Array(d).fill(0)),L=Array(d).fill(0);let c=0;
  for(let i=0;i<F.length;i++){const a=t[i];pay(1);if(!a)continue;
   for(const [k,v] of F[i]){pay(1);let b=mod(a*v);if(k===d*d+d)c=mod(c+b);else if(k>=d*d)L[k-d*d]=mod(L[k-d*d]+b);
    else{let j=Math.floor(k/d),l=k%d;if(j===l)A[j][j]=mod(A[j][j]+b);else{A[j][l]=mod(A[j][l]+2*b);A[l][j]=A[j][l]}}}
  }
  let g=[1n,0n];
  for(let k=0;k<d;k++){
   let i=k;while(i<d&&!A[i][i]){pay(1);i++}
   if(i===d){
    let p=-1,q=-1;outer:for(let u=k;u<d;u++)for(let v=u+1;v<d;v++){pay(1);if(A[u][v]){p=u;q=v;break outer}}
    if(p<0){for(let u=k;u<d;u++){pay(1);if(L[u])return [0n,0n]}
     pay(1+(d-k)*(d-k));g=mul(g,[3n**BigInt(d-k),0n]);break}
    // Congruence basis change e_p -> e_p+e_q (invertible).
    for(let u=k;u<d;u++){pay(1);A[u][p]=mod(A[u][p]+A[u][q])}
    for(let u=k;u<d;u++){pay(1);A[p][u]=mod(A[p][u]+A[q][u])}
    L[p]=mod(L[p]+L[q]);i=p;
   }
   if(i!==k){[A[i],A[k]]=[A[k],A[i]];[L[i],L[k]]=[L[k],L[i]];for(let u=k;u<d;u++){pay(1);[A[u][i],A[u][k]]=[A[u][k],A[u][i]]}}
   const a=A[k][k],b=L[k];ck(a!==0,'pivot');
   c=mod(c-a*b*b);
   for(let i=k+1;i<d;i++){pay(1);L[i]=mod(L[i]-a*b*A[k][i]);for(let j=k+1;j<d;j++){pay(1);A[i][j]=mod(A[i][j]-a*A[k][i]*A[k][j])}}
   g=mul(g,a===1?[1n,2n]:[-1n,-2n]);pivots++;
  }
  return mul(g,phase(c))
 }
 function count(d,rows){
  counts++;const F=reduce(d,rows);if(F===null)return 0n;
  if(F.length>width)throw stop;
  let z=[0n,0n];for(let i=0;i<3**F.length;i++){let a=i,t=[];reserve(F.length);for(let j=0;j<F.length;j++){pay(1);t.push(a%3);a=Math.floor(a/3)}
   let g=gauss(d,F,t);pay(1+Math.ceil((d+F.length+1)/8));z=[z[0]+g[0],z[1]+g[1]];characters++}
  const den=3n**BigInt(F.length);ck(z[1]===0n&&z[0]>=0n&&z[0]%den===0n,'integer count');return z[0]/den
 }
 function fix(d,F,v){
  const e=d-1,C=e*e+e;
  return F.map(R=>{const S=new Map();reserve(1);
   function put(k,a){pay(1);let b=mod((S.get(k)||0)+a);if(b){if(!S.has(k))reserve(1);S.set(k,b)}else S.delete(k)}
   for(const [k,a] of R){pay(1);if(k===d*d+d)put(C,a);else if(k>=d*d){let i=k-d*d;put(i===0?C:e*e+i-1,i===0?a*v:a)}
    else{let i=Math.floor(k/d),j=k%d;if(j===0)put(C,a*v*v);else if(i===0)put(e*e+j-1,a*v);else put((i-1)*e+j-1,a)}}
   return S})
 }
 try{
  pay(1+n+input.length);let F=input.map(f=>norm(n,f));const original=F,initial=reduce(n,F);
  if(initial===null)return done('EMPTY',{solutions:'0'});rank=initial.length;
  let N=count(n,initial);const total=N.toString();if(N===0n)return done('EMPTY',{solutions:total});
  if(caps.countOnly)return done('COUNT',{solutions:total});
  let word=[];F=initial;
  for(let d=n;d>0;d--){let found=false;
   for(let v=0;v<3;v++){const S=fix(d,F,v),M=count(d-1,S);if(M>0n){word.push(v);reserve(1);F=S;N=M;found=true;break}}
   ck(found,'positive extension')
  }
  for(const R of original){let z=0;for(const [k,a] of R){pay(1);z=mod(z+a*(k===n*n+n?1:k>=n*n?word[k-n*n]:word[Math.floor(k/n)]*word[k%n]))}ck(z===0,'original replay')}
  return done('WITNESS',{solutions:total,word:word.map(v=>v===2?-1:v)})
 }catch(e){if(e!==stop)throw e;return done('UNKNOWN',{reason:'budget or equation rank'})}
}
function campaign(){
 const caps={work:200000000,cells:20000000,equations:4};
 let seed=36927;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const C={cases:0,points:0,witness:0,empty:0,characters:0,offDiagonal:0,capRefused:0,family:[]};
 const ev=(f,x)=>mod(f.c+f.l.reduce((s,[i,a])=>s+a*x[i],0)+f.q.reduce((s,[i,j,a])=>s+a*x[i]*x[j],0));
 for(let n=0;n<=6;n++)for(let t=0;t<48;t++){
  let F=Array.from({length:rnd(5)},()=>{let q=[],l=[];for(let i=0;i<n;i++){if(rnd(2))l.push([i,rnd(3)-1]);for(let j=i;j<n;j++)if(rnd(2))q.push([i,j,rnd(3)-1])}return {c:rnd(3)-1,l,q}});
  let N=0;for(let x=0;x<3**n;x++){const a=Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3);C.points++;N+=Number(F.every(f=>ev(f,a)===0))}
  const p=acquire(n,F,caps);ck(p.status===(N?'WITNESS':'EMPTY')&&BigInt(p.solutions)===BigInt(N),'exact count');if(N)ck(F.every(f=>ev(f,p.word)===0),'witness');C.cases++;C[N?'witness':'empty']++;C.characters+=p.characters;
 }
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
  const F=[{c,l:[[0,a],[1,b]],q:[[0,1,1]]}],p=acquire(2,F,caps);let N=0;for(let x=0;x<3;x++)for(let y=0;y<3;y++)N+=Number(ev(F[0],[x,y])===0);ck(BigInt(p.solutions)===BigInt(N),'offdiagonal');C.offDiagonal++;
 }
 for(let n of [12,24,48,96]){const F=[{c:-1,l:[],q:Array.from({length:n},(_,i)=>[i,i,1])}];const p=acquire(n,F,{...caps,countOnly:true});
  let v=[1n,0n,0n];for(let i=0;i<n;i++)v=v.map((a,j)=>a+2n*v[(j+2)%3]);ck(p.status==='COUNT'&&BigInt(p.solutions)===v[1],'dense independent count');C.family.push({n,solutions:p.solutions,characters:p.characters,work:p.work})}
 for(const cap of [{work:0},{cells:0},{equations:0}]){ck(acquire(2,[{c:0,l:[],q:[[0,1,1]]}],{...caps,...cap}).status==='UNKNOWN','cap');C.capRefused++}
 return C
}
module.exports={acquire,campaign};if(require.main===module)console.log(JSON.stringify(campaign()));
