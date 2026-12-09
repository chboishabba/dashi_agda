// Exact scaled integer coefficient audit of finite Niven separation route.
function polynomialAudit(){
 let checks=0,rows=[];
 const ck=(v,msg)=>{if(!v)throw Error(msg);checks++};
 const abs=x=>x<0n?-x:x;
 function fac(n){let r=1n;for(let i=2;i<=n;i++)r*=BigInt(i);return r}
 function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r}
 function get(a,i){return a[i]||0n}
 function deriv(a){return a.slice(1).map((v,i)=>BigInt(i+1)*v)}
 function add(a,b,sign=1n){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>get(a,i)+sign*get(b,i))}
 function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j])c[i+j]+=a[i]*b[j];return c}
 function scale(a,k){return a.map(x=>x*k)}
 function equal(a,b){for(let i=0;i<Math.max(a.length,b.length);i++)ck(get(a,i)===get(b,i),"literal coefficient equality")}
 function at(a,p,q){let z=0n,s=1n;for(let i=a.length-1;i>=0;i--){z=z*p+a[i]*s;s*=q}return [z,s/q]}
 for(const [aa,bb,n] of [[3,1,2],[7,2,4],[10,3,8],[13,4,16],[22,7,24],[3,1,128],[7,2,512]]){
  const a=BigInt(aa),b=BigInt(bb),nf=fac(n),f=Array(2*n+1).fill(0n);
  for(let k=0;k<=n;k++)f[n+k]=choose(n,k)*a**BigInt(n-k)*(-b)**BigInt(k);
  let F=f.slice();for(let k=2*n-2;k>=0;k--)F[k]-=BigInt((k+1)*(k+2))*F[k+2];
  equal(add(F,deriv(deriv(F))),f);
  ck(F[0]%nf===0n,"integer F zero");
  let [r,s]=at(F,a,b);ck(r===F[0]*s,"F(a/b)=F(0)");
  let [u,v]=at(f,a,b);ck(u===0n,"f(a/b)=0");
  if(n===2*(8*bb)**2)ck(nf>= (8n*b)**BigInt(n)&&8n*(4n*b)**BigInt(n)<nf,"quantitative factorial budget");
  let M=BigInt(n+1)*fac(2*n)*(a+b)**BigInt(n)*4n**BigInt(2*n);
  let maxD=deriv(F).reduce((x,c,i)=>x+abs(c)*4n**BigInt(i),0n);
  ck(maxD<=M*nf,"derivative absolute coefficient budget");
  for(const J of [0,1,3,8,16,32]){
   let d=fac(2*J+1),S=Array(2*J+2).fill(0n),C=Array(2*J+1).fill(0n);
   for(let j=0;j<=J;j++){let sign=j%2?-1n:1n;S[2*j+1]=sign*d/fac(2*j+1);C[2*j]=sign*d/fac(2*j)}
   let e=Array(S.length).fill(0n);e[e.length-1]=S.at(-1);
   equal(deriv(S),C);equal(deriv(C),add(scale(S,-1n),e));
   let G=add(mul(deriv(F),S),mul(F,C),-1n);
   equal(deriv(G),add(mul(f,S),mul(F,e),-1n));
   // Normalized primitives over a common positive integer denominator.
   const p=mul(f,S),q=mul(F,e),length=Math.max(p.length,q.length,G.length);
   let D=fac(length+1),P=Array(length+1).fill(0n),Q=P.slice();
   for(let i=0;i<length;i++){P[i+1]=get(p,i)*(D/BigInt(i+1));Q[i+1]=get(q,i)*(D/BigInt(i+1))}
   let g=scale(G,D);g[0]=0n;equal(P,add(g,Q));
   rows.push({a:aa,b:bb,n,J,degree:2*n+2*J+1});
  }
 }
 // Exact rational finite polynomial increment remainder at selected cells.
 for(let k=0;k<=12;k++)for(let i=0;i<=16;i++)for(let j=0;j<=4;j++){
  // x=i/4, t=j/4, 0<=x<=4, 0<=t<=1.
  const x=BigInt(i),t=BigInt(j),q=4n,K=BigInt(k);
  if(k<2)continue;
  const rem=(x+t)**K-x**K-K*x**(K-1n)*t;
  ck(rem>=0n&&rem<=t*t*2n**K*5n**K*q**(K-2n),"binomial finite mesh bound");
 }
 return {schema:"paper9-finite-niven-polynomial-v1",checks,rows,kernelChecked:false,normalityProved:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=polynomialAudit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(polynomialAudit()));
