// Section97: exact spatial transfer of chronological full tape sweeps.
function sweepKernel(){
 const ck=(v,m)=>{if(!v)throw Error(m||"sweep")},seq=n=>Array.from({length:n},(_,i)=>i);
 function compile(N,q,rules,reject){
  const k=rules.length,D=q**k,tuple=seq(D).map(x=>seq(k).map(j=>Math.floor(x/q**j)%q));
  ck(N>=1&&k>=1&&q>=1&&D<=128&&rules.every(r=>r.length===N));
  const forward=j=>j%2===1;
  function cell(i,b){
   let M=seq(D).map(()=>new Map());
   for(let l=0;l<D;l++)for(let r=0;r<D;r++){
    let v=b,ok=true;
    for(let j=0;j<k;j++){let a=forward(j)?tuple[l][j]:tuple[r][j],t=forward(j)?tuple[r][j]:tuple[l][j],[z,w]=rules[j][i][a][v];if(z!==t){ok=false;break}v=w}
    if(ok)M[l].set(r,1)
   }return M
  }
  function identity(){return seq(D).map(i=>new Map([[i,1]]))}
  function mul(A,B){let C=seq(D).map(()=>new Map());for(let i=0;i<D;i++)for(let [j,v] of A[i])for(let [l,w] of B[j])C[i].set(l,(C[i].get(l)??0)+v*w);return C}
  function interval(bits,a,b){let M=identity();for(let i=a;i<b;i++)M=mul(M,cell(i,bits[i-a]));return M}
  function local(bits,a,b,l,r){let v=bits.slice();
   for(let j=0;j<k;j++){let s=forward(j)?tuple[l][j]:tuple[r][j];for(let u=0;u<v.length;u++){let i=forward(j)?u:v.length-1-u;let [z,w]=rules[j][a+i][s][v[i]];s=z;v[i]=w}
    if(s!==(forward(j)?tuple[r][j]:tuple[l][j]))return false
   }return true
  }
  function admissible(l,r){let s=0;for(let j=0;j<k;j++){if(s!==(forward(j)?tuple[l][j]:tuple[r][j]))return false;s=forward(j)?tuple[r][j]:tuple[l][j]}return reject[s]}
  // Position-indexed fixture table, not a uniform small-state source
  // encoding: the mathematical sweep width is q logical states/pass.
  function machine(){const id=(j,i,s)=>N+(j*N+i)*q+s;
   return {read:z=>z<N,step(z,v,x){
    if(z<N)return [z===N-1?id(0,N-1,0):z+1,x,z===N-1?0:1];
    let s=(z-N)%q,i=Math.floor((z-N)/q)%N,j=Math.floor((z-N)/(q*N)),[t,w]=rules[j][i][s][v],end=forward(j)?i===N-1:i===0;
    if(!end)return [id(j,i+(forward(j)?1:-1),t),w,forward(j)?1:-1];
    if(j===k-1)return [reject[t]?-2:-1,w,0];
    return [id(j+1,i,t),w,0]
   }}
  }
  return {N,q,k,D,tuple,cell,mul,interval,local,admissible,machine}
 }
 // Same affine Toeplitz family and recursion as Section91; local
 // implementation for finite mixing tests. No claim of full PRG sampling.
 function hash(B,d,b,x){let y=b;for(let i=0;i<B;i++){let v=0;for(let j=0;j<B;j++)v^=(x>>j&1)*(d>>(B-1+i-j)&1);if(v)y^=1<<i}return y}
 function gen(B,H,x){if(!H.length)return [x&1];let [d,b]=H.at(-1),K=H.slice(0,-1);return gen(B,K,x).concat(gen(B,K,hash(B,d,b,x)))}
 return {compile,hash,gen}
}
function campaign(S,tape){
 const ck=(v,m)=>{if(!v)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),bits=(x,n)=>seq(n).map(i=>x>>i&1);
 let seed=970369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,original=0,intervals=0,entries=0,mixes=0,nontrivial=0,overwrites=0,rows=[];
 for(let N of [2,4,8])for(let k of [1,2,3])for(let t=0;t<3;t++){
  let q=t===2&&N<=4?3:2,rules=seq(k).map(()=>seq(N).map(()=>seq(q).map(()=>seq(2).map(v=>[rnd(q),rnd(2)])))),reject=seq(q).map(i=>i===q-1);
  let C=S.compile(N,q,rules,reject),D=C.D,M=C.machine(),cnt=0,peak=0;
  for(let a=0;a<N;a++)for(let b=a+1;b<=N;b++)for(let x=0;x<2**(b-a);x++){
   let w=bits(x,b-a),A=C.interval(w,a,b);intervals++;
   for(let l=0;l<D;l++)for(let r=0;r<D;r++){
    let v=A[l].get(r)??0;ck(v===Number(C.local(w,a,b,l,r)),"unique local replay");entries++;peak=Math.max(peak,v)
   }
   if(a===0&&b===N){let z=0;for(let l=0;l<D;l++)for(let [r,v] of A[l])if(C.admissible(l,r))z+=v;
    let R=tape.run(M,w=>x>>w&1,N,N*(k+1));ck(z===Number(R.rows.at(-1)[3]===-2)&&R.rows.at(-1)[0]===N*(k+1),"literal original clock");original++;cnt+=z
   }
  }
  fixtures++;overwrites+=rules.flat(2).reduce((a,r)=>a+r.reduce((a,z,v)=>a+Number(z[1]!==v),0),0);
  rows.push({N,k,q,D,reject:cnt,peak})
  // Exhaust all top affine hash functions on a 2-bit alphabet, after
  // conditioning on one fixed lower hash. Exact first/second moment
  // identity for actual interval-product entries (not a PRG benchmark).
  if(N===4){let B=2,U=1<<B,H=[[rnd(1<<(2*B-1)),rnd(U)]],left=seq(U).map(x=>S.gen(B,H,x)),right=left;
   let D2=seq(U).map(x=>seq(U).map(y=>C.interval(left[x].concat(right[y]),0,4)));
   for(let t=0;t<Math.min(10,D*D);t++){
    let l=rnd(D),r=rnd(D),f=seq(U).map(x=>seq(U).map(y=>D2[x][y][l].get(r)??0)),sum=f.flat().reduce((a,b)=>a+b,0),samples=[];
    for(let d=0;d<1<<(2*B-1);d++)for(let b=0;b<U;b++)samples.push(seq(U).reduce((a,x)=>a+f[x][S.hash(B,d,b,x)],0));
    const Hn=samples.length,first=samples.reduce((a,b)=>a+b,0);
    ck(first*U===Hn*sum,"mix expectation");
    // Var(sample average) <= 1/(4U), exact cleared denominator.
    let sq=samples.reduce((a,b)=>a+(b*U-sum)**2,0);ck(4*sq<=Hn*U**3,"mix variance");mixes++;nontrivial+=Number(sum>0&&sum<U*U)
   }
  }
 }
 return {fixtures,original,intervals,entries,mixes,nontrivial,overwrites,rows}
}
module.exports=sweepKernel();
module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(module.exports,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true)),null,2))
