// Section97: arbitrary reentrant post-copy tape with timestamped crossing labels.
function timedKernel(){
 const ck=(v,m)=>{if(!v)throw Error(m||"timed")},seq=n=>Array.from({length:n},(_,i)=>i),key=x=>JSON.stringify(x);
 function compile(N,T,rule){
  const M=N+T,q=rule.length,start=N-1;
  function machine(){return {read:z=>z<N,step(z,v,x){if(z<N)return [z===N-1?N:z+1,x,z===N-1?0:1];let [p,w,d]=rule[z-N][v];return [p<0?p:N+p,w,d]}}}
  function source(tape,x){let r=tape.run(machine(),i=>x>>i&1,N,N+T),rows=r.rows.slice(N),cross=seq(M+1).map(()=>[]);
   for(let i=1;i<rows.length;i++){let a=rows[i-1],b=rows[i];if(a[1]!==b[1])cross[Math.max(a[1],b[1])].push([i,b[1]>a[1]?1:-1,b[3]<0?b[3]:b[3]-N])}
   return {reject:rows.at(-1)[3]===-2,cross,steps:rows.length-1}
  }
  function validLabel(L){return L.every(([t,d,s],i)=>Number.isSafeInteger(t)&&t>=1&&t<=T&&(!i||L[i-1][0]<t)&&[-1,1].includes(d)&&Number.isSafeInteger(s)&&s>=-2&&s<q)}
  // A general external label may inject multiple tokens into the interval.
  // They are simulated in time order, not silently assumed to be a single
  // genuine run. A simultaneous same-cell arrival is invalid. At the full
  // tape there are no external arrivals and only the actual initial token.
  function block(a,b,word,L,R,catalog=null){
   if(!validLabel(L)||!validLabel(R))return false;
   let mem=word.slice(),tokens=new Map(),outL=[],outR=[],inner=seq(b-a+1).map(()=>[]);
   if(a<=start&&start<b)tokens.set(start,0);
   function put(A,i,s){if(A.has(i))return false;A.set(i,s);return true}
   for(let t=0;t<=T;t++){
    for(let [u,d,s] of L)if(u===t&&d===1&&!put(tokens,a,s))return false;
    for(let [u,d,s] of R)if(u===t&&d===-1&&!put(tokens,b-1,s))return false;
    let next=new Map();
    for(let [i,s] of tokens){
     if(s===-2)continue;
     if(s===-1||t===T)return false;
     let [p,w,d]=rule[s][mem[i-a]],j=Math.max(0,i+d);mem[i-a]=w;
     if(j<a)outL.push([t+1,-1,p]);
     else if(j>=b)outR.push([t+1,1,p]);
     else {
      if(j!==i){let C=inner[Math.max(i,j)-a];if(C.length&&C.at(-1)[0]===t+1)return false;C.push([t+1,j>i?1:-1,p])}
      if(!put(next,j,p))return false
     }
    }
    tokens=next;
   }
   if(key(outL)!==key(L.filter(e=>e[1]===-1))||key(outR)!==key(R.filter(e=>e[1]===1)))return false;
   if(catalog)for(let j=a+1;j<b;j++)if(!catalog[j].some(x=>key(x)===key(inner[j-a])))return false;
   return true
  }
  function product(a,b,word,C){
   let A=seq(C[a].length).map(i=>new Map([[i,1]]));
   for(let i=a;i<b;i++){
    let B=seq(C[i].length).map(l=>new Map(seq(C[i+1].length).filter(r=>block(i,i+1,[word[i-a]],C[i][l],C[i+1][r])).map(r=>[r,1])));
    let D=A.map(()=>new Map());for(let l=0;l<A.length;l++)for(let [j,v] of A[l])for(let [r,w] of B[j])D[l].set(r,(D[l].get(r)??0)+v*w);A=D;
   }return A
  }
  return {N,T,M,q,machine,source,block,product}
 }
 return {compile}
}
function campaign(K,tape){
 const ck=(v,m)=>{if(!v)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),key=x=>JSON.stringify(x);
 let seed=971369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let fixtures=0,original=0,fullChecks=0,entries=0,spurious=0,overflows=0,reentrant=0,largest=0,rows=[];
 function test(N,T,rule,name){
  let C=K.compile(N,T,rule),runs=seq(2**N).map(x=>C.source(tape,x));original+=runs.length;
  reentrant+=runs.filter(r=>r.cross.some(a=>a.length>=2)).length;
  let maps=seq(C.M+1).map(()=>new Map([["[]",[]]]));
  for(let r of runs)for(let i=1;i<C.M;i++)maps[i].set(key(r.cross[i]),r.cross[i]);
  // Adversarial but syntactically valid labels, including inconsistent
  // exterior arrivals. Global endpoints remain empty.
  for(let i=1;i<C.M;i++)for(let j=0;j<3;j++){let e=[[1+rnd(T),rnd(2)?1:-1,rnd(C.q+2)-2]];maps[i].set(key(e),e)}
  let max=Math.max(...maps.map(m=>m.size));largest=Math.max(largest,max);let rs=[];
  for(let cap of [0,1,2,T]){
   let A=maps.map(m=>[...m.values()].filter(l=>l.length<=cap)),reject=0,overflow=0;
   for(let x=0;x<2**N;x++){
    let w=seq(C.M).map(i=>i<N?x>>i&1:2),r=runs[x],o=r.cross.some(l=>l.length>cap),z=C.product(0,C.M,w,A)[0].get(0)??0;
    ck(z===Number(r.reject&&!o),"full original rejection and crossing cap");fullChecks++;reject+=z;overflow+=Number(o);
    if(cap===T){for(let t=0;t<3;t++){
     let a=rnd(C.M),b=a+1+rnd(C.M-a),P=C.product(a,b,w.slice(a,b),A);
     for(let l=0;l<A[a].length;l++)for(let j=0;j<A[b].length;j++){
      let v=P[l].get(j)??0;ck(v===Number(C.block(a,b,w.slice(a,b),A[a][l],A[b][j],A)),"interval unique");entries++;
      if(v&&l&&j)spurious++
     }
    }}
   }overflows+=overflow;rs.push({cap,reject,overflow})
  }fixtures++;rows.push({name,N,T,q:rule.length,max,rs})
 }
 for(let N of [2,3,4])for(let T of [3,5])for(let t=0;t<3;t++){let q=2+rnd(2),rule=seq(q).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1]));test(N,T,rule,"random reentry")}
 for(let N of [2,4,8]){let rule=[[[1,0,-1],[1,1,-1],[1,2,-1]],[[2,1,1],[2,0,1],[2,2,1]],[[3,0,-1],[3,1,-1],[3,2,-1]],[[-2,0,1],[-1,1,1],[-1,2,1]]];test(N,4,rule,"alternating reentry with overwrite")}
 return {fixtures,original,fullChecks,entries,internalNonempty:spurious,overflows,reentrant,largest,rows}
}
module.exports=timedKernel();
module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(module.exports,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true)),null,2))
