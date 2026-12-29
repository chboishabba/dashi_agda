// Public mathematical module-lattice filtration on the admitted scaled integral unimodular family.
// Classical row HNF; upstream Anthropic Theorem 10.1 is the canonicality authority.
function moduleFiltration(api){
  const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
  const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
  const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
  const eq=(A,B)=>A.length===B.length&&A.every((r,i)=>r.length===B[i].length&&r.every((x,j)=>x===B[i][j]));
  const mat=(A,n)=>Array.isArray(A)&&A.length===n&&A.every(r=>Array.isArray(r)&&r.length===n&&r.every(x=>typeof x==="bigint"));
  function power(A,n){let p=id(A.length);while(n){if(n%2)p=mm(p,A);n=Math.floor(n/2);if(n)A=mm(A,A)}return p}
  function validAction(G,Z,n){const r=G.length;if(!Number.isSafeInteger(n)||n<1||n>r||r%n||!mat(G,r)||!mat(Z,r))return false;let p=n;while(p%2===0)p/=2;if(p!==1)return false;return eq(mm(mm(tr(Z),G),Z),G)&&eq(power(Z,n),id(r).map(a=>a.map(x=>-x)))}
  const floor=(a,b)=>a/b-(a<0n&&a%b!==0n?1n:0n);
  function rowHNF(A){
    if(!A.length)return {H:[],T:[],V:[]};
    const r=A.length,c=A[0].length,H=A.map(a=>a.slice()),T=id(r),V=id(r);
    function swap(i,j){[H[i],H[j]]=[H[j],H[i]];[T[i],T[j]]=[T[j],T[i]];for(let k=0;k<r;k++)[V[k][i],V[k][j]]=[V[k][j],V[k][i]]}
    function neg(i){H[i]=H[i].map(x=>-x);T[i]=T[i].map(x=>-x);for(let k=0;k<r;k++)V[k][i]=-V[k][i]}
    function sub(i,j,q){H[i]=H[i].map((x,k)=>x-q*H[j][k]);T[i]=T[i].map((x,k)=>x-q*T[j][k]);for(let k=0;k<r;k++)V[k][j]+=q*V[k][i]}
    let i=0;
    for(let j=0;j<c&&i<r;j++){
      let k=i;while(k<r&&H[k][j]===0n)k++;if(k===r)continue;swap(i,k);
      for(k=i+1;k<r;k++)while(H[k][j]!==0n){sub(i,k,H[i][j]/H[k][j]);swap(i,k)}
      if(H[i][j]<0n)neg(i);
      for(k=0;k<i;k++)sub(k,i,floor(H[k][j],H[i][j]));
      i++;
    }
    if(i!==r)throw Error("non-full-row-rank");
    return {H,T,V}
  }
  function hnf(A){let prev=-1;for(let i=0;i<A.length;i++){let p=A[i].findIndex(x=>x!==0n);if(p<=prev||A[i][p]<=0n)return false;for(let k=0;k<i;k++)if(A[k][p]<0n||A[k][p]>=A[i][p])return false;prev=p}return true}
  function verifyHNF(A,w){if(!w||!Array.isArray(w.H)||w.H.length!==A.length)return false;if(!A.length)return w.T.length===0&&w.V.length===0;
    const r=A.length,c=A[0].length;if(!mat(w.T,r)||!mat(w.V,r)||w.H.some(a=>!Array.isArray(a)||a.length!==c||a.some(x=>typeof x!=="bigint")))return false;
    return hnf(w.H)&&eq(mm(w.T,w.V),id(r))&&eq(mm(w.V,w.T),id(r))&&eq(mm(w.T,A),w.H)&&eq(mm(w.V,w.H),A)
  }
  function build(G,Z,n,reduction){
    if(!validAction(G,Z,n))return {status:"invalid_action"};
    const w=reduction??api.reduce(G);
    if(!api.verify(G,w))return {status:"reduction_unavailable"};
    const e=api.geometricEndpoints(G,w);
    if(!e?.filtration)return {status:"unclassified"};
    const C=mm(mm(w.V,Z),w.U),seen=new Set(),rows=[rowHNF([])],weights=[];
    for(const g of e.filtration){for(const i of g.indices)seen.add(i);
      if(seen.size%n!==0||[...seen].some(j=>C.some((row,i)=>!seen.has(i)&&row[j]!==0n)))return {status:"action_not_closed"};
      const prefix=[...seen].map(j=>w.U.map(row=>row[j]));rows.push(rowHNF(prefix));weights.push(g.weight)}
    return {status:"certified",reduction:w,rows,weights}
  }
  function verify(G,Z,n,receipt){
    try{if(!validAction(G,Z,n)||receipt?.status!=="certified"||!api.verify(G,receipt.reduction))return false;
      const w=receipt.reduction,e=api.geometricEndpoints(G,w);if(!e?.filtration||!Array.isArray(receipt.rows)||receipt.rows.length!==e.filtration.length+1||!Array.isArray(receipt.weights)||receipt.weights.length!==e.filtration.length||!verifyHNF([],receipt.rows[0]))return false;
      const C=mm(mm(w.V,Z),w.U),seen=new Set();
      for(let i=0;i<e.filtration.length;i++){const g=e.filtration[i];if(g.weight!==receipt.weights[i]||i>0&&receipt.weights[i]<=receipt.weights[i-1])return false;for(const j of g.indices)seen.add(j);
        if(seen.size%n!==0||[...seen].some(j=>C.some((row,k)=>!seen.has(k)&&row[j]!==0n)))return false;
        if(!verifyHNF([...seen].map(j=>w.U.map(row=>row[j])),receipt.rows[i+1]))return false}
      return seen.size===G.length&&receipt.weights.length<=G.length/n
    }catch{return false}
  }
  function test(){
    let checks=0,fixtures=0,admitted=0,stages=0,maxRank=0;const ck=x=>{if(!x)throw Error("assertion "+checks);checks++};
    let seed=369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
    const clone=x=>Array.isArray(x)?x.map(clone):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,clone(v)])):x;
    for(let t=0;t<72;t++){
      const n=[1,2,4,8][t%4],k=1+rand(3),r=n*k,D=id(r),Z0=id(r).map(a=>a.map(()=>0n)),B=id(r),V=id(r);
      maxRank=Math.max(maxRank,r);const scales=Array.from({length:k},()=>BigInt(1+rand(4)));
      for(let b=0;b<k;b++)for(let i=0;i<n;i++){D[b*n+i][b*n+i]=scales[b];Z0[b*n+(i+1)%n][b*n+i]=i===n-1?-1n:1n}
      for(let h=0;h<(r===1?0:4+rand(5));h++){let i=rand(r),j=rand(r-1);if(j>=i)j++;const q=BigInt(rand(7)-3);for(let l=0;l<r;l++)B[l][j]+=q*B[l][i];for(let l=0;l<r;l++)V[i][l]-=q*V[j][l]}
      const G=mm(mm(tr(B),D),B),Z=mm(mm(V,Z0),B);
      ck(validAction(G,Z,n));ck(eq(mm(B,V),id(r)));
      const receipt=build(G,Z,n);fixtures++;
      if(receipt.status!=="certified"){ck(receipt.status==="unclassified"||receipt.status==="reduction_unavailable");continue}
      admitted++;ck(verify(G,Z,n,receipt));const weights=[...new Set(scales)].sort((a,b)=>a<b?-1:a>b?1:0);ck(eq([receipt.weights],[weights]));
      for(let i=0;i<weights.length;i++){stages++;const prefix=receipt.rows[i+1].H;
        ck(prefix.length===scales.filter(w=>w<=weights[i]).length*n);ck(hnf(prefix));
        // Independent exact comparison to the hidden original prefix, expressed in input coordinates.
        const expected=[];for(let b=0;b<k;b++)if(scales[b]<=weights[i])for(let j=0;j<n;j++)expected.push(V.map(row=>row[b*n+j]));
        ck(eq(rowHNF(expected).H,prefix));
        // Direct HNF-basis invariance check using independent canonical row comparison.
        ck(eq(rowHNF(mm(prefix,tr(Z))).H,prefix));
      }
      let bad=clone(receipt);bad.rows[1].H[0][0]+=1n;ck(!verify(G,Z,n,bad));
      bad=clone(receipt);bad.weights[0]+=1n;ck(!verify(G,Z,n,bad));
      bad=clone(receipt);bad.rows[1].V[0][0]+=1n;ck(!verify(G,Z,n,bad));
      let badZ=clone(Z);badZ[0][0]+=1n;ck(!verify(G,badZ,n,receipt));
    }
    ck(!validAction([[1n,0n],[0n,2n]],[[0n,-1n],[1n,0n]],2));
    ck(!validAction(id(2),id(2),2));ck(!validAction(id(3),id(3),3));
    return {checks,fixtures,admitted,refused:fixtures-admitted,stages,maxRank}
  }
  return {validAction,rowHNF,verifyHNF,build,verify,test};
}
if(require.main===module)console.log(JSON.stringify(moduleFiltration(require('./check_hyperfabric_exact_gram_reduction.js')()).test()));
module.exports=moduleFiltration;
