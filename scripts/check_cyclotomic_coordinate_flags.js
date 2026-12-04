// Public synthetic lattice geometry; restricted coordinate-flag acquisition.
// Reuses the original exact Gram reducer and HNF verifier. No sampler replacement.
"use strict";
function coordinateFlags(api, hnfApi) {
  const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
  const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
  const mm=(A,B)=>A.map(r=>tr(B).map(c=>r.reduce((s,x,i)=>s+x*c[i],0n)));
  const eq=(A,B)=>A.length===B.length&&A.every((r,i)=>r.length===B[i].length&&r.every((x,j)=>x===B[i][j]));
  const principal=(H,I)=>I.map(i=>I.map(j=>H[i][j]));
  function det(A) {
    A=A.map(r=>r.slice());let prev=1n;
    if(!A.length)return 1n;
    for(let k=0;k<A.length-1;k++){
      const p=A[k][k];if(p<=0n)throw Error("nonpositive pivot");
      for(let i=k+1;i<A.length;i++)for(let j=k+1;j<A.length;j++){
        const v=A[i][j]*p-A[i][k]*A[k][j];
        if(v%prev)throw Error("nonexact Bareiss");
        A[i][j]=v/prev;
      }
      for(let i=k+1;i<A.length;i++)A[i][k]=0n;
      prev=p;
    }
    return A.at(-1).at(-1);
  }
  // Edge j -> i means an image of coordinate j needs coordinate i.
  // Reachability closure is cubic, independent of the sizes of Gram entries.
  function components(A) {
    const r=A.length,R=id(r).map((row,j)=>row.map((v,i)=>!!v||A[i][j]!==0n));
    for(let k=0;k<r;k++)for(let j=0;j<r;j++)if(R[j][k])for(let i=0;i<r;i++)R[j][i] ||= R[k][i];
    const used=new Set(),out=[];
    for(let j=0;j<r;j++)if(!used.has(j)){
      const c=[];for(let i=0;i<r;i++)if(R[j][i]&&R[i][j]){c.push(i);used.add(i)}
      out.push(c);
    }
    return out;
  }
  function closed(A,I) {
    const S=new Set(I);
    return I.every(j=>A.every((row,i)=>S.has(i)||row[j]===0n));
  }
  // Verifier independent of the candidate search/greedy order.
  function verify(G,Z,n,w) {
    try{
      if(!hnfApi.validAction(G,Z,n)||w.status!=="certified"||!api.verify(G,w.reduction))return false;
      const {U,V,H}=w.reduction,A=mm(mm(V,Z),U),r=G.length;
      if(w.order.length!==r||new Set(w.order).size!==r||w.order.some(i=>!Number.isInteger(i)||i<0||i>=r))return false;
      let p=1n,last=null,groups=[0];
      if(w.dets.length!==r/n)return false;
      for(let j=n;j<=r;j+=n){
        const I=w.order.slice(0,j),d=det(principal(H,I));
        if(!closed(A,I)||d<=0n||w.dets[j/n-1]!==d)return false;
        if(last!==null){
          const c=d*last[1]-last[0]*p;
          if(c<0n)return false;
          if(c>0n)groups.push(j-n);
        }
        last=[d,p];p=d;
      }
      groups.push(r);
      if(w.ranks.join(",")!==groups.join(",")||w.rows.length!==groups.length)return false;
      return groups.every((j,i)=>hnfApi.verifyHNF(w.order.slice(0,j).map(k=>U.map(row=>row[k])),w.rows[i]));
    }catch{return false}
  }
  function build(G,Z,n,limit=10000,suppliedReduction=null) {
    if(!hnfApi.validAction(G,Z,n))return {status:"invalid_action"};
    const reduction=suppliedReduction??api.reduce(G,limit);
    if(reduction.status!=="reduced")return {status:reduction.status};
    if(!api.verify(G,reduction))return {status:"invalid_reduction"};
    const {H,U,V}=reduction,A=mm(mm(V,Z),U);
    const blocks=components(A);
    if(blocks.some(b=>b.length!==n))return {status:"noncoordinate_flag",blocks:blocks.map(b=>b.length)};
    let order=[],dets=[],ranks=[0],remaining=blocks.slice(),prev=1n,last=null,probes=0;
    while(remaining.length){
      let best=-1,d=null;
      for(let j=0;j<remaining.length;j++){
        const I=order.concat(remaining[j]);
        if(!closed(A,I))continue;
        const q=det(principal(H,I));probes++;
        if(d===null||q<d){best=j;d=q}
      }
      if(best<0)throw Error("condensation graph has no sink");
      if(last!==null){
        const c=d*last[1]-last[0]*prev;
        if(c<0n)return {status:"decreasing_slope",probes};
        if(c>0n)ranks.push(order.length);
      }
      order.push(...remaining.splice(best,1)[0]);dets.push(d);
      last=[d,prev];prev=d;
    }
    ranks.push(order.length);
    const rows=ranks.map(j=>hnfApi.rowHNF(order.slice(0,j).map(k=>U.map(row=>row[k]))));
    const w={status:"certified",reduction,order,dets,ranks,rows,probes};
    if(!verify(G,Z,n,w))throw Error("certificate verification failed");
    return w;
  }
  function campaign(){
    let seed=369,checks=0,fixtures=0,certified=0,probes=0;
    const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
    const ck=x=>{if(!x)throw Error("assertion "+checks);checks++};
    const status={};
    for(const n of [1,2,4,8])for(const k of [2,3])for(let t=0;t<4;t++){
      const r=n*k,D=id(r).map(a=>a.map(()=>0n)),Z0=id(r).map(a=>a.map(()=>0n));
      const weights=Array.from({length:k},()=>BigInt(1+rand(4))).sort((a,b)=>a<b?-1:a>b?1:0);
      const F=id(r).map(a=>a.map(x=>2n*x));
      for(let b=0;b<k;b++)for(let i=0;i<n;i++){
        D[b*n+i][b*n+i]=weights[b];
        Z0[b*n+(i+1)%n][b*n+i]=i===n-1?-1n:1n;
        for(let c=b+1;c<k;c++)F[b*n+i][c*n+i]=BigInt((b+c+t)%3-1);
      }
      const G0=mm(mm(tr(F),D),F),B=id(r),V=id(r);
      for(let h=0;h<5;h++){
        const i=rand(r);let j=rand(r-1);if(j>=i)j++;
        const q=BigInt(rand(5)-2);
        for(let l=0;l<r;l++){B[l][j]+=q*B[l][i];V[i][l]-=q*V[j][l]}
      }
      ck(eq(mm(B,V),id(r)));
      const G=mm(mm(tr(B),G0),B),Z=mm(mm(V,Z0),B);
      const w=build(G,Z,n);fixtures++;status[w.status]=(status[w.status]||0)+1;
      if(w.status!=="certified"){ck(["noncoordinate_flag","decreasing_slope","budget_exhausted"].includes(w.status));continue}
      certified++;probes+=w.probes;ck(verify(G,Z,n,w));
      const expected=[0,...weights.flatMap((v,i)=>i===k-1||weights[i+1]!==v?[(i+1)*n]:[])];
      ck(w.ranks.join(",")===expected.join(","));
      // Independently known canonical stages in original coordinates.
      for(let i=0;i<expected.length;i++){
        const rows=Array.from({length:expected[i]},(_,j)=>V.map(row=>row[j]));
        ck(eq(w.rows[i].H,hnfApi.rowHNF(rows).H));
      }
      const bad={...w,dets:w.dets.map((x,i)=>i===0?x+1n:x)};
      ck(!verify(G,Z,n,bad));
      ck(!verify(G,Z,n,{...w,order:w.order.map((x,i)=>i===0?w.order[1]:x)}));
      const badZ=Z.map(r=>r.slice());badZ[0][0]++;
      ck(build(G,badZ,n).status==="invalid_action");
    }
    // A nonorthogonal two-block specimen; independent no-supplied-flag path.
    const G=[[4n,2n],[2n,10n]],Z=[[-1n,0n],[0n,-1n]];
    const w=build(G,Z,1);ck(w.status==="certified");ck(w.dets.join(",")==="4,36");
    ck(build(G,Z,1,0).status==="budget_exhausted");
    // A semistable hexagonal lattice cannot be certified by a strict rank-one flag.
    // Its first length square is 4, whereas the projected length square is 3.
    ck(build([[4n,2n],[2n,4n]],Z,1).status==="decreasing_slope");
    // In a dense action chart coordinate closure can force a larger SCC.
    ck(components([[0n,1n],[1n,1n]]).map(x=>x.length).join(",")==="2");
    return {fixtures,certified,status,checks,probes};
  }
  return {build,verify,components,campaign};
}
if(require.main===module){
  const api=require("./check_hyperfabric_exact_gram_reduction.js")();
  const hnf=require("./check_hyperfabric_module_filtration.js")(api);
  console.log(JSON.stringify(coordinateFlags(api,hnf).campaign()));
}
module.exports=coordinateFlags;
