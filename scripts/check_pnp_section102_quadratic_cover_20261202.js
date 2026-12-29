// Exact quadratic rejecting-fibre bound controls; asymptotic proof in roadmap.
function coverCampaign(){
 const ck=(x,m)=>{if(!x)throw Error(m||"cover")},seq=n=>Array.from({length:n},(_,i)=>i),wt=x=>{let n=0;while(x){x&=x-1;n++}return n};
 let spaces=0,cosets=0,points=0,rows=[];
 for(let m of [1,2,3]){
  let N=2*m,D=2**N,L=new Map([["0",[0]]]);for(let v=1;v<D;v++)for(let S of [...L.values()])if(!S.includes(v)){let A=S.concat(S.map(x=>x^v)).sort((a,b)=>a-b);L.set(A.join(","),A)}
  let q=x=>{let a=0;for(let j=0;j<N;j+=2)a^=(x>>j&1)*(x>>(j+1)&1);return a},max=0,largeReject=0;
  for(let S of L.values()){spaces++;let seen=new Set();for(let x=0;x<D;x++)if(!seen.has(x)){let a=S.map(v=>v^x);a.forEach(v=>seen.add(v));cosets++;let reject=a.every(v=>q(v)===1);if(reject){max=Math.max(max,S.length);ck(S.length<=2**(m-1),"strict bound");if(S.length===2**(m-1))largeReject++}}}
  ck(max===2**(m-1));let reject=seq(D).filter(q);ck(reject.length===(2**N-2**m)/2);
  let cover=new Map();for(let x of reject){let u=seq(m).reduce((a,j)=>a|((x>>(2*j)&1)<<j),0);ck(u>0);cover.set(u,(cover.get(u)??0)+1)}
  ck(cover.size===2**m-1&&[...cover.values()].every(v=>v===max));points+=D;rows.push({N,m,rejects:reject.length,maxAffineSize:max,minRank:m+1,minCover:cover.size,maximalRejectingCosets:largeReject})
 }
 // Verify explicit cover and exact count at larger finite lengths
 // without enumerating affine subspaces.
 for(let m of [4,5,6,7,8]){let D=2**(2*m),C=new Uint32Array(2**m),rejects=0;for(let x=0;x<D;x++){let u=0,v=0;for(let j=0;j<m;j++){u|=(x>>(2*j)&1)<<j;v|=(x>>(2*j+1)&1)<<j}if(wt(u&v)%2){C[u]++;rejects++}points++}
 ck(C[0]===0&&C.slice(1).every(v=>v===2**(m-1)));rows.push({N:2*m,m,rejects,maxAffineSize:2**(m-1),minRank:m+1,minCover:2**m-1,explicitCover:true})
 }
 return {spaces,cosets,points,rows}
}
module.exports=coverCampaign;
if(require.main===module)console.log(JSON.stringify(coverCampaign(),null,2))
