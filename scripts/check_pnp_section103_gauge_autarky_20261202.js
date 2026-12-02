// Section103: discovered renamable Horn gauges and maximal matching autarky projection.
function kernel(M,Two){
 const ck=(x,m)=>{if(!x)throw Error(m||"gauge autarky")},seq=n=>Array.from({length:n},(_,i)=>i);
 const norm=F=>F.map(c=>[...new Set(c)]).filter(c=>!c.some(l=>c.includes(-l)));
 function gauge(n,F,B){
  let G=[];for(let c of F)for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){B.pay();G.push([c[i],c[j]])}
  // Flip bit g: positive original literal becomes negative when g=1;
  // negative original literal becomes negative when g=0.
  let allowance=B.left,z=Two.solve(n,G,0,B);if(z.status!=="WITNESS")return {status:z.status==="UNKNOWN"?"UNKNOWN":"NONHORN"};
  let g=BigInt(z.witness),H=F.map(c=>c.map(l=>g>>BigInt(Math.abs(l)-1)&1n?-l:l));
  ck(H.every(c=>c.filter(l=>l>0).length<=1),"Horn gauge");
  let x=0n,changed=true,rounds=0;while(changed){changed=false;rounds++;for(let c of H){B.pay(1+c.length);if(c.some(l=>l<0&&!(x>>BigInt(-l-1)&1n)))continue;let p=c.find(l=>l>0);if(p===undefined)return {status:"HORN_EMPTY",gauge:String(g)};let m=1n<<BigInt(p-1);if(!(x&m)){x|=m;changed=true}}}
  x^=g;B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(M.valid(F,x));return {status:"WITNESS",witness:String(x),gauge:String(g),rounds}
 }
 function matching(n,F,B){
  let V=F.map(c=>[...new Set(c.map(l=>Math.abs(l)-1))]),C=seq(F.length).map(()=>-1),P=seq(n).map(()=>-1),visits=0;
  // Alternating augmenting path, implemented iteratively. Keep exact
  // original clause occurrence identities, even duplicates.
  for(let root=0;root<F.length;root++){
   let S=new Set([root]),Q=[root],pred=new Map(),end=-1;
   for(let j=0;j<Q.length&&end<0;j++)for(let v of V[Q[j]]){B.pay();visits++;if(pred.has(v))continue;pred.set(v,Q[j]);if(P[v]<0){end=v;break}if(!S.has(P[v])){S.add(P[v]);Q.push(P[v])}}
   while(end>=0){let c=pred.get(end),old=C[c];C[c]=end;P[end]=c;end=old}
  }
  let RC=new Set(),RV=new Set(),Q=[];for(let i=0;i<F.length;i++)if(C[i]<0){RC.add(i);Q.push(i)}
  for(let j=0;j<Q.length;j++)for(let v of V[Q[j]]){B.pay();if(RV.has(v))continue;RV.add(v);ck(P[v]>=0,"augmenting path");if(!RC.has(P[v])){RC.add(P[v]);Q.push(P[v])}}
  let fixed=new Map(),residual=[];for(let j=0;j<F.length;j++)if(RC.has(j))residual.push(F[j]);else{let v=C[j];ck(v>=0&&!RV.has(v));let l=F[j].find(l=>Math.abs(l)===v+1);fixed.set(v,Number(l>0))}
  // Verify autarky against every clause, not just matched pairs.
  for(let j=0;j<F.length;j++){B.pay(1+F[j].length);let touched=F[j].some(l=>fixed.has(Math.abs(l)-1));ck(!RC.has(j)===touched);if(touched)ck(F[j].some(l=>fixed.get(Math.abs(l)-1)===Number(l>0)))}
  let deficiency=C.filter(v=>v<0).length;ck(RC.size-RV.size===deficiency);
  return {residual,fixed:[...fixed],deficiency,coreClauses:RC.size,coreVariables:RV.size,visits}
 }
 function solve(n,input,r,B){
  ck(Number.isSafeInteger(n)&&n>=1&&Number.isSafeInteger(r)&&r>=0&&input.every(c=>c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)));
  const F=norm(input),cost=1+n+input.reduce((a,c)=>a+1+c.length,0);let stats={nodes:0,matching:0,autarkyClauses:0,autarkyVariables:0,gaugeCalls:0};
  function walk(F,k){
   B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));stats.nodes++;if(F.some(c=>!c.length))return null;if(!F.length)return 0n;
   let A=matching(n,F,B);stats.matching++;stats.autarkyClauses+=F.length-A.residual.length;stats.autarkyVariables+=A.fixed.length;
   let H=A.residual;stats.gaugeCalls++;let z=gauge(n,H,B);if(z.status==="UNKNOWN")throw new M.Refusal();
   let y=null;if(z.status==="WITNESS")y=BigInt(z.witness);else if(z.status==="HORN_EMPTY")return null;
   else if(k){ // complete search over all original single-variable deletions; no FPT claim
    for(let i of [...new Set(H.flat().map(Math.abs))])for(let b of [0,1]){B.pay(1+H.reduce((a,c)=>a+1+c.length,0));let l=b?i:-i,q=walk(H.filter(c=>!c.includes(l)).map(c=>c.filter(v=>v!==-l)),k-1);if(q!==null){let mask=1n<<BigInt(i-1);y=b?q|mask:q&~mask;break}if(y!==null)break}
   }
   if(y===null)return null;for(let [i,b] of A.fixed){let m=1n<<BigInt(i);y=b?y|m:y&~m}ck(M.valid(F,y),"merge");return y
  }
  try{B.pay(cost);let x=walk(F,r);if(x===null)return {status:"NO_VERIFIED_EXIT",stats,work:B.cap-B.left};B.pay(cost);ck(M.valid(input,x),"original");return {status:"WITNESS",witness:String(x),stats,work:B.cap-B.left}}
  catch(e){if(e instanceof M.Refusal)return {status:"UNKNOWN",stats,work:B.cap-B.left};throw e}
 }
 return {solve,gauge,matching,norm}
}
function campaign(K,M,Grid){
 const ck=(x,m)=>{if(!x)throw Error(m||"campaign")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=103370,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,gauges=0,autarkies=0,lifts=0,checks=0,rows=[];
 for(let n=1;n<=7;n++)for(let t=0;t<40;t++){let F=K.norm(seq(rnd(10)).map(()=>seq(rnd(4)).map(()=> (rnd(2)?1:-1)*(1+rnd(n))))),S=seq(2**n).map(BigInt).filter(x=>M.valid(F,x));
  let g=K.gauge(n,F,new M.Work(1000000)),exists=seq(2**n).some(x=>F.every(c=>c.filter(l=>Number(l>0)!==((x>>(Math.abs(l)-1))&1)).length<=1));
  ck((g.status!=="NONHORN")===exists&&g.status!=="UNKNOWN");if(exists){gauges++;ck((g.status==="WITNESS")===!!S.length);if(g.status==="WITNESS")ck(M.valid(F,BigInt(g.witness)))}
  let A=K.matching(n,F,new M.Work(1000000)),md=0;for(let j=0;j<2**F.length;j++){let C=F.filter((c,i)=>j>>i&1);md=Math.max(md,C.length-new Set(C.flat().map(Math.abs)).size)}ck(md===A.deficiency);
  if(A.fixed.length)autarkies++;for(let x of seq(2**n).map(BigInt)){if(!M.valid(A.residual,x))continue;for(let [i,b] of A.fixed){let m=1n<<BigInt(i);x=b?x|m:x&~m}ck(M.valid(F,x));lifts++}
  for(let r of [0,1]){let z=K.solve(n,F,r,new M.Work(3000000));if(z.status==="WITNESS")ck(M.valid(F,BigInt(z.witness)));if(S.length&&exists)ck(z.status==="WITNESS");checks++}fixtures++;
 }
 for(let k of [9,18,36,72]){let n=k*k,F=Grid.source(k),g=0n;for(let i=0;i<n;i++)if(rnd(2))g|=1n<<BigInt(i);
  F=F.map(c=>c.map(l=>g>>BigInt(Math.abs(l)-1)&1n?-l:l));let z=K.solve(n,F,0,new M.Work(100000000));ck(z.status==="WITNESS"&&M.valid(F,BigInt(z.witness)),JSON.stringify({k,z}));rows.push({k,n,clauses:F.length,work:z.work,stats:z.stats})}
 return {fixtures,gauges,autarkies,lifts,checks,rows}
}
module.exports=kernel;module.exports.campaign=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(kernel(M,require('./check_pnp_section101_weak_backdoor_20261202.js')(M)),M,require('./check_pnp_section102_grid_depth_20261202.js')(M)),null,2))}
