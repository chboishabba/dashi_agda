// Section79: same-source width separation. Existing mixed kernel, no proposed rows.
function campaign(K) {
  const ck=(p,m)=>{if(!p)throw Error(m||"assert")};
  const {solve,verify,Work,clauses,valid}=K;
  const cap=80000000, rows=[], compactRows=[];
  // h plus k variables, then two nonlinear coordinates. x_i xor x_j xor h = rhs.
  // Only the source generator knows the offsets. The solver receives literal CNF.
  function source(k,h0,odd) {
    const n=k+3,F=[],offset=i=>i%2;
    for(let i=2;i<=k+1;i++)for(let j=i+1;j<=k+1;j++)
      F.push(...clauses([1,i,j],h0^offset(i)^offset(j)^Number(odd&&i===2&&j===3)));
    F.push([2,k+2,k+3]);
    return {n,F};
  }
  function count(x){let z=0;for(;x;x>>=1n)z+=Number(x&1n);return z}
  let sourceChecks=0,exhaustive=0,projectionChecks=0,replays=0,tamper=0,compactReplays=0;
  for(const k of [4,5,8,12,16,24,32,48,64])for(const h0 of [0,1])for(const odd of [false,true]){
    const {n,F}=source(k,h0,odd);
    const E=new Set();
    for(const c of F)for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){
      const a=Math.abs(c[i]),b=Math.abs(c[j]);E.add([Math.min(a,b),Math.max(a,b)].join(":"));
    }
    for(let i=1;i<=k+1;i++)for(let j=i+1;j<=k+1;j++){ck(E.has(i+":"+j),"literal clique");sourceChecks++;}
    // Exact 3-coordinate chart: t=x_2; a,b original nonlinear coordinates.
    const reopen=y=>{
      let x=BigInt(h0);
      for(let i=2;i<=k+1;i++)x|=BigInt((y&1)^(i%2))<<BigInt(i-1);
      x|=BigInt(y>>1&1)<<BigInt(k+1);
      x|=BigInt(y>>2&1)<<BigInt(k+2);
      return x;
    };
    for(let y=0;y<8;y++){
      ck(valid(F,reopen(y))===(!odd&&y!==0),"chart admission");
      projectionChecks++;
    }
    if(k<=8){
      const expected=new Set(Array.from({length:7},(_,i)=>String(reopen(i+1))));
      for(let x=0n;x<(1n<<BigInt(n));x++){
        ck(valid(F,x)===(!odd&&expected.has(String(x))),"full original cube");
        exhaustive++;
      }
    }
    const q=solve(n,F,cap);
    if(q.status==="WITNESS"){
      ck(!odd&&valid(F,BigInt(q.witness)),"original witness");
      ck(Number(BigInt(q.witness)&1n)===h0,"forced hub");
    }else if(q.status==="EMPTY"){
      ck(odd,"unexpected empty");
      ck(verify(n,F,q.receipt,new Work(cap)),"independent replay");
      replays++;
      if(k===4&&h0===0){
        const damaged=F.slice(1);
        ck(!verify(n,damaged,q.receipt,new Work(cap)),"missing source clause");
        tamper++;
      }
    }else ck(q.status==="UNKNOWN","status");
    const c=K.compactSolve(n,F,cap);
    ck(c.status===(odd?"EMPTY":"WITNESS"),"compact answer");
    if(odd){ck(verify(n,F,c.receipt,new Work(cap)),"compact replay");compactReplays++;}
    else ck(valid(F,BigInt(c.witness)),"compact original witness");
    compactRows.push({k,h0,odd,status:c.status,work:c.work,compression:c.compression,stats:c.stats});
    rows.push({k,n,clauses:F.length,clique:k+1,treewidthLower:k,affineRank:odd?null:k,
      residualDimension:odd?null:3,h0,odd,status:q.status,stats:q.stats,work:q.work});
  }
  ck(count(7n)===3);
  ck(solve(3,[[1,2,3]],0).status==="UNKNOWN");
  let seed=36979, random=0, points=0;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  for(let i=0;i<160;i++){
    const n=1+rand(7),F=K.seq(rand(10)).map(()=>K.seq(rand(5)).map(()=>{const v=1+rand(n);return rand(2)?v:-v}));
    if(n>=3&&i%3===0)F.push(...clauses([1,2,3],rand(2)));
    let truth=false;
    for(let x=0;x<1<<n;x++){const sat=valid(F,BigInt(x));truth=truth||sat;points++}
    const q=K.compactSolve(n,F,cap);
    ck(q.status===(truth?"WITNESS":"EMPTY"),"random");
    if(truth)ck(valid(F,BigInt(q.witness)),"random witness");
    else ck(verify(n,F,q.receipt,new Work(cap)),"random replay");
    random++;
  }
  ck(K.compactSolve(3,[[1,2,3]],0).status==="UNKNOWN","budget");
  return {status:"PASS",sourceChecks,exhaustive,projectionChecks,replays,tamper,rows,compactRows,compactReplays,random,points};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));}
