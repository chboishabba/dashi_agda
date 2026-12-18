// Johl Brown / DASHI, ChatGPT-assisted. Classical strong lumpability and probabilistic bisimulation; #1598 statistical fibre and #1594 original recurrent weld. Explicit finite normalized kernels, common denominator 6. No model calibration or privacy claim.
function suite(){
 let seed=83369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ok=(b,m)=>{if(!b)throw Error(m)};
 function refine(O,K,c){let n=O.length,group=a=>{let M=new Map();return a.map(s=>{if(!M.has(s))M.set(s,M.size);return M.get(s)})},P=group(O),steps=0;
  for(;;){let m=Math.max(...P)+1,Q=group(P.map((b,i)=>JSON.stringify([b,...K[i].map((row,a)=>{if(row===null)return null;let v=Array(m).fill(0);row.forEach((w,j)=>v[P[j]]+=w);return [c[i][a],v]})])));steps++;if(Q.every((b,i)=>b===P[i]))return {P,steps};P=Q}
 }
 let counts={systems:0,states:0,pairChecks:0,quotientReads:0,rounds:0,coarseSplits:0,traceChecks:0};
 for(let k=0;k<700;k++){
  let n=2+rng(7),a=1+rng(3),O=Array.from({length:n},()=>rng(3)),K=Array.from({length:n},()=>Array.from({length:a},()=>{if(rng(5)===0)return null;let row=Array(n).fill(0);for(let t=0;t<6;t++)row[rng(n)]++;return row})),c=K.map(row=>row.map(()=>1+rng(3)));
  if(k%5===0){O[n-1]=O[0];K[n-1]=K[0].map(r=>r&&r.slice());c[n-1]=c[0].slice()}
  let {P,steps}=refine(O,K,c);counts.rounds+=steps;let m=Math.max(...P)+1;
  // Independent pair-elimination using current equivalence classes represented by pairs.
  let E=O.map(x=>O.map(y=>x===y));for(;;){let F=E.map(r=>r.slice()),changed=false;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(E[i][j]){let valid=true;for(let t=0;t<a;t++){let A=K[i][t],B=K[j][t];if((A===null)!==(B===null)||A&&c[i][t]!==c[j][t]){valid=false;break}if(A)for(let h=0;h<n;h++){let x=0,y=0;for(let l=0;l<n;l++)if(E[h][l]){x+=A[l];y+=B[l]}if(x!==y){valid=false;break}}if(!valid)break}if(!valid){F[i][j]=F[j][i]=false;changed=true}}E=F;if(!changed)break}
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){ok(E[i][j]===(P[i]===P[j]),"independent quotient");counts.pairChecks++;if(O[i]===O[j]&&P[i]!==P[j])counts.coarseSplits++}
  let reps=Array.from({length:m},(_,b)=>P.indexOf(b)),Q=reps.map(i=>K[i].map(row=>{if(!row)return null;let v=Array(m).fill(0);row.forEach((w,j)=>v[P[j]]+=w);return v}));
  for(let i=0;i<n;i++)for(let t=0;t<a;t++){let row=K[i][t],z=Q[P[i]][t];if(row){let v=Array(m).fill(0);row.forEach((w,j)=>v[P[j]]+=w);ok(v.every((x,j)=>x===z[j]),"transition mass");counts.quotientReads++}else ok(z===null,"availability")}
  // Killed trace on unavailable actions; integer unnormalized mass after common denominator 6 per step.
  let f=Array.from({length:m},()=>rng(5)),u=P.map(b=>f[b]),v=f.slice();
  for(let step=0;step<6;step++){let t=rng(a);u=K.map(row=>row[t]?row[t].reduce((s,w,j)=>s+w*u[j],0):0);v=Q.map(row=>row[t]?row[t].reduce((s,w,j)=>s+w*v[j],0):0);for(let i=0;i<n;i++){ok(u[i]===v[P[i]],"trace pullback");counts.traceChecks++}}
  counts.systems++;counts.states+=n;
 }
 return counts
}
console.log(JSON.stringify(suite(),null,2));
