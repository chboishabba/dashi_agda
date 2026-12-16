// Johl Brown / DASHI, ChatGPT-assisted. Pass83 cached constrained inverse and rank-one tangent update; adapted from pass81. Classical constrained quadratic KKT; pass79/80 original balanced potential chart. Exact rational synthetic controls.
function suite(){
 let seed=81369;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ok=(x,m)=>{if(!x)throw Error(m)};
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a};
 function Q(n,d=1n){n=BigInt(n);d=BigInt(d);ok(d!==0n,"zero denominator");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),Q(0));
 function rref(M,n){let a=M.map(r=>r.slice()),rank=0,piv=[];for(let j=0;j<n&&rank<a.length;j++){let k=a.findIndex((r,i)=>i>=rank&&r[j][0]);if(k<0)continue;[a[k],a[rank]]=[a[rank],a[k]];let z=a[rank][j];a[rank]=a[rank].map(x=>div(x,z));for(let i=0;i<a.length;i++)if(i!==rank&&a[i][j][0]){let v=a[i][j];a[i]=a[i].map((x,h)=>sub(x,mul(v,a[rank][h])))}piv.push(j);rank++}return {a,rank,piv}}
 const basis=Array.from({length:6},(_,j)=>Array.from({length:9},(_,i)=>Math.floor(i/3)===Math.floor(j/2)?(i%3===j%2?1:i%3===2?-1:0):0));
 const A=[];for(let g=0;g<3;g++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)A.push(basis.map(b=>Q(b[3*g+i]-b[3*((g+1)%3)+j])));
 function repair(locks,d,w){
   let r=rref(locks.map((i,j)=>[...A[i],d[j]]),6);
   if(r.a.slice(r.rank).some(row=>row[6][0]))return null;
   let B=r.a.slice(0,r.rank).map(row=>row.slice(0,6)),h=r.a.slice(0,r.rank).map(row=>row[6]),G=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>A.reduce((s,a,k)=>add(s,mul(w[k],mul(a[i],a[j]))),Q(0))));
   let m=6+B.length,K=G.map((row,i)=>[...row,...B.map(b=>b[i]),Q(0)]).concat(B.map((row,i)=>[...row,...Array(B.length).fill(Q(0)),h[i]]));
   let z=rref(K,m);ok(z.rank===m,"KKT invertibility");let p=z.a.slice(0,6).map(row=>row[m]),lambda=z.a.slice(6).map(row=>row[m]);
   ok(locks.every((e,i)=>eq(dot(A[e],p),d[i])),"original locks");
   for(let i=0;i<6;i++)ok(eq(add(dot(G[i],p),dot(B.map(row=>row[i]),lambda)),Q(0)),"stationarity");
   return {p,energy:dot(p,G.map(row=>dot(row,p))),G,B,r}
 }
 let counts={sequences:0,updates:0,independent:0,redundant:0,refusals:0,projectorChecks:0};
 for(let k=0;k<80;k++){
 let ids=Array.from({length:27},(_,i)=>i);for(let i=26;i>0;i--){let j=rng(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}
 let p0=Array.from({length:6},()=>Q(rng(11)-5,rng(4)+1)),w=A.map(()=>Q(1+rng(5),1+rng(3))),z=repair([],[],w),G=z.G,inv=rref(G.map((row,i)=>[...row,...Array.from({length:6},(_,j)=>Q(Number(i===j)))]),6).a.map(row=>row.slice(6)),P=inv,p=Array(6).fill(Q(0)),locks=[],d=[];
 for(let e of ids){let v=P.map(row=>dot(row,A[e])),sigma=dot(A[e],v),target=dot(A[e],p0),delta=sub(target,dot(A[e],p));ok(sigma[0]>=0n,"PSD");
 if(sigma[0]){counts.independent++;p=p.map((x,i)=>add(x,mul(v[i],div(delta,sigma))));P=P.map((row,i)=>row.map((x,j)=>sub(x,div(mul(v[i],v[j]),sigma))))}
 else{counts.redundant++;ok(!delta[0]&&v.every(x=>!x[0]),"dependent");let bad=repair([...locks,e],[...d,add(target,Q(1))],w);ok(bad===null,"inconsistent fresh");counts.refusals++}
 locks.push(e);d.push(target);let fresh=repair(locks,d,w);ok(fresh&&p.every((x,i)=>eq(x,fresh.p[i])),"fresh optimum");counts.updates++;
 // Independent operator identity PGP=P, symmetry and all original locks annihilated.
 for(let i=0;i<6;i++){ok(locks.every(e=>!dot(A[e],P[i])[0]),"annihilation");for(let j=0;j<6;j++){ok(eq(P[i][j],P[j][i]),"symmetry");let g=G.map(row=>dot(row,P[j]));ok(eq(dot(P[i],g),P[i][j]),"PGP");counts.projectorChecks++}}
 }
 ok(P.every(row=>row.every(x=>!x[0])),"fully locked");counts.sequences++;
 }
 return counts
}
console.log(JSON.stringify(suite(),null,2));
