// Johl Brown / DASHI, ChatGPT-assisted. Pass82 incremental protected lock update via retained KKT tangent; adapted from pass81. Classical constrained quadratic KKT; pass79/80 original balanced potential chart. Exact rational synthetic controls.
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
 let counts={cases:0,admitted:0,refused:0,variationChecks:0,updates:0,dependent:0,contradictions:0,independent:0};
function update(z,e,d){
 let B=z.B,G=z.G,m=6+B.length,K=G.map((row,i)=>[...row,...B.map(b=>b[i]),A[e][i]]).concat(B.map(row=>[...row,...Array(B.length).fill(Q(0)),Q(0)]));
 let f=rref(K,m);ok(f.rank===m,"direction KKT");let v=f.a.slice(0,6).map(row=>row[m]),s=dot(A[e],v),delta=sub(d,dot(A[e],z.p));
 ok(B.every(row=>!dot(row,v)[0]),"old locks");
 if(!s[0]){ok(v.every(a=>!a[0]),"zero tangent");if(delta[0]){counts.contradictions++;return null}counts.dependent++;return z.p}
 ok(s[0]>0n&&eq(s,dot(v,G.map(row=>dot(row,v)))),"positive tangent");
 counts.independent++;let p=z.p.map((a,i)=>add(a,mul(v[i],div(delta,s))));
 ok(eq(dot(p,G.map(row=>dot(row,p))),add(z.energy,div(mul(delta,delta),s))),"exact energy increment");return p
}
 for(let k=0;k<560;k++){let ids=Array.from({length:27},(_,i)=>i);for(let i=26;i>0;i--){let j=rng(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}let locks=ids.slice(0,k%28),p=Array.from({length:6},()=>Q(rng(11)-5,rng(4)+1)),d=k%2?locks.map(i=>dot(A[i],p)):locks.map(()=>Q(rng(7)-3)),w=A.map(()=>Q(1+rng(5),1+rng(3))),z=repair(locks,d,w);counts.cases++;if(!z){ok(k%2===0,"generated compatible");counts.refused++;continue}counts.admitted++;if(locks.length<27){let e=ids[locks.length];for(let target of [dot(A[e],p),add(dot(A[e],z.p),Q(1)),dot(A[e],z.p)]){counts.updates++;let q=update(z,e,target),fresh=repair([...locks,e],[...d,target],w);ok(Boolean(q)===Boolean(fresh),"fresh feasibility");if(q)ok(q.every((v,i)=>eq(v,fresh.p[i])),"fresh optimum")}}
   for(let j=0;j<6;j++)if(!z.r.piv.includes(j)){let v=Array(6).fill(Q(0));v[j]=Q(1);z.r.piv.forEach((i,h)=>v[i]=neg(z.r.a[h][j]));ok(locks.every(e=>!dot(A[e],v)[0]),"tangent");let q=z.p.map((a,i)=>add(a,v[i])),energy=dot(q,z.G.map(row=>dot(row,q))),gain=dot(v,z.G.map(row=>dot(row,v)));ok(gain[0]>0n&&eq(energy,add(z.energy,gain)),"strict Pythagoras");counts.variationChecks++}
 }
 return counts
}
console.log(JSON.stringify(suite(),null,2));
