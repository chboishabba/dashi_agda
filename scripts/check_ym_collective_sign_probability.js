// Exact finite probability controls: no continuum Wilson or iid claim.
function checkProbability(){
 let checks=0;const check=x=>{if(!x)throw Error("assert "+checks);checks++};
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b){const t=a%b;a=b;b=t;}return a||1n;};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("zero");const d=gcd(a,b);return [a/d,b/d];};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const sub=(a,b)=>add(a,Q(-b[0],b[1]));
 const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
 const div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
 const sq=a=>mul(a,a);const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];const eq=(a,b)=>le(a,b)&&le(b,a);
 const sum=x=>x.reduce(add,Q(0));const z=Q(0),one=Q(1);
 let state=8423n;const rnd=k=>{state=(1664525n*state+1013904223n)%4294967296n;return Number((state>>8n)%BigInt(k));};
 for(let t=0;t<512;t++){
  const n=2+rnd(6), rows=Array.from({length:n},(_,i)=>({a:BigInt(1+rnd(8)),b:BigInt(1+rnd(8)),f:[BigInt(rnd(19)-9),BigInt(rnd(19)-9)],g:[BigInt(rnd(19)-9),BigInt(rnd(19)-9)],q:i%2}));
  const S=rows.reduce((s,x)=>s+x.a*x.a+x.b*x.b,0n);
  const H=sum(rows.map(x=>Q(4n*x.a*x.a*x.b*x.b,(x.a*x.a+x.b*x.b)*S)));
  const A=sum(rows.map(x=>Q(2n*x.a*x.b,S)));
  check(le(sq(A),H));check(le(H,A));check(le(A,one));
  for(const c of [[1,0],[0,1],[1,1],[2,-3]]){
   const data=rows.map(x=>({...x,v:x.f.map((f,i)=>BigInt(c[0])*f+BigInt(c[1])*x.g[i])}));
   let V=z,R=z,B=z,weighted=z,unweighted=z;
   for(const q of [0,1]){
    const rr=data.filter(x=>x.q===q),mass=rr.reduce((s,x)=>s+x.a*x.a+x.b*x.b,0n);
    if(!mass)continue;
    const first=rr.reduce((s,x)=>s+x.a*x.a*x.v[0]+x.b*x.b*x.v[1],0n), second=rr.reduce((s,x)=>s+x.a*x.a*x.v[0]**2n+x.b*x.b*x.v[1]**2n,0n);
    V=add(V,sub(Q(second,S),Q(first*first,mass*S)));
    const pm=Q(first,mass);
    for(const x of rr){
     const a=x.a*x.a,b=x.b*x.b,d=x.v[0]-x.v[1];
     const mean=Q(a*x.v[0]+b*x.v[1],a+b);
     R=add(R,Q(a*b*d*d,(a+b)*S));
     B=add(B,mul(Q(a+b,S),sq(sub(mean,pm))));
     const h=Q(d*d,4n);
     weighted=add(weighted,mul(Q(4n*a*b,(a+b)*S),h));
     unweighted=add(unweighted,mul(Q(a+b,S),sq(h)));
    }
   }
   check(eq(V,add(R,B)));check(le(z,R));check(le(R,V));check(eq(R,weighted));check(le(sq(weighted),mul(H,unweighted)));
  }
 }
 // Sequential likelihoods: both outcomes have rational square roots.
 // Adaptive agreement/disagreement depends on the shared prefix.
 for(let trial=0;trial<160;trial++){
  const depth=6, data=Array.from({length:2**depth-1},()=>rnd(3)!==0);
  for(const m of [0,1,2,3,4,5,6]){
   let ag=0n,ab=0n,pb=0n,qb=0n,bridge=z;
   function visit(k,node,p,q,sqprod,n,br){
    if(k===depth){if(n>=m){ag+=sqprod;bridge=add(bridge,br);}else{ab+=sqprod;pb+=p;qb+=q;}return;}
    const diff=data[node],l=diff?24n:25n;
    for(let b=0;b<2;b++){
     const u=b?16n:9n,v=diff?(b?9n:16n):u,w=diff?12n:u;
     visit(k+1,node*2+1+b,p*u,q*v,sqprod*w,n+(diff?1:0),mul(br,Q(w,l)));
    }
   }
   visit(0,0,1n,1n,1n,0,one);
   const den=25n**BigInt(depth);
   check(le(Q(ag,den),Q(24n**BigInt(m),25n**BigInt(m))));
   check(ab*ab<=pb*qb);check(le(bridge,one));
   const diff=sub(Q(ag+ab,den),Q(24n**BigInt(m),25n**BigInt(m)));
   check(le(diff,z)||le(sq(diff),Q(pb*qb,den*den)));
  }
 }
 // Coherent rank-one score Gram: unit diagonal does not bound operator norm.
 for(let n=1;n<=32;n++){
  const x=Array(n).fill(1n),G=x.map(a=>x.map(b=>a*b));
  check(G.every((row,i)=>row[i]===1n));
  check(G.every(row=>row.reduce((a,b)=>a+b,0n)===BigInt(n)));
 }
 return checks;
}
console.log('PASS: '+checkProbability()+' exact rational/integer assertions');
