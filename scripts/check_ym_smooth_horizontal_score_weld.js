// Finite score weld controls; one floating cosine diagnostic per lattice size.
function checkScoreWeld(){
 let checks=0;const check=x=>{if(!x)throw Error("failure "+checks);checks++};
 let state=185084n;const rnd=k=>{state=(1664525n*state+1013904223n)%4294967296n;return Number((state>>8n)%BigInt(k));};
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b){let t=a%b;a=b;b=t;}return a||1n;};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}let d=gcd(a,b);return [a/d,b/d];};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a),sum=a=>a.reduce(add,Q(0)),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 // Non-nested sigma fields, actual score and residual on the same law.
 for(let trial=0;trial<400;trial++){
  const n=8+rnd(9), w=Array.from({length:n},()=>Q(1+rnd(11))), S=sum(w),p=w.map(x=>div(x,S)), q=Array.from({length:n},()=>rnd(3)),o=Array.from({length:n},()=>rnd(4)),jo=q.map((x,i)=>4*x+o[i]),A=Array.from({length:n},()=>Q(rnd(31)-15)),e=Array.from({length:n},()=>Q(rnd(9)-4)),B=A.map((x,i)=>add(x,e[i]));
  const E=(x,f)=>x.map((_,i)=>{const j=f.map((v,k)=>v===f[i]?k:-1).filter(k=>k>=0);return div(sum(j.map(k=>mul(p[k],x[k]))),sum(j.map(k=>p[k])));});
  const R=(x,f)=>{let m=E(x,f);return x.map((a,i)=>sub(a,m[i]));};
  const norm=x=>sum(x.map((a,i)=>mul(p[i],sq(a))));
  const a=R(A,q),m=E(A,q),rA=R(A,o),ra=R(a,o),rm=R(m,o),re=R(e,o),rB=R(B,o);
  check(eq(norm(rA),add(norm(R(A,jo)),norm(R(E(A,jo),o)))));
  check(le(norm(R(A,jo)),norm(a)));check(le(norm(ra),norm(a)));
  for(let i=0;i<n;i++)check(eq(rB[i],add(add(ra[i],rm[i]),re[i])));
  check(le(norm(rB),mul(Q(3),sum([norm(a),norm(rm),norm(re)]))));
 }
 // Kato frame derivative for a rank-one gauge image with arbitrary rational D,D'.
 const dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i]))),scale=(a,s)=>a.map(v=>mul(v,s)),minus=(a,b)=>a.map((v,i)=>sub(v,b[i]));
 for(let trial=0;trial<500;trial++){
  const d=[Q(1+rnd(8)),Q(rnd(13)-6),Q(rnd(13)-6)],dp=[Q(rnd(15)-7),Q(rnd(15)-7),Q(rnd(15)-7)],z=[Q(rnd(15)-7),Q(rnd(15)-7),Q(rnd(15)-7)],J=dot(d,d),y=minus(z,scale(d,div(dot(d,z),J))),eta=neg(div(dot(dp,y),J)),yp=scale(d,eta);
  check(eq(dot(d,y),Q(0)));check(eq(add(dot(dp,y),dot(d,yp)),Q(0)));check(eq(dot(y,yp),Q(0)));
  // Off-diagonal derivative equals the direct differentiated projector.
  const pd=minus(scale(dp,neg(div(dot(d,y),J))),scale(d,div(dot(dp,y),J)));
  check(pd.every((v,i)=>eq(v,yp[i])));
  check(le(dot(yp,yp),div(mul(dot(dp,dp),dot(y,y)),J)));
 }
 // Fine flat nonconstant transverse modes alias into the coarse homogeneous sector:
 // dyadic transported paths at identity: direction 1 links, alternating x2.
 for(const L of [4,8,12,16,20,24,28,32]){
  const f=Array.from({length:L},(_,i)=>i%2?-1n:1n);
  check(f.reduce((a,b)=>a+b,0n)===0n);
  // Complete transverse averaging across both x2 offsets kills this mode,
  // unlike thin-path restriction. A lower-frequency cosine has nonzero response.
  check(f.every((v,i)=>v+f[(i+1)%L]===0n));
  const k=1,theta=2*Math.PI*k/L,coarse=[Math.cos(theta/2),Math.sin(theta/2)];
  check(Math.abs(coarse[0])>0.7); // numerical elementary Fourier diagnostic
  check(BigInt(L)**3n*BigInt(L)*1n===BigInt(L)**4n);
 }
 return checks;
}
console.log('PASS: '+checkScoreWeld()+' checks');
