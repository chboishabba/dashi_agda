// Exact finite temporal-anchor controls; Z2 twisted product chains, not continuous Yang–Mills.
function checkAnchor(){
let ncheck=0;const check=(v)=>{if(!v)throw Error("failed "+ncheck);ncheck++};
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){const t=a%b;a=b;b=t;}return a||1n};
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("zero denominator");const d=gcd(a,b);return [a/d,b/d]};
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>add(a,Q(-b[0],b[1])),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),abs=a=>Q(a[0]<0n?-a[0]:a[0],a[1]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),sum=a=>a.reduce(add,Q(0)),pow=(a,n)=>Array.from({length:n}).reduce(x=>mul(x,a),Q(1));
const bit=(v,j)=>((v>>j)&1)?1n:-1n;
const N=6,states=1<<N;
for(const [u,v] of [[2n,1n],[3n,2n],[4n,1n],[5n,4n],[6n,1n],[7n,6n]]){
 const r=Q(u-v,u+v),eps=pow(r,2),epsN=pow(r,N);
 const trans=(a,b)=>a===b?u:v;
 const rows=[];
 for(const tx of [-1n,1n])for(const ty of [-1n,1n]){
  const weight=(x,t)=>{let w=1n;for(let i=0;i<N-1;i++)w*=trans(bit(x,i),bit(x,i+1));return w*trans(bit(x,N-1),t*bit(x,0));};
  const wx=Array.from({length:states},(_,x)=>weight(x,tx)),wy=Array.from({length:states},(_,y)=>weight(y,ty));
  const zx=wx.reduce((a,b)=>a+b,0n),zy=wy.reduce((a,b)=>a+b,0n);
  check(zx===(u+v)**BigInt(N)+tx*(u-v)**BigInt(N));check(zy===(u+v)**BigInt(N)+ty*(u-v)**BigInt(N));
  // Exact one-link two-window density relative to product open segment reference.
  const agg=new Map();for(let x=0;x<states;x++){const key=[bit(x,0),bit(x,1),bit(x,3),bit(x,4)].join(",");agg.set(key,(agg.get(key)||0n)+wx[x]);}
  for(const [key,w] of agg){const [a,b,c,d]=key.split(",").map(BigInt);const ratio=div(Q(w,zx),Q(trans(a,b)*trans(c,d),4n*(u+v)**2n));const expected=div(mul(add(Q(1),mul(Q(b*c),eps)),add(Q(1),mul(Q(d*tx*a),eps))),add(Q(1),mul(Q(tx),epsN)));check(eq(ratio,expected));check(le(abs(sub(ratio,Q(1))),div(add(add(mul(Q(2),eps),mul(eps,eps)),epsN),sub(Q(1),epsN))));}
  for(let x=0;x<states;x++)for(let y=0;y<states;y++){
   // Two local-window tests, including mixed link products and adjacent-time contacts.
   const f=bit(x,0)*bit(y,0)+bit(x,0)*bit(x,1);
   const g=bit(x,3)*bit(y,4)-bit(y,3)*bit(y,4);
   rows.push({tx,ty,x,y,f,g,w:wx[x]*wy[y]});
  }
 }
 const Z=rows.reduce((s,x)=>s+x.w,0n);
 const means=(mask)=>{const groups=new Map();for(const row of rows){const k=[row.tx,row.ty,mask&1?row.x:0,mask&2?row.y:0].join(",");let a=groups.get(k)||[0n,0n,0n];a[0]+=row.w;a[1]+=row.w*row.f;a[2]+=row.w*row.g;groups.set(k,a);}
 let cross=Q(0),mf=Q(0),mg=Q(0);for(const [w,f,g] of groups.values()){cross=add(cross,Q(f*g,w*Z));mf=add(mf,Q(f,Z));mg=add(mg,Q(g,Z));}return sub(cross,mul(mf,mg));};
 // Uniform two-link density error: telescoping product with bounded ratio.
 const e1=div(add(add(mul(Q(2),eps),mul(eps,eps)),epsN),sub(Q(1),epsN));
 const e2=add(mul(Q(2),e1),mul(e1,e1));
 // Conditional predictors bounded by 2; an intentionally loose
 // covariance cap from replacing both windows by independent open chains.
 const cap=mul(Q(40),e2);
 const cs=[0,1,2,3].map(means);
 for(const c of cs)check(le(abs(c),cap));
 for(const order of [[0,1,3],[0,2,3]]){const inc=order.slice(1).map((m,i)=>sub(cs[m],cs[order[i]]));check(eq(sum(inc),sub(cs[3],cs[0])));for(const x of inc)check(le(abs(x),mul(Q(2),cap)));}
}
for(let n=2n;n<=40n;n++){const y=pow(Q(n*n-1n,n*n),Number(n)),f=div(mul(sub(Q(1),y),sub(Q(1),y)),y);check(le(f,Q(2n,n*n)));}return ncheck;
}
console.log('PASS: '+checkAnchor()+' exact assertions');
