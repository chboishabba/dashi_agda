// DASHI / Johl Brown: common Coxeter golden projection and phase-action audit.
// Classical E8/Coxeter and Elser-Sloane model-set geometry retain prior art.
// Reuses existing exceptional_e8_centralizer_transport.py matrices. Finite checks only.
function audit(source,details=false){
const assert=(x,msg)=>{if(!x)throw Error(msg)}, mod=x=>((x%3)+3)%3;
const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const mm=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,v,k)=>s+v*b[k][j],0)));
const plus=(a,b)=>a.map((r,i)=>r.map((v,j)=>v+b[i][j]));
const scale=(a,k)=>a.map(r=>r.map(v=>v*k));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pow=(a,n)=>{let x=eye(a.length);while(n--)x=mm(a,x);return x};
const tr=a=>a.map((r,i)=>r[i]).reduce((a,b)=>a+b,0);
const m3=a=>a.map(r=>r.map(mod));
const vec=(a,v)=>mm(a,v.map(x=>[x])).map(r=>r[0]);
const key=v=>v.join(",");
const edges=Array.from(source.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g),m=>[+m[1],+m[2]]);
assert(edges.length===7,"source edges");
const readMat=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]"));
const U=readMat("U"),R=readMat("R"),I=eye(8),G=scale(I,2);
for(const [i,j] of edges)G[i][j]=G[j][i]=-1;
const S=I.map((_,i)=>I.map((r,j)=>r.map((v,k)=>v-(i===j?G[i][k]:0))));
const c=S.reduce((x,s)=>mm(s,x),I),w=pow(c,10),g=pow(c,6),A=plus(g,pow(g,4));
assert(eq(pow(c,30),I)&&eq(plus(plus(pow(w,2),w),I),scale(I,0)),"C30/C3");
assert(eq(plus(plus(mm(A,A),A),scale(I,-1)),scale(I,0)),"golden polynomial");
assert(tr(A)===-4,"4+4 eigenspaces");
assert(eq(mm(A,w),mm(w,A)),"C3 commutes");
assert(eq(m3(mm(U,R)),eye(4))&&eq(m3(mm(U,w)),U),"quotient");
const B=m3(mm(mm(U,g),R));
assert(eq(m3(mm(U,g)),m3(mm(B,U))),"C5 quotient");
assert(eq(m3(pow(B,5)),eye(4)),"quotient order 5");
const roots=new Map(),seed=I[0],queue=[seed];roots.set(key(seed),seed);
for(let k=0;k<queue.length;k++)for(const s of S){let v=vec(s,queue[k]);if(!roots.has(key(v))){roots.set(key(v),v);queue.push(v)}}
assert(roots.size===240,"root count");
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
const counts={},classes=new Map();
for(const r of roots.values()){
 assert(dot(r,vec(G,r))===2,"norm");
 const m=dot(r,vec(G,vec(A,r)));counts[m]=(counts[m]||0)+1;
 let q=key(vec(U,r).map(mod));if(!classes.has(q))classes.set(q,[]);classes.get(q).push(r);
}
assert(Object.keys(counts).length===2&&counts[0]===120&&counts[-2]===120,"golden shells");
assert(classes.size===80&&[...classes.values()].every(a=>a.length===3),"ternary fibres");
let fixed=0;for(const q of classes.keys()){const v=q.split(",").map(Number);if(key(vec(B,v).map(mod))===q)fixed++}
assert(fixed===0,"C5 no fixed nonzero quotient");
const native=Array.from({length:243},(_,n)=>Array.from({length:5},(_,i)=>Math.floor(n/3**i)%3)), diag=x=>x.every(v=>v===x[0]), rot=x=>[...x.slice(1),x[0]], neg=x=>x.map(v=>mod(-v)), shift=x=>x.map(v=>mod(v+1));
let ordinaryCommutations=0;
for(const x of native)if(key(neg(shift(x)))===key(shift(neg(x))))ordinaryCommutations++;
assert(ordinaryCommutations===0,"native affine C3 obstruction");
const relative=native.filter(x=>!diag(x)), byNative=new Map(relative.map(x=>[key(x),x]));
// Mean-centred base; C5 and sign commute. C10 orbit gives an oriented phase.
const mean=x=>mod(2*x.reduce((a,b)=>a+b,0)), base=x=>x.map(v=>mod(v-mean(x)));
const bases=new Map(relative.map(x=>[key(base(x)),base(x)])), ori=new Map();
for(const v of bases.values()){if(ori.has(key(v)))continue;let z=v;for(let i=0;i<5;i++){assert(!ori.has(key(z))&&!ori.has(key(neg(z))),"free C10 base");ori.set(key(z),1);ori.set(key(neg(z)),2);z=rot(z)}assert(eq(z,v),"rotation")}
const tau=x=>x.map(v=>mod(v+ori.get(key(base(x)))));
const tOrbit=new Map(),rOrbit=new Map(),encode=new Map();
for(const x of relative){if(tOrbit.has(key(x)))continue;const o=[];let y=x;for(let i=0;i<30;i++){assert(!tOrbit.has(key(y)),"native C30 free");tOrbit.set(key(y),true);o.push(y);y=neg(rot(tau(y)))}assert(eq(y,x),"native orbit closure");encode.set(key(x),o)}
for(const x of roots.values()){if(rOrbit.has(key(x)))continue;const o=[];let y=x;for(let i=0;i<30;i++){assert(!rOrbit.has(key(y)),"root C30 free");rOrbit.set(key(y),true);o.push(y);y=vec(w,vec(g,y)).map(v=>-v)}assert(eq(y,x),"root orbit closure");}
assert(encode.size===8&&rOrbit.size===240&&ori.size===80,"joint C30");
for(const x of relative){assert(eq(tau(rot(x)),rot(tau(x)))&&eq(tau(neg(x)),neg(tau(x)))&&eq(tau(tau(tau(x))),x),"twisted phase laws")}

 // An independently linear base intertwiner: cyclic vector basis on mean-zero T5.
 const tSeed=[1,2,0,0,0], uSeed=[1,0,0,0], tb=[],ub=[];
 let t=tSeed,u=uSeed;
 for(let i=0;i<4;i++){tb.push(t);ub.push(u);t=rot(t);u=vec(B,u).map(mod)}
 const baseMap=new Map(),coeffs=Array.from({length:81},(_,n)=>Array.from({length:4},(_,i)=>Math.floor(n/3**i)%3));
 for(const a of coeffs){
  const lin=cols=>cols[0].map((_,j)=>mod(a.reduce((s,v,i)=>s+v*cols[i][j],0)));
  const x=key(lin(tb)),y=lin(ub);
  assert(!baseMap.has(x),"native cyclic basis");baseMap.set(x,y);
 }
 assert(new Set([...baseMap.values()].map(key)).size===81,"quotient linear bijection");
 for(const [k,y] of baseMap){const x=k.split(",").map(Number);
  assert(eq(baseMap.get(key(rot(x))),vec(B,y).map(mod)),"linear C5");
  assert(eq(baseMap.get(key(neg(x))),neg(y)),"linear sign");
 }
 // Match each oriented native C30 orbit to the E8 orbit with the same quotient base.
 const forward=new Map(),backward=new Map();
 for(const o of encode.values()){
  const q=baseMap.get(key(base(o[0]))),fibre=classes.get(key(q));
  assert(fibre&&fibre.length===3,"matched fibre");
  let r=fibre.slice().sort((a,b)=>key(a).localeCompare(key(b)))[0];
  for(const x of o){
   assert(!forward.has(key(x))&&!backward.has(key(r)),"joint chart injective");
   forward.set(key(x),r);backward.set(key(r),x);
   assert(eq(vec(U,r).map(mod),baseMap.get(key(base(x)))),"quotient commutes");
   r=vec(w,vec(g,r)).map(v=>-v);
  }
 }
 assert(forward.size===240&&backward.size===240,"joint chart bijection");
 for(const x of relative){const r=forward.get(key(x));
  assert(eq(forward.get(key(tau(x))),vec(w,r)),"phase intertwines");
  assert(eq(forward.get(key(rot(x))),vec(g,r)),"rotation intertwines");
  assert(eq(forward.get(key(neg(x))),r.map(v=>-v)),"antipode intertwines");
  assert(eq(backward.get(key(r)),x),"inverse");
 }
 const D=plus(I,scale(w,-1)),F=plus(I,A);
 assert(eq(mm(D,D),scale(w,-3)),"ramified Eisenstein square");
 assert(eq(mm(F,A),I)&&eq(mm(F,D),mm(D,F)),"golden unit and refinement commute");


 // Fibonacci and imaginary structure on the SAME lattice. Integer arithmetic.
 const transpose=a=>a[0].map((_,i)=>a.map(r=>r[i]));
 const K=plus(w,scale(pow(w,2),-1));
 assert(eq(mm(K,K),scale(I,-3)),"imaginary square");
 assert(eq(mm(transpose(K),G),scale(mm(G,K),-1)),"imaginary skew-adjoint");
 assert(eq(mm(K,F),mm(F,K)),"imaginary/golden commutation");
 assert(eq(mm(transpose(D),mm(G,D)),scale(G,3)),"refinement similarity");
 assert(eq(mm(F,F),plus(F,I)),"Fibonacci polynomial");
 let a=1,b=0;
 for(let n=1;n<=12;n++){
  assert(eq(pow(F,n),plus(scale(F,a),scale(I,b))),"Fibonacci operator recurrence");
  [a,b]=[a+b,a];
 }
 const modMat=(a,m)=>a.map(r=>r.map(v=>((v%m)+m)%m));
 const orderMod=(M,m,limit)=>{let a=I;for(let k=1;k<=limit;k++){a=modMat(mm(a,M),m);if(eq(a,I))return k}throw Error("order bound")};
 const orders=[1,2,3,4,5].map(k=>orderMod(F,3**k,8*3**(k-1)));
 assert(eq(orders,[8,24,72,216,648]),"Fibonacci adic periods");
 assert(eq(plus(pow(F,8),scale(I,-1)),scale(plus(scale(F,7),scale(I,4)),3)),"exact lifting identity");
 // Rational cyclotomic algebra generated by w and g has rank eight.
 const cols=[];for(let i=0;i<2;i++)for(let j=0;j<4;j++)cols.push(mm(pow(w,i),pow(g,j)).flat());
 const rankMod=(rows,p)=>{let a=rows.map(r=>r.map(x=>((x%p)+p)%p)),r=0;for(let j=0;j<a[0].length&&r<a.length;j++){let k=a.findIndex((row,i)=>i>=r&&row[j]!==0);if(k<0)continue;[a[r],a[k]]=[a[k],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let i=r+1;i<a.length;i++){let q=a[i][j];a[i]=a[i].map((x,k)=>((x-q*a[r][k])%p+p)%p)}r++}return r};
 assert(rankMod(cols,7)===8,"cyclotomic algebra independent");
 assert(eq(plus(plus(plus(plus(I,g),pow(g,2)),pow(g,3)),pow(g,4)),scale(I,0)),"C5 cyclotomic polynomial");
 // H4 recognition by exact reflection closure of the smaller shell.
 // P+ = (I+(2A+I)/sqrt(5))/2. Scale small projected roots to norm 2.
 // Pairing 2 <P+x,P+y> / (1-1/sqrt5) = (3? computed below).
 const small=[...roots.values()].filter(r=>dot(r,vec(G,vec(A,r)))===-2);
 const pair=(x,y)=>{const h=dot(x,vec(G,y)),k=dot(x,vec(G,vec(A,y)));return [(3*h+k)/2,(h+k)/2]};
 // Derivation: (h+(2k+h)/sqrt5)/(1-1/sqrt5) = (3h+k)/2 + (h+k)sqrt5/2.
 // Represent twice each pairing as integral pair, avoid half-integers.
 const ip=(x,y)=>pair(x,y).map(v=>2*v);
 const ips=small.map(x=>small.map(y=>ip(x,y)));
 const key2=v=>v.flat().join(",");
 const rows=new Map(ips.map((r,i)=>[key2(r),i]));
 assert(rows.size===120,"distinct projected shell");
 const mul2=(a,b)=>{const z=[a[0]*b[0]+5*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];assert(z.every(x=>x%2===0),"half-integral product");return z.map(x=>x/2)};
 let reflChecks=0;
 for(let i=0;i<120;i++){assert(eq(ips[i][i],[4,0]),"normalized norm");for(let j=0;j<120;j++){const row=ips[j].map((p,k)=>{const q=mul2(ips[j][i],ips[i][k]);return [p[0]-q[0],p[1]-q[1]]});assert(rows.has(key2(row)),"H4 reflection closure");reflChecks++}}
 // A simple H4 basis: chain with 5,3,3 bonds and all other products zero.
 const is=(i,j,v)=>eq(ips[i][j],v);
 let simple=null;
 outer:for(let i=0;i<120;i++)for(let j=0;j<120;j++)if(is(i,j,[-1,-1]))for(let k=0;k<120;k++)if(is(j,k,[-2,0])&&is(i,k,[0,0]))for(let l=0;l<120;l++)if(is(k,l,[-2,0])&&is(i,l,[0,0])&&is(j,l,[0,0])){simple=[i,j,k,l];break outer}
 assert(simple!==null,"H4 simple Gram chain");
 const generated=new Set(simple),todo=[...simple];
 for(let n=0;n<todo.length;n++)for(const i of simple){let j=todo[n];const row=ips[j].map((p,k)=>{const q=mul2(ips[j][i],ips[i][k]);return [p[0]-q[0],p[1]-q[1]]});const z=rows.get(key2(row));if(!generated.has(z)){generated.add(z);todo.push(z)}}
 assert(generated.size===120,"H4 generated by simple roots");
 // The larger shell is exactly phi times the smaller projection: F maps each small root to a lattice vector with same physical projection as a large root. Instead compare projections via exact inner-product coordinates.
 const large=[...roots.values()].filter(r=>dot(r,vec(G,vec(A,r)))===0);
 let shellWeld=0;
 for(const r of small){const fr=vec(F,r);assert(large.some(l=>eq(l,fr)),"golden inflation root shell");shellWeld++}

if(details)return {forward,backward,roots:[...roots.values()],G,w,g,A,D,F};
return {fibonacci_orders_mod_3k:orders,imaginary_structure:true,cyclotomic_rank:8,h4_reflection_checks:reflChecks,h4_generated:generated.size,golden_shell_weld:shellWeld,joint_chart_bijection:forward.size,quotient_linear_bijection:baseMap.size,ramified_square:true,golden_unit_commutes:true,roots:roots.size,golden_shell_multiplicities:counts,ternary_nonzero_fibres:classes.size,quotient_C5_fixed_nonzero:fixed,native_affine_C3_sign_commutations:ordinaryCommutations,twisted_C30_orbits:encode.size,orientation_base_count:ori.size,quotient_C5:B};
}
const fs=require('node:fs'),path=require('node:path');
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8')),null,2));
