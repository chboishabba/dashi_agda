// RC10: extension of source-pinned directed JS runner; exact axis cyclic reduction.
// Root enclosures and numerical bounds retain existing binary64 hypotheses.

function verify(data,M,fixed=null){
const N=45,D=N*N;
// Integer outward fixed-point enclosures; no libm phase values.
const S=1n<<80n;
function sqfloor(n){if(n<0n)throw Error("negative sqrt");let a=0n,b=2n*S;while(b-a>1n){let m=(a+b)/2n;if(m*m<=n)a=m;else b=m;}return a}
function floorDiv(x){return x>=0n?x/S:-((-x+S-1n)/S)}
function ceilDiv(x){return -floorDiv(-x)}
function imul(a,b){const z=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floorDiv(z.reduce((x,y)=>x<y?x:y)),ceilDiv(z.reduce((x,y)=>x>y?x:y))]}
function iadd(a,b){return[a[0]+b[0],a[1]+b[1]]}
function isub(a,b){return[a[0]-b[1],a[1]-b[0]]}
function sr(lo,hi){return[sqfloor(lo),sqfloor(hi)+1n]}
function rootsOf(m){
 if(m===2)return [[1,0],[-1,0]];
 let n=m;while(n>6&&n%2===0)n/=2;if(n!==4&&n!==6)throw Error("only 2^j or 6*2^j");
 let c=n===4?[0n,0n]:[S/2n,S/2n],s=n===4?[S,S]:sr(3n*(S/2n)**2n,3n*(S/2n)**2n);
 for(let k=n;k<m;k*=2){const z=c;c=sr(S*(S+z[0])/2n,S*(S+z[1])/2n);s=sr(S*(S-z[1])/2n,S*(S-z[0])/2n)}
 let a=[S,S],b=[0n,0n],out=[];
 for(let j=0;j<m;j++){if(a[1]-a[0]>S/(1n<<60n)||b[1]-b[0]>S/(1n<<60n))throw Error("root interval too wide");out.push([Number(a[0])/2**80,Number(b[0])/2**80]);let x=isub(imul(a,c),imul(b,s)),y=iadd(imul(a,s),imul(b,c));a=x;b=y}
 if(!(a[0]<=S&&S<=a[1]&&b[0]<=0n&&0n<=b[1]))throw Error("root closure");
 return out;
}
const roots=rootsOf(M);
function scaled(x,d){let [a,b="1"]=String(x).split("/");let z=BigInt(a)*BigInt(d),den=BigInt(b);if(z%den)throw Error("den");let n=Number(z/den);if(!Number.isSafeInteger(n))throw Error("integer");return n}
const H=new Map(data.H.map(([k,m])=>{if(k[0]!==0)throw Error("H order");return [k.slice(1).join(","),Float64Array.from(m.flat(),x=>scaled(x,64))]}));
const B=[new Map(),new Map(),new Map()],C=new Map(),cover={bubble:new Set(),transverse:new Set(),longitudinal:new Set()};
for(const [label,blocks] of Object.entries(data.chunks)){const [kind,lo,hi]=label.split(":");for(let l=+lo;l<+hi;l++){if(cover[kind].has(l))throw Error("overlap");cover[kind].add(l)}for(const [k,m] of blocks){let j=k[0],key=k.slice(1).join(",");if(kind!=="bubble"&&j!==2)continue;let dst=kind==="bubble"?B[j]:C;let a=dst.get(key);if(!a){a=new Float64Array(D);dst.set(key,a)}for(let i=0;i<N;i++)for(let l=+lo;l<+hi;l++)a[i*N+l]+=scaled(m[i][l-lo],kind==="bubble"?[32,512,512][j]:12288)*(kind==="transverse"?-2:kind==="longitudinal"?-1:1)}}
if(Object.values(cover).some(x=>x.size!==45))throw Error("missing columns");
function up(x){if(!(x>=0&&Number.isFinite(x)))throw Error("bad cap");return x*(1+2**-40)+2**-900}
function eta(k){return 2**-49*(k+4)}
function norm(a){let [r,i]=a;let max=0,co=new Float64Array(N);for(let x=0;x<N;x++){let s=0;for(let y=0;y<N;y++){let l=x*N+y,z=Math.abs(r[l])+Math.abs(i[l]);s+=z;co[y]+=z}max=Math.max(max,s)}for(let x of co)max=Math.max(max,x);return up(max)}
function zero(){return [new Float64Array(D),new Float64Array(D),0]}
function id(){let a=zero();for(let i=0;i<N;i++)a[0][i*N+i]=1;return a}
function add(a,b,s=1){let c=zero();for(let i=0;i<D;i++){c[0][i]=a[0][i]+s*b[0][i];c[1][i]=a[1][i]+s*b[1][i]}c[2]=up(a[2]+b[2]+eta(1)*(1+norm(a)+norm(b)));return c}
function mul(a,b){let c=zero(),ar=a[0],ai=a[1],br=b[0],bi=b[1],cr=c[0],ci=c[1];for(let x=0;x<N;x++)for(let k=0;k<N;k++){let z=x*N+k,rr=ar[z],ii=ai[z];if(rr===0&&ii===0)continue;for(let y=0;y<N;y++){let j=k*N+y,l=x*N+y;cr[l]+=rr*br[j]-ii*bi[j];ci[l]+=rr*bi[j]+ii*br[j]}}let n=norm(a),m=norm(b),e=a[2],f=b[2];c[2]=up(e*m+f*n+e*f+eta(N)*(1+n*m));return c}
function adj(a){let c=zero();for(let x=0;x<N;x++)for(let y=0;y<N;y++){c[0][x*N+y]=a[0][y*N+x];c[1][x*N+y]=-a[1][y*N+x]}c[2]=a[2];return c}
function tr(a,b){let v=0;for(let x=0;x<N;x++)for(let y=0;y<N;y++){let l=x*N+y,j=y*N+x;v+=a[0][l]*b[0][j]-a[1][l]*b[1][j]}let n=norm(a),m=norm(b),e=a[2],f=b[2];return [v,up(N*(e*m+f*n+e*f+eta(D)*(1+n*m)))]}
function inverse(a){let x=[a[0].slice(),a[1].slice()],p=id();for(let k=0;k<N;k++){let best=k,mag=0;for(let i=k;i<N;i++){let t=i*N+k,v=x[0][t]**2+x[1][t]**2;if(v>mag){mag=v;best=i}}if(!(mag>0))throw Error("singular proposal");if(best!==k)for(let j=0;j<N;j++)for(let r of [x,p])for(let t=0;t<2;t++){let u=k*N+j,v=best*N+j;[r[t][u],r[t][v]]=[r[t][v],r[t][u]]}let kr=x[0][k*N+k],ki=x[1][k*N+k],de=kr*kr+ki*ki;for(let j=0;j<N;j++)for(let r of [x,p]){let t=k*N+j,rr=r[0][t],ii=r[1][t];r[0][t]=(rr*kr+ii*ki)/de;r[1][t]=(ii*kr-rr*ki)/de}for(let i=0;i<N;i++)if(i!==k){let rr=x[0][i*N+k],ii=x[1][i*N+k];for(let j=0;j<N;j++)for(let r of [x,p]){let t=i*N+j,s=k*N+j,vr=r[0][s],vi=r[1][s];r[0][t]-=rr*vr-ii*vi;r[1][t]-=rr*vi+ii*vr}}}return p}
function neg(a){return [Float64Array.from(a[0],x=>-x),Float64Array.from(a[1],x=>-x),a[2]]}
function invjet(h,h1,h2){let p=inverse(h),p1=neg(mul(mul(p,h1),p)),p2=add(mul(mul(mul(mul(p,h1),p),h1),p),mul(mul(p,h2),p),-1);p1[2]=p2[2]=0;let r=add(id(),mul(h,p),-1),r0=up(norm(r)+r[2]);if(!(r0<1))throw Error("residual");let g=up(norm(p)/(1-r0)),e0=up(g*r0);r=add(mul(h,p1),mul(h1,p));let e1=up(g*(norm(r)+r[2]+(norm(h1)+h1[2])*e0));r=add(add(mul(h,p2),mul(h1,p1)),mul(h2,p));let e2=up(g*(norm(r)+r[2]+(norm(h1)+h1[2])*e1+(norm(h2)+h2[2])*e0));p[2]=e0;p1[2]=e1;p2[2]=e2;return [p,p1,p2]}
function makePoly(map,j,kind){let rows=[];let cap=0;for(let [key,mat] of map){let d=key.split(",").map(Number),s=kind==="H"?(j===1?-d[0]/64:j===2?-(d[0]**2)/128:1/64):kind==="B"?(j===2?-1:1)/[32,512,512][j]:1/12288;let a=Float64Array.from(mat,x=>s*x),v=[a,new Float64Array(D),0];rows.push([d,a]);cap+=norm(v)}return {rows,err:up(eta(rows.length)*(1+cap)),imag:(kind==="H"||kind==="B")&&j===1}}
const ps=[makePoly(H,0,"H"),makePoly(H,1,"H"),makePoly(H,2,"H"),...B.map((m,j)=>makePoly(m,j,"B")),makePoly(C,0,"C")];
function evalp(p,k){let a=zero();for(let [d,v] of p.rows){let t=((d.reduce((s,x,i)=>s+x*k[i],0)%M)+M)%M,[r,i]=roots[t];if(p.imag){[r,i]=[-i,r]}for(let l=0;l<D;l++){a[0][l]+=r*v[l];a[1][l]+=i*v[l]}}a[2]=up(p.err*2);return a}
function loop(h,h1,h2,b0,b1,b2,c2){
const hs=[h,h1,h2],bs=[b0,b1,b2],p=inverse(h);
const p1=neg(mul(mul(p,h1),p)),p2=add(mul(mul(mul(mul(p,h1),p),h1),p),mul(mul(p,h2),p),-1);
p1[2]=p2[2]=0;const ps=[p,p1,p2];
const r=add(id(),mul(h,p),-1),r0=up(norm(r)+r[2]);if(!(r0<1))throw Error("residual");const gc=up(norm(p)/(1-r0)),g=Math.min(48,gc);
const rel=hs.slice(1).map(a=>{let v=mul(a,p);return up((norm(v)+v[2])/(1-r0))});
const L=add(p,mul(adj(p),r));const tad=tr(L,c2);
const te=up(tad[1]+45*g*(norm(c2)+c2[2])*r0*r0);
function sum(arr){let x=arr[0];for(let i=1;i<arr.length;i++)x=add(x,arr[i]);return x}
const X=[];for(let j=0;j<3;j++){let x=mul(p,sum(Array.from({length:j+1},(_,i)=>mul(bs[i],ps[j-i]))));x[2]=0;X.push(x)}
const R=[];for(let j=0;j<3;j++)R.push(add(bs[j],mul(h,sum(Array.from({length:j+1},(_,i)=>mul(X[i],hs[j-i])))),-1));
let b=0,be=0,size=0;for(let j=0;j<3;j++){let t=tr(adj(X[j]),add(bs[2-j],R[2-j]));b+=t[0];be+=t[1];size+=Math.abs(t[0])}
const e=R.map(r=>up(7*g*(norm(r)+r[2])));
const rem=up((e[1]+rel[0]*e[0])**2+2*e[0]*e[2]+rel[1]*e[0]**2);
return [(tad[0]-b)/2+33/64,up((te+be+rem)/2+eta(12)*(1+size+Math.abs(tad[0])))];
}
// A coefficient has two 45x45 blocks; even s is diagonal, odd s off-diagonal.
// Exact formal ring R[s,p]/(s^3,p^3); all inverses checked at degree zero.
const idx=Array.from({length:9},(_,i)=>i).sort((a,b)=>(Math.floor(a/3)+a%3)-(Math.floor(b/3)+b%3)||a-b);
function ma(a,b,sgn=1){if(!a)return b?(sgn===1?b:neg(b)):null;if(!b)return a;return add(a,b,sgn)}
function mm(a,b){return a&&b?mul(a,b):null}
function pairadd(a,b,sgn=1){return [ma(a&&a[0],b&&b[0],sgn),ma(a&&a[1],b&&b[1],sgn)]}
function pairmul(a,b,odd){return [mm(a[0],b[odd]),mm(a[1],b[1-odd])]}
function jadd(a,b,sgn=1){return Array.from({length:9},(_,i)=>a[i]||b[i]?pairadd(a[i],b[i],sgn):null)}
function jmul(a,b){const c=Array(9).fill(null);for(let i=0;i<9;i++)if(a[i])for(let j=0;j<9;j++)if(b[j]){const s=Math.floor(i/3)+Math.floor(j/3),p=i%3+j%3;if(s>2||p>2)continue;const k=3*s+p;c[k]=pairadd(c[k],pairmul(a[i],b[j],Math.floor(i/3)%2))}return c}
function invertBall(a){const p=inverse(a),r=add(id(),mul(a,p),-1),r0=up(norm(r)+r[2]);if(!(r0<1))throw Error("cyclic inverse residual not contractive: "+r0);const g=up(norm(p)/(1-r0));p[2]=up(g*r0);return p}
function jinv(a){const G=Array(9).fill(null);G[0]=[invertBall(a[0][0]),invertBall(a[0][1])];for(const k of idx.slice(1)){let s=Math.floor(k/3),p=k%3,t=null;for(let i=1;i<9;i++)if(a[i]){let u=Math.floor(i/3),v=i%3;if(u>s||v>p)continue;const j=3*(s-u)+p-v;if(G[j])t=pairadd(t,pairmul(a[i],G[j],u%2))}if(t)G[k]=pairmul(G[0],t,0).map(x=>x?neg(x):null)}return G}
function logcoef(a,g){let val=0,err=0,abs=0;for(let i=3;i<9;i++)if(a[i]){const s=Math.floor(i/3),p=i%3,j=3*(2-s)+2-p;if(!g[j])continue;for(let k=0;k<2;k++){const x=g[j][k],y=a[i][(k+Math.floor(j/3))%2];if(!x||!y)continue;const [v,e]=tr(x,y);val+=s*v/2;err+=s*e/2;abs+=Math.abs(s*v/2)}}return [val,up(err+eta(18)*(1+abs))]}
function scalar(a,z){if(!a)return null;const b=zero(),[r,i]=z;for(let k=0;k<D;k++){b[0][k]=r*a[0][k]-i*a[1][k];b[1][k]=r*a[1][k]+i*a[0][k]}const m=Math.abs(r)+Math.abs(i),n=norm(a),e=a[2],f=2**-50;b[2]=up(m*e+f*(n+e)+eta(2)*(1+m*n));return b}
function jscale(a,z){return a.map(x=>x?x.map(v=>scalar(v,z)):null)}
function jvalue(d,u,l,z){return jadd(jadd(d,jscale(u,z)),jscale(l,[z[0],-z[1]]))}
function axisCoeffs(fixed){
 const k=[...fixed,0],v=[];
 for(let d=-1;d<=1;d++)v.push(ps.map(p=>{const rows=p.rows.filter(([ds])=>{if(Math.abs(ds[3])>1)throw Error("axis range");return ds[3]===d});const cap=rows.reduce((sum,[ds,a])=>up(sum+norm([a,new Float64Array(D),0])),0);return evalp({...p,rows,err:up(eta(rows.length)*(1+cap))},k)}));
 const K=[];for(let d=0;d<3;d++){const [h,h1,h2,b0,b1,b2,c2]=v[d],other=v[2-d];const a=Array(9).fill(null);a[0]=[h,h];a[1]=[null,h1];a[2]=[null,h2];a[8]=[c2,null];for(let j=0;j<3;j++)a[3+j]=[v[d][3+j],adj(other[3+j])];K.push(a)}return K;
}
// Variational inverse/Schur on the actual formal Hermitian ring.
// Proposals are frozen numerical coefficients, not ball-valued inverses.
function jc(a){return a.map(x=>x?x.map(v=>v?[v[0],v[1],0]:null):null)}
function ja(a){return a.map((x,i)=>x?Array.from({length:2},(_,j)=>{const v=x[(j+Math.floor(i/3))%2];return v?adj(v):null}):null)}
function capj(a){return a.map(x=>x?Math.max(...x.map(v=>v?up(norm(v)+v[2]):0)):0)}
function cp(a,b){const c=Array(9).fill(0);for(let i=0;i<9;i++)for(let j=0;j<9;j++){const s=Math.floor(i/3)+Math.floor(j/3),p=i%3+j%3;if(s<=2&&p<=2)c[s*3+p]=up(c[s*3+p]+a[i]*b[j])}return c}
function inflate(a,c){return a.map((x,i)=>{if(!x&&!c[i])return null;return Array.from({length:2},(_,j)=>{const v=x&&x[j]?x[j]:zero();return[v[0],v[1],up(v[2]+c[i])]})})}
function identityJet(){const a=Array(9).fill(null);a[0]=[id(),id()];return a}
function invMajorant(d,P,R){const r=capj(R),d0=capj(d);if(!(r[0]<1))throw Error("noncontractive inverse proposal");const g=Array(9).fill(0);g[0]=up(capj(P)[0]/(1-r[0]));for(const k of idx.slice(1)){const s=Math.floor(k/3),p=k%3;let a=0;for(let j=1;j<9;j++){const u=Math.floor(j/3),v=j%3;if(u<=s&&v<=p)a=up(a+d0[j]*g[3*(s-u)+p-v])}g[k]=up(g[0]*a)}return g}
function varinv(d){
 const P=jc(jinv(jc(d))),R=jadd(identityJet(),jmul(d,P),-1),g=invMajorant(d,P,R);
 const r=capj(R),delta=cp(cp(r,g),r);
 return {P,g,G:inflate(jadd(P,jmul(ja(P),R)),delta)};
}
function varstep(d,u,l,proposal){
 const {P,g}=proposal,A=jc(jmul(P,u)),B=jc(jmul(P,l));
 const R=jadd(u,jmul(d,A),-1),T=jadd(l,jmul(d,B),-1),As=ja(A),Bs=ja(B);
 // E(z)=U+L z^-1. V=D-E* A-A*R; true Schur=V-R*G R.
 let d1=d;for(const t of [jmul(l,A),jmul(u,B),jmul(As,R),jmul(Bs,T)])d1=jadd(d1,t,-1);
 let u1=jadd(jadd(Array(9).fill(null),jmul(u,A),-1),jmul(Bs,R),-1);
 let l1=jadd(jadd(Array(9).fill(null),jmul(l,B),-1),jmul(As,T),-1);
 const r=capj(R),t=capj(T),a=cp(cp(r,g),r),b=cp(cp(t,g),t);
 const dd=a.map((x,i)=>up(x+b[i])),du=cp(cp(t,g),r),dl=cp(cp(r,g),t);
 return [inflate(d1,dd),inflate(u1,du),inflate(l1,dl)];
}

function cyclic(fixed){
 let [l,d,u]=axisCoeffs(fixed),m=M,weight=1,center=0,radius=0,scale=0,levels=0;const levelRadii=[];
 function accumulate(v,e,w){center+=w*v;radius+=w*e;scale+=w*Math.abs(v)}
 while(m%2===0){const proposal=varinv(d);const [v,e]=logcoef(d,proposal.G);accumulate(v,e,weight/2);
 [d,u,l]=varstep(d,u,l,proposal);
 weight/=2;m/=2;levels++;levelRadii.push(Math.max(...d[0].map(a=>a[2])));
 }
 for(let k=0;k<m;k++){const a=jvalue(d,u,l,roots[k*M/m]),g=varinv(a).G;const [v,e]=logcoef(a,g);accumulate(v,e,weight/m)}
 return {levels,terminal:m,center:center/2+33/64,radius:up((radius+eta(levels+m+8)*(1+scale))/2+eta(2)*(1+Math.abs(center))),levelRadii};
}
// Infinite-axis logdet tail: the linear Laurent term has zero constant term.
// Higher words bounded by the scalar positive series -log(1-b)-b.
function infinityTail(g,u,l){
 const uu=capj(u),ll=capj(l),b=cp(g,uu.map((x,i)=>up(x+ll[i]))),b0=b[0];
 if(!(b0<1))throw Error("axis tail not contractive");
 const t=b.slice();t[0]=0;
 const v=up(1/(1-b0));let q=t,cap=up(b0*v*t[8]);
 for(let j=2;j<=4;j++){q=cp(q,t);cap=up(cap+up(q[8]*v**j/j))}
 return {b0,coefficient:up(90*cap),majorant:b};
}
function cyclicInfinite(fixed,depth=4){
 let [l,d,u]=axisCoeffs(fixed),weight=1,center=0,radius=0,scale=0;
 function accumulate(v,e,w){center+=w*v;radius+=w*e;scale+=w*Math.abs(v)}
 for(let i=0;i<depth;i++){const proposal=varinv(d);const [v,e]=logcoef(d,proposal.G);accumulate(v,e,weight/2);[d,u,l]=varstep(d,u,l,proposal);weight/=2}
 const proposal=varinv(d),[v,e]=logcoef(d,proposal.G);accumulate(v,e,weight);
 const tail=infinityTail(proposal.g,u,l);radius+=weight*tail.coefficient;
 return {depth,center:center/2+33/64,radius:up((radius+eta(depth+12)*(1+scale))/2+eta(2)*(1+Math.abs(center))),tailRadius:up(weight*tail.coefficient/2),b0:tail.b0};
}

if(Array.isArray(fixed)){
 if(fixed.length!==3||fixed.some(x=>!Number.isInteger(x)||x<0||x>=M))throw Error("bad slice");
 const c=cyclic(fixed);let sum=0,rad=0,as=0;for(let j=0;j<M;j++){const [v,e]=loop(...ps.map(p=>evalp(p,[...fixed,j])));sum+=v;rad+=e;as+=Math.abs(v)}
 const direct={center:sum/M,radius:up((rad+eta(M+4)*(1+as))/M)};return {M,fixed,cyclic:c,direct,discrepancy:Math.abs(c.center-direct.center),overlap:Math.abs(c.center-direct.center)<=c.radius+direct.radius};
}

if(fixed!==null&&!Array.isArray(fixed)&&fixed.slice)return cyclicInfinite(fixed.slice,fixed.depth??4);
let dv=new DataView(new ArrayBuffer(8));function units(v){dv.setFloat64(0,v,false);let x=dv.getBigUint64(0,false),e=Number((x>>52n)&2047n),f=x&((1n<<52n)-1n);if(e===2047)throw Error("nonfinite");let n=e===0?f:((1n<<52n)|f)<<BigInt(e-1);return (x>>63n)?-n:n}
if(fixed!==null&&!Array.isArray(fixed)){
 const lo=fixed.lo??0,hi=fixed.hi??M**3,depth=fixed.depth??4;
 if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi>M**3||hi<lo||!Number.isInteger(depth)||depth<1)throw Error("bad shard");
 let sum=0n,rad=0n,covered=0,count=0,maxRadius=0,maxTail=0;
 function receipt(next){
  return {M,depth,lo,hi,next,representatives:count,covered,sum_units:sum.toString(),radius_units:rad.toString(),maxRadius,maxTail,unit:"2^-1074"};
 }
 for(let n=lo;n<hi;n++){
  const k=[Math.floor(n/M**2),Math.floor(n/M)%M,n%M],rev=k.reduce((s,x)=>s*M+(M-x)%M,0);
  if(n<=rev){const w=n===rev?1:2,c=cyclicInfinite(k,depth);sum+=BigInt(w)*units(c.center);rad+=BigInt(w)*units(c.radius);covered+=w;count++;maxRadius=Math.max(maxRadius,c.radius);maxTail=Math.max(maxTail,c.tailRadius);}
  if(fixed.progress&&(n<=rev||n+1===hi))fixed.progress(receipt(n+1));
 }
 return receipt(hi);
}

let sum=0n,err=0n,count=0,covered=0,maxerr=0;const total=M**4;for(let n=0;n<total;n++){let k=[Math.floor(n/M**3),Math.floor(n/M**2)%M,Math.floor(n/M)%M,n%M],rev=k.reduce((s,x)=>s*M+(M-x)%M,0);if(n>rev)continue;let w=n===rev?1:2,[v,e]=loop(...ps.map(p=>evalp(p,k)));sum+=BigInt(w)*units(v);err+=BigInt(w)*units(e);covered+=w;count++;maxerr=Math.max(maxerr,e)}
if(covered!==total)throw Error("coverage");
function decimal(n){return Number(n>>1024n)*2**-50/total}
return {M,representatives:count,covered,center:decimal(sum),radius:decimal(err),max_node_radius:maxerr,sum_units:sum.toString(),radius_units:err.toString(),unit:"2^-1074"};
}



export {verify};
