
function verify(data,M){
const N=45,D=N*N;
const roots=M===2?[[1,0],[-1,0]]:M===4?[[1,0],[0,1],[-1,0],[0,-1]]:null;if(!roots)throw Error("only exact M2/M4 roots");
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
function evalp(p,k){let a=zero();for(let [d,v] of p.rows){let t=((d.reduce((s,x,i)=>s+x*k[i],0)%M)+M)%M,[r,i]=roots[t];if(p.imag){[r,i]=[-i,r]}for(let l=0;l<D;l++){a[0][l]+=r*v[l];a[1][l]+=i*v[l]}}a[2]=p.err;return a}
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
let dv=new DataView(new ArrayBuffer(8));function units(v){dv.setFloat64(0,v,false);let x=dv.getBigUint64(0,false),e=Number((x>>52n)&2047n),f=x&((1n<<52n)-1n);if(e===2047)throw Error("nonfinite");let n=e===0?f:((1n<<52n)|f)<<BigInt(e-1);return (x>>63n)?-n:n}
let sum=0n,err=0n,count=0,covered=0,maxerr=0;const total=M**4;for(let n=0;n<total;n++){let k=[Math.floor(n/M**3),Math.floor(n/M**2)%M,Math.floor(n/M)%M,n%M],rev=k.reduce((s,x)=>s*M+(M-x)%M,0);if(n>rev)continue;let w=n===rev?1:2,[v,e]=loop(...ps.map(p=>evalp(p,k)));sum+=BigInt(w)*units(v);err+=BigInt(w)*units(e);covered+=w;count++;maxerr=Math.max(maxerr,e)}
if(covered!==total)throw Error("coverage");
function decimal(n){return Number(n>>1024n)*2**-50/total}
return {M,representatives:count,covered,center:decimal(sum),radius:decimal(err),max_node_radius:maxerr,sum_units:sum.toString(),radius_units:err.toString(),unit:"2^-1074"};
}



export {verify};
