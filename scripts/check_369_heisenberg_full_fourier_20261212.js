'use strict';
// Johl Brown / DASHI, ChatGPT-assisted, 2026-12-12.
// Independent exact F7 oracle for existing Monster3BFiniteHeisenbergCentralExtensionExact,
// Monster3BFiniteSchrodingerHeisenbergActionExact and #1148 central-sector Fourier.
// Classical finite group Fourier: Serre, Terras; existing C3 butterfly remains production donor.
// Positive representation convention; f*g(k)=sum_{uv=k} f(u)g(v).
function audit(){
const mod=x=>((x%7)+7)%7;
const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const pow=(x,n)=>{let y=1;while(n-- >0)y=mod(y*x);return y};
const root=[1,2,4];
const add=(a,b,n,sign=1)=>{let out=0,p=1;for(let k=0;k<n;k++,p*=3){out+=((a%3+sign*(b%3)+3)%3)*p;a=Math.floor(a/3);b=Math.floor(b/3)}return out};
const dot=(a,b,n)=>{let q=0;for(let k=0;k<n;k++){q+=(a%3)*(b%3);a=Math.floor(a/3);b=Math.floor(b/3)}return q%3};
const mul=(a,b,n)=>{let d=3**n;let c=a%3,C=b%3;let v=Math.floor(a/3),w=Math.floor(b/3);let x=Math.floor(v/d),y=v%d,X=Math.floor(w/d),Y=w%d;return 3*(add(x,X,n)*d+add(y,Y,n))+(c+C+dot(y,X,n))%3};
function fft(v,start,stop,inverse=false){
  let out=Int32Array.from(v);
  for(let axis=start;axis<stop;axis++){
    let stride=3**axis;
    for(let base=0;base<out.length;base+=3*stride)for(let i=0;i<stride;i++){
      let j=base+i,a=out[j],b=out[j+stride],c=out[j+2*stride];
      let u=inverse?4:2,w=inverse?2:4;
      out[j]=mod(a+b+c);out[j+stride]=mod(a+u*b+w*c);out[j+2*stride]=mod(a+w*b+u*c);
    }
  }
  if(inverse){let scale=pow(pow(3,stop-start),5);for(let j=0;j<out.length;j++)out[j]=mod(out[j]*scale)}
  return out;
}
function forward(f,n){
 let d=3**n,L=d*d;assert(f.length===3*L,"size");
 let h=[new Int32Array(L),new Int32Array(L),new Int32Array(L)];
 for(let j=0;j<L;j++){let a=f[3*j],b=f[3*j+1],c=f[3*j+2];h[0][j]=mod(a+b+c);h[1][j]=mod(a+2*b+4*c);h[2][j]=mod(a+4*b+2*c)}
 let o=[fft(h[0],0,2*n)];
 for(let s=1;s<=2;s++){
  let p=fft(h[s],0,n),B=new Int32Array(L);
  for(let x=0;x<d;x++){let sx=s===1?x:add(0,x,n,-1);for(let y=0;y<d;y++)B[y*d+x]=p[add(y,x,n,-1)*d+sx]}
  o.push(B)
 }return o;
}
function inverse(B,n){
 let d=3**n,L=d*d,h=[fft(B[0],0,2*n,true)];
 for(let s=1;s<=2;s++){
  let p=new Int32Array(L);
  for(let x=0;x<d;x++){let sx=s===1?x:add(0,x,n,-1);for(let y=0;y<d;y++)p[add(y,x,n,-1)*d+sx]=B[s][y*d+x]}
  h.push(fft(p,0,n,true));
 }
 let f=new Int32Array(3*L);
 for(let j=0;j<L;j++){let a=h[0][j],b=h[1][j],c=h[2][j];f[3*j]=mod(5*(a+b+c));f[3*j+1]=mod(5*(a+4*b+2*c));f[3*j+2]=mod(5*(a+2*b+4*c))}
 return f;
}
function direct(f,n){
 let d=3**n,L=d*d,B=[new Int32Array(L),new Int32Array(L),new Int32Array(L)];
 for(let a=0;a<d;a++)for(let b=0;b<d;b++)for(let c=0;c<3;c++){
  let v=f[3*(a*d+b)+c];if(!v)continue;
  for(let u=0;u<d;u++)for(let w=0;w<d;w++){let j=u*d+w;B[0][j]=mod(B[0][j]+v*root[(dot(u,a,n)+dot(w,b,n))%3])}
  for(let x=0;x<d;x++){let y=add(x,a,n),j=y*d+x,e=(c+dot(b,x,n))%3;for(let s=1;s<3;s++)B[s][j]=mod(B[s][j]+v*root[s*e%3])}
 }return B;
}
function product(A,B,n){
 let d=3**n,L=d*d,o=[new Int32Array(L),new Int32Array(L),new Int32Array(L)];
 for(let j=0;j<L;j++)o[0][j]=mod(A[0][j]*B[0][j]);
 for(let s=1;s<=2;s++)for(let i=0;i<d;i++)for(let j=0;j<d;j++){let z=0;for(let k=0;k<d;k++)z+=A[s][i*d+k]*B[s][k*d+j];o[s][i*d+j]=mod(z)}
 return o;
}
function convolution(f,g,n){
 let o=new Int32Array(f.length),a=[],b=[];f.forEach((v,i)=>{if(v)a.push([i,v])});g.forEach((v,i)=>{if(v)b.push([i,v])});
 for(let [i,v] of a)for(let [j,w] of b){let k=mul(i,j,n);o[k]=mod(o[k]+v*w)}return o;
}
const same=(A,B)=>A.every((a,i)=>eq(a,B[i]));
const impulse=(N,i)=>{let a=new Int32Array(N);a[i]=1;return a};
let deltaProducts=0,denseParity=0,roundtrips=[],convolutions=0,noncommuting=0;
const deltas=Array.from({length:27},(_,i)=>forward(impulse(27,i),1));
for(let i=0;i<27;i++)for(let j=0;j<27;j++){assert(same(product(deltas[i],deltas[j],1),deltas[mul(i,j,1)]),"ordered basis product");deltaProducts++;if(mul(i,j,1)!==mul(j,i,1)){assert(eq(product(deltas[i],deltas[j],1)[0],product(deltas[j],deltas[i],1)[0]),"quotient must commute");noncommuting++}}
for(let n of [1,2,3,6]){
 let N=3**(2*n+1),state=123456789;let random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%7};
 let f=Int32Array.from({length:N},random),F=forward(f,n);
 assert(eq(f,inverse(F,n)),"full roundtrip "+n);roundtrips.push({rank:n,coefficients:N});
 if(n<=2){assert(same(F,direct(f,n)),"dense representation sum");denseParity+=N}
 if(n<=3){let g=Int32Array.from({length:N},(_,i)=>n===3&&i%97!==0?0:random());let h=convolution(f,g,n);assert(same(forward(h,n),product(F,forward(g,n),n)),"ordered convolution "+n);convolutions++}
}
return {field:7,primitive_cube_root:2,deltaProducts,noncommuting,denseParity,roundtrips,convolutions,scope:"Exact finite-field oracle; not production FFT, Agda kernel, Rust or GPU."};
}
if(require.main===module) console.log(JSON.stringify(audit(),null,2));
module.exports={audit};
