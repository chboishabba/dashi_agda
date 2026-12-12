// Johl Brown / DASHI, ChatGPT-assisted; classical subgroup Fourier factorization/Cooley-Tukey.
// Independent finite-field reference; production execution stays with PR1576.
function globalAudit(source,c){
 const ok=(x,m)=>{if(!x)throw Error(m)},mod=(x,q)=>(x%q+q)%q,key=x=>x.join(","),dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),mv=(A,x)=>A.map(a=>dot(a,x)),T=A=>A[0].map((_,i)=>A.map(a=>a[i])),mm=(A,B)=>A.map(a=>T(B).map(b=>dot(a,b))),add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),D=c.D,G=c.G,B=I.map((a,i)=>sub(a,mm(c.w,c.w)[i]));
 const read=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]"));
 const U=read("U"),R=read("R"),J=read("J"),digits=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3)),reps=digits.map(d=>mv(R,d)),zero=Array(8).fill(0);
 const pow=(a,n,q)=>{let z=1;a=mod(a,q);while(n){if(n%2)z=z*a%q;a=a*a%q;n=Math.floor(n/2)}return z};
 const q=109,root=Array.from({length:q-2},(_,i)=>i+2).find(x=>pow(x,27,q)===1&&pow(x,9,q)!==1);ok(root,"root");
 const W=Array.from({length:27},(_,i)=>pow(root,i,q)),omega=W[9],oi=W[18];
 const labels=[ [zero] ],duals=[[zero]],powers=[I],bp=[I],tw=[null];
 const row=digits.map(p=>digits.findIndex(z=>key(z)===key(mv(T(J),p).map(v=>mod(-v,3))))); // positive transform row exponent -p^T J
 ok(new Set(row).size===81,"row permutation");
 const H=digits.map(p=>digits.map(z=>W[9*mod(-dot(p,mv(J,z)),3)]));
 function local(a,inverse=false){
  let x=a.slice();const z=inverse?oi:omega,z2=z*z%q;
  for(let step=1;step<81;step*=3)for(let j=0;j<81;j+=step*3)for(let k=0;k<step;k++){
   const i=j+k,a=x[i],b=x[i+step],c=x[i+2*step];x[i]=(a+b+c)%q;x[i+step]=(a+z*b+z2*c)%q;x[i+2*step]=(a+z2*b+z*c)%q;
  }
  if(!inverse)return row.map(k=>x[k]);
  throw Error("inverse local must unpermute first");
 }
 function localInv(a){let x=Array(81);row.forEach((k,i)=>x[k]=a[i]);for(let step=1;step<81;step*=3)for(let j=0;j<81;j+=3*step)for(let k=0;k<step;k++){let i=j+k,a=x[i],b=x[i+step],c=x[i+2*step];x[i]=(a+b+c)%q;x[i+step]=(a+oi*b+omega*c)%q;x[i+2*step]=(a+omega*b+oi*c)%q}return x.map(v=>v*pow(81,q-2,q)%q)}
 // Store explicit charts only for depth <=2; depth3 tests use sampled exponents.
 for(let n=1;n<=2;n++){
  const P=powers[n-1],prev=labels[n-1],dv=duals[n-1];powers.push(mm(D,P));bp.push(mm(B,bp[n-1]));
  labels.push(reps.flatMap(z=>prev.map(x=>add(x,mv(P,z)))));
  duals.push(dv.flatMap(l=>reps.map(p=>add(p,mv(B,l)))));
  const den=3**n;tw.push(reps.map(k=>prev.map(x=>W[mod(dot(k,mv(G,mv(bp[n],x))),den)*(27/den)])));
 }
 function fft(a,n){if(!n)return a.slice();const N=a.length/81,b=Array.from({length:81},()=>Array(N));for(let y=0;y<N;y++){let v=local(Array.from({length:81},(_,z)=>a[y+N*z]));for(let p=0;p<81;p++)b[p][y]=v[p]*tw[n][p][y]%q}
 const out=Array(a.length);for(let p=0;p<81;p++)fft(b[p],n-1).forEach((v,l)=>out[p+81*l]=v);return out}
 function ifft(a,n){if(!n)return a.slice();const N=a.length/81,b=Array.from({length:81},(_,p)=>ifft(Array.from({length:N},(_,l)=>a[p+81*l]),n-1).map((v,y)=>v*pow(tw[n][p][y],q-2,q)%q)),out=Array(a.length);
 for(let y=0;y<N;y++)localInv(b.map(v=>v[y])).forEach((v,z)=>out[y+N*z]=v);return out}
 let localChecks=0;for(let j=0;j<81;j++){const x=digits.map((_,i)=>+(i===j));ok(key(local(x))===key(H.map(r=>r[j])),"local donor formula parity");ok(key(localInv(local(x)))===key(x),"local inverse");localChecks+=162}
 let directChecks=0,inverseChecks=0,maskChecks=0,negativeControls=0;
 for(let n=0;n<=2;n++){
 const N=81**n,den=3**n,scale=27/den,x=Array.from({length:N},(_,i)=>(i*i*7+i*11+19)%q),v=fft(x,n);
 ok(key(ifft(v,n))===key(x),"global inverse");inverseChecks+=N;
 const ks=n<2?Array.from({length:N},(_,i)=>i):Array.from(new Set([0,1,2,80,81,82,N-1,...Array.from({length:60},(_,i)=>(i*127+29)%N)]));
 const gp=mm(G,bp[n]);for(const j of ks){const k=duals[n][j],r=mv(T(gp),k),expected=x.reduce((s,a,i)=>(s+a*W[mod(dot(r,labels[n][i]),den)*scale])%q,0);ok(v[j]===expected,"independent global character");directChecks++}
 const spectrum=v;for(let r=0;r<=n;r++){const size=81**r,means=Array(size).fill(0);x.forEach((v,i)=>means[i%size]=(means[i%size]+v)%q);const avg=x.map((_,i)=>means[i%size]*pow(N/size,q-2,q)%q),got=fft(avg,n),stride=81**(n-r);ok(got.every((v,i)=>v===(i%stride===0?fftCache(i):0)),"conductor mask");function fftCache(i){return spectrum[i]}maskChecks+=N;}
 }
 // Sparse deep factorization: test actual all-depth twiddle identity,
 // without allocating a dense 81^n transform.
 let P=I,Q=I,deepChecks=0,twiddleFailures=0;for(let n=1;n<=8;n++){
  const next=mm(B,Q),den=3**n;
  for(let s=0;s<64;s++){
   const x=reps[(s*17+n)%81],z=reps[(s*11+n*3)%81],p=reps[(s*7+n*2)%81],l=reps[(s*13+n)%81],k=add(p,mv(B,l)),y=add(x,mv(P,z));
   const lhs=mod(dot(k,mv(G,mv(next,y))),den),t=mod(dot(p,mv(G,mv(next,x))),den),co=3*dot(l,mv(G,mv(Q,x))),loc=(den/3)*(-dot(digits[(s*7+n*2)%81],mv(J,digits[(s*11+n*3)%81])));
   ok(lhs===mod(t+co+loc,den),"deep twiddle split");deepChecks++;if(lhs!==mod(co+loc,den))twiddleFailures++;
  }P=mm(D,P);Q=next;
 }
 return {field:q,root,localChecks,directChecks,inverseChecks,maskChecks,deepChecks,twiddleFailures,maxDenseDepth:2,maxPhaseDepth:8};
}
const fs=require('node:fs'),path=require('node:path');
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const s=fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8');
console.log(JSON.stringify(globalAudit(s,audit(s,true)),null,2));
