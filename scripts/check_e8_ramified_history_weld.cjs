// Johl Brown / DASHI: exact E8 receiver for original Fourier digit induction,
// Weierstrass signed future probe and same-object order-three quotient.
// Standard Eisenstein/CRT arithmetic retains classical attribution.
function audit(source,coxeterAudit){
 const c=coxeterAudit(source,true),ok=(p,m)=>{if(!p)throw Error(m)},key=x=>x.flat(Infinity).join(","),eq=(a,b)=>key(a)===key(b);
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),T=m=>m[0].map((_,j)=>m.map(r=>r[j])),dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),mm=(a,b)=>a.map(r=>T(b).map(s=>dot(r,s))),mv=(a,b)=>a.map(r=>dot(r,b)),add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),mod=x=>((x%3)+3)%3;
 const readMat=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]"));
 const U=readMat("U"),R=readMat("R"),m3=m=>m.map(r=>r.map(mod));
 const M=T([0,1,2,3].flatMap(i=>[I[i],mv(c.w,I[i])]));
 const N=[[1,0,0,0,0,-1,0,0],[0,0,0,0,0,-1,1,0],[0,1,0,0,0,0,-1,-1],[0,0,0,0,0,0,-1,0],[0,0,1,0,-1,0,0,-1],[0,0,0,0,-1,1,0,0],[0,0,0,1,-1,0,-1,0],[0,0,0,0,-1,0,0,1]];
 ok(eq(mm(M,N),I)&&eq(mm(N,M),I),"Eisenstein chart");
 const S=I.map((r,i)=>r.map((a,j)=>a+(i%2&&j===i-1?1:0))),Si=I.map((r,i)=>r.map((a,j)=>a-(i%2&&j===i-1?1:0))),H=mm(S,N),Hi=mm(M,Si),L=mm(mm(H,c.D),Hi);
 ok(eq(mm(H,Hi),I)&&eq(mm(Hi,H),I),"Smith chart");
 const pairs=x=>[0,2,4,6].map(i=>x.slice(i,i+2)),lam=([x,y])=>[y,3*(y-x)];
 ok(eq(L,I.map((r,i)=>r.map((_,j)=>i%2===0?(j===i+1?1:0):(j===i?3:j===i-1?-3:0)))),"literal Fourier lambda");
 const split=([x,y])=>{let t=mod(y),q=(y-t)/3;return [t,[x-t-q,x-t]]};
 const reopen=(t,[x,y])=>[t+y,t+3*(y-x)];
 const decode=(n,p)=>{let ds=[];while(n--){let [d,t]=split(p);ds.push(d);p=t}return [ds,p]};
 const encode=([ds,tail])=>ds.reduceRight((p,t)=>reopen(t,p),tail);
 const power=(n,p)=>{while(n--)p=lam(p);return p};
 const decode4=(n,x)=>pairs(mv(H,x)).map(p=>decode(n,p));
 const encode4=h=>mv(Hi,h.flatMap(encode));
 const digits=h=>h.map(p=>p[0]);
 const first=x=>pairs(mv(H,x)).map(p=>mod(p[1]));
 const Q=U.map(row=>row.slice(0,4)),selector=[1,3,5,7].map(i=>H[i]),K=U.map((r,i)=>r.map((x,j)=>(x-mm(Q,selector)[i][j])/3));
 ok(K.flat().every(Number.isInteger),"integer original U carry witness");
 const F=mm(mm(H,c.F),Hi),g=mm(mm(H,c.g),Hi);
 ok(eq(mm(F,L),mm(L,F))&&eq(mm(g,L),mm(L,g)),"all-depth actor commutes");
 let rounds=0,shifts=0,actions=0,witnesses=0,firstChecks=0;
 const roots=c.roots, samples=[...roots,...I,...I.map(v=>v.map(x=>-x)),Array(8).fill(0)];
 for(let n=0;n<=8;n++)for(let i=0;i<samples.length;i++){
  const x=samples[i],y=samples[(i*17+3)%samples.length],h=decode4(n,x);
  ok(eq(encode4(h),x),"history roundtrip");rounds++;
  const q=pairs(mv(H,y)),delta=mv(Hi,q.flatMap(p=>power(n,p))),z=add(x,delta);
  const h2=decode4(n,z);ok(eq(digits(h),digits(h2)),"ideal invariant");shifts++;
  const recovered=mv(Hi,h2.flatMap((p,j)=>power(n,sub(p[1],h[j][1]))));
  ok(eq(add(x,recovered),z)&&eq(recovered,delta),"reverse tail witness");witnesses++;
  for(const actor of [c.F,c.g,c.w]){
   const a=mv(actor,x),b=mv(actor,z);ok(eq(digits(decode4(n,a)),digits(decode4(n,b))),"actor descends");actions++;
  }
 }
 // Full residue square, not just root samples.
 const enumerate=(n)=>Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**j)%3));
 for(const x of enumerate(8)){ok(eq(mv(Q,first(x)).map(mod),mv(U,x).map(mod)),"original U square");firstChecks++}
 const qs=enumerate(4);ok(new Set(qs.map(x=>key(mv(Q,x).map(mod)))).size===81,"original quotient iso");
 // Signed representation: use {-1,0,1} digits, change carry and tail.
 const signedSplit=([x,y])=>{const t=mod(y+1)-1,q=(y-t)/3;return [t,[x-t-q,x-t]]};
 const signedDecode=(n,p)=>{let ds=[];while(n--){let [d,q]=signedSplit(p);ds.push(d);p=q}return [ds,p]};
 let signedChecks=0,probeChecks=0;
 const support=x=>+(x!==0),advance=x=>mod(x+2)-1;
 for(let n=1;n<=8;n++)for(const x of samples)for(const p of pairs(mv(H,x))){
  const [ds,tail]=signedDecode(n,p);ok(eq(encode([ds,tail]),p),"signed exact reopening");signedChecks++;
  for(let j=0;j<n;j++){const [next]=signedDecode(n,add(p,power(j,[1,1])));ok(eq(next.slice(0,j),ds.slice(0,j))&&next[j]===advance(ds[j]),"signed marked probe");const obs=[support(ds[j]),support(next[j])],r=!obs[0]?0:!obs[1]?-1:1;ok(r===ds[j],"original marked probe recovery");probeChecks++}
 }
 
 // Actual E8 dual lattice, character conductor and Smith Fourier receiver.
 const pow=(m,n)=>{let p=I;while(n--)p=mm(m,p);return p};
 const scale=(m,k)=>m.map(r=>r.map(v=>v*k)),B=I.map((r,i)=>r.map((v,j)=>2*v+c.w[i][j]));
 ok(eq(mm(B,c.D),scale(I,3))&&eq(mm(c.D,B),scale(I,3)),"D inverse numerator");
 const adjD=I.map((r,i)=>r.map((v,j)=>v-mm(c.w,c.w)[i][j]));
 ok(eq(mm(T(c.D),c.G),mm(c.G,adjD)),"actual adjoint");
 const J=readMat("J"),phase=(k,x,n)=>dot(k,mv(c.G,mv(pow(B,n),x)));
 let firstCharacterPairs=0;
 const qLift=qs.map(q=>mv(R,q));
 for(let i=0;i<81;i++)for(let j=0;j<81;j++){
  ok(mod(phase(qLift[i],qLift[j],1)+dot(qs[i],mv(J,qs[j])))===0,"first character equals negative original J");firstCharacterPairs++;
 }
 // D^2=-3w gives rectangular periods (3^floor(n/2),3^ceil(n/2))
 // in each actual Smith pair. Verify both inclusions using integer matrices.
 const invNumer=mm(mm(H,B),Hi),modN=(a,n)=>((a%n)+n)%n;
 let periodChecks=0,conductorChecks=0,actorDualChecks=0;
 for(let n=1;n<=8;n++){
  const den=3**n,periods=I.map((_,i)=>3**(i%2?Math.ceil(n/2):Math.floor(n/2)));
  const P=I.map((r,i)=>r.map(v=>v*periods[i])),Ln=pow(L,n),Bn=pow(invNumer,n);
  ok(mm(Bn,P).flat().every(x=>x%den===0),"rectangle subset ideal");
  ok(Ln.every((r,i)=>r.every(x=>x%periods[i]===0)),"ideal subset rectangle");periodChecks+=2;
  const denom=3**Math.ceil(n/2),scaleDown=3**Math.floor(n/2),num=pow(B,n).map(r=>r.map(x=>x/scaleDown));
  ok(num.flat().every(Number.isInteger)&&eq(mm(num,pow(c.D,n)),scale(I,denom)),"reduced inverse");
  // Dual label in actual Smith frequency chart: row of G D^-n H^-1.
  const cov=mm(mm(c.G,num),Hi);
  for(const k of samples){
   const row=mv(T(cov),k),freq=row.map((x,i)=>{const a=x*periods[i];ok(a%denom===0,"integer dual index");return modN(a/denom,periods[i])});
   for(let r=0;r<=n;r++){
    const coarse=I.map((_,i)=>3**(i%2?Math.ceil(r/2):Math.floor(r/2)));
    const byRect=freq.every((x,i)=>x*coarse[i]%periods[i]===0);
    const byIdeal=mv(T(mm(cov,pow(L,r))),k).every(x=>x%denom===0);
    const byAdj=mv(T(mm(c.G,pow(B,n-r))),k).every(x=>x%(3**(n-r))===0);
    ok(byRect===byIdeal&&byIdeal===byAdj,"conductor equivalence");conductorChecks++;
   }
   const x=samples[(Math.abs(dot(k,k))+n)%samples.length];
   for(const actor of [c.g,c.w,c.F]){
    // g,w orthogonal, F self-adjoint. Dual actor is inverse for g,w.
    const adj=actor===c.g?pow(c.g,4):actor===c.w?pow(c.w,2):c.F;
    ok(phase(k,mv(actor,x),n)===phase(mv(adj,k),x,n),"contragredient phase");actorDualChecks++;
   }
  }
 }
 // Reuse original rectangular mixed-radix reference convention, independent
 // dense character comparator on selected frequencies, no tensor digit shortcut.
 const prime=163,modP=x=>modN(x,prime);
 const mpow=(x,n)=>{let a=1;while(n){if(n%2)a=modP(a*x);x=modP(x*x);n=Math.floor(n/2)}return a};
 const omega=Array.from({length:prime-1},(_,i)=>i+1).find(x=>mpow(x,3)===1&&x!==1);
 let spectralChecks=0,maskChecks=0,roundtripCells=0;
 for(const n of [1,2]){
  const dims=I.map((_,i)=>3**(i%2?Math.ceil(n/2):Math.floor(n/2))),N=dims.reduce((a,b)=>a*b,1),strides=dims.map((_,i)=>dims.slice(0,i).reduce((a,b)=>a*b,1));
  const point=i=>dims.map((d,j)=>Math.floor(i/strides[j])%d);
  const pts=Array.from({length:N},(_,i)=>point(i)),signal=pts.map(p=>modP(dot(mv(Hi,p),mv(c.G,mv(Hi,p)))+17*dot(p,p)+p[0]+2*p[7]+1));
  const transform=(data,inverse=false)=>{let a=data.slice();for(let d=0;d<8;d++){let m=dims[d],s=strides[d],b=a.slice();for(let i=0;i<N;i++){let k=Math.floor(i/s)%m,base=i-k*s,total=0;for(let j=0;j<m;j++)total+=a[base+j*s]*mpow(omega,modN((inverse?-1:1)*k*j,3));b[i]=modP(total)}a=b}return inverse?a.map(v=>modP(v*mpow(N,prime-2))):a};
  const spec=transform(signal);ok(eq(transform(spec,true),signal),"rectangular inverse");roundtripCells+=N;
  const selection=n===1?pts.map((_,i)=>i):Array.from({length:33},(_,i)=>(i*197)%N);
  for(const i of selection){let dense=0;for(let j=0;j<N;j++)dense+=signal[j]*mpow(omega,mod(dot(pts[i],pts[j])));ok(modP(dense)===spec[i],"dense phase comparator");spectralChecks++}
  for(let r=0;r<=n;r++){
   const coarse=dims.map((_,i)=>3**(i%2?Math.ceil(r/2):Math.floor(r/2)));
   const coarseKey=p=>key(p.map((v,i)=>v%coarse[i])),sums=new Map(),count=N/coarse.reduce((a,b)=>a*b,1);
   for(let i=0;i<N;i++){const k=coarseKey(pts[i]);sums.set(k,modP((sums.get(k)||0)+signal[i]))}
   const avg=pts.map(p=>modP(sums.get(coarseKey(p))*mpow(count,prime-2))),actual=transform(avg);
   for(let i=0;i<N;i++){const keep=pts[i].every((v,j)=>v*coarse[j]%dims[j]===0);ok(actual[i]===(keep?spec[i]:0),"exact conductor mask");maskChecks++}
  }
 }

 
 // Independent constructive rectangular preimage, not just index or
 // pair divisibility. BigInt exact at depths beyond safe Number powers.
 const W=([x,y])=>[y-x,-3n*x+2n*y],Wi=([x,y])=>[2n*x-y,3n*x-y];
 const U0=([x,y])=>[y,y-x],Ui=([x,y])=>[x-y,x];
 const l=([x,y])=>[y,3n*(y-x)];
 const iter=(f,n,p)=>{while(n--)p=f(p);return p};
 const per=(n,p)=>[p[0]*3n**BigInt(Math.floor(n/2)),p[1]*3n**BigInt(Math.ceil(n/2))];
 const forward=(n,p)=>n%2?U0(iter(W,Math.floor(n/2),p)):iter(W,n/2,p);
 const backward=(n,p)=>iter(Wi,Math.floor(n/2),n%2?Ui(p):p);
 let rectangularWitnessChecks=0;
 for(let n=0;n<=64;n++)for(const a of [-7n,-1n,0n,1n,7n])for(const b of [-7n,-1n,0n,1n,7n]){
  const p=[a,b];ok(key(iter(l,n,p))===key(per(n,forward(n,p))),"rectangular constructive factor");
  ok(key(iter(l,n,backward(n,p)))===key(per(n,p)),"rectangular constructive preimage");
  ok(key(forward(n,backward(n,p)))===key(p)&&key(backward(n,forward(n,p)))===key(p),"unimodular witness");
  rectangularWitnessChecks+=4;
 }
 // Actual metric covectors: P=H^-T G and P^-1=G^-1 H^T.
 const gramInv=[[4,7,10,8,6,4,2,5],[7,14,20,16,12,8,4,10],[10,20,30,24,18,12,6,15],[8,16,24,20,15,10,5,12],[6,12,18,15,12,8,4,9],[4,8,12,10,8,6,3,6],[2,4,6,5,4,3,2,3],[5,10,15,12,9,6,3,8]];
 const dualChart=mm(T(Hi),c.G),dualUnchart=mm(gramInv,T(H));
 ok(eq(mm(c.G,gramInv),I)&&eq(mm(gramInv,c.G),I),"unimodular metric");
 ok(eq(mm(dualChart,dualUnchart),I)&&eq(mm(dualUnchart,dualChart),I),"dual chart inverses");
 ok(eq(mm(dualChart,adjD),mm(T(L),dualChart)),"adjoint receiver");
 let metricPairs=0,dualDepthChecks=0;
 for(const k of samples){const d=mv(dualChart,k);ok(eq(mv(dualUnchart,d),k),"dual roundtrip");
  for(const x of samples){ok(dot(d,mv(H,x))===dot(k,mv(c.G,x)),"metric phase equivalence");metricPairs++}
  for(let n=0;n<=8;n++){ok(eq(mv(dualChart,mv(pow(adjD,n),k)),mv(pow(T(L),n),d)),"all-depth adjoint parity");dualDepthChecks++}
 }

 return {rectangularWitnessChecks,metricPairs,dualDepthChecks,dualChart,dualUnchart,firstCharacterPairs,periodChecks,conductorChecks,actorDualChecks,spectralChecks,maskChecks,roundtripCells,samples:samples.length,depths:9,rounds,shifts,witnesses,actions,firstChecks,signedChecks,probeChecks,quotientMatrix:Q,integerCarryMatrix:K};
}
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),coxeterAudit),null,2));
module.exports={audit};
