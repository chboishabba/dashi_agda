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
 return {samples:samples.length,depths:9,rounds,shifts,witnesses,actions,firstChecks,signedChecks,probeChecks,quotientMatrix:Q,integerCarryMatrix:K};
}
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),coxeterAudit),null,2));
module.exports={audit};
