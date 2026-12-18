// Johl Brown / DASHI, ChatGPT-assisted; classical finite group Fourier and dual lattices.
// Uses original E8 matrix and first-layer symplectic pairing; no independent digit FFT.
function conductorAudit(source,c){
 const ok=(x,m)=>{if(!x)throw Error(m)},key=x=>x.join(","),eq=(a,b)=>key(a)===key(b),mod=(x,m=3n)=>(x%m+m)%m;
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),mv=(A,x)=>A.map(a=>dot(a,x)),T=A=>A[0].map((_,i)=>A.map(a=>a[i])),mm=(A,B)=>A.map(a=>T(B).map(b=>dot(a,b))),mat=A=>A.map(a=>a.map(BigInt));
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>BigInt(i===j))),{D,w,G}=Object.fromEntries(["D","w","G"].map(k=>[k,mat(c[k])]));
 const adj=I.map((a,i)=>a.map((v,j)=>v-mm(w,w)[i][j])),B=I.map((a,i)=>a.map((v,j)=>2n*v+w[i][j]));
 const read=name=>mat(JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]")));
 const U=read("U"),R=read("R"),J=read("J"),Q=x=>mv(U,x).map(v=>mod(v));
 ok(eq(mm(D,adj).flat(),I.flat().map(v=>3n*v)),"dual division identity");
 ok(eq(mm(T(D),G).flat(),mm(G,adj).flat()),"Gram adjoint");
 ok(eq(B.flat(),adj.flat()),"original inverse numerator");
 const zero=Array(8).fill(0n),digits=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>BigInt(Math.floor(i/3**j)%3)));
 const prim=digits.slice(1).map(q=>mv(R,q)),lift=digits.map(q=>mv(R,q));
 function down(k){const z=mv(D,k);if(z.some(v=>v%3n!==0n))return null;const d=z.map(v=>v/3n);ok(eq(mv(adj,d),k),"dual division witness");return d}
 // Adjacent kernel restriction is always the ORIGINAL first-layer
 // symplectic character, independent of ambient depth.
 let fibrePairs=0,maskChecks=0,divisibilityChecks=0;
 for(const k of lift){let counts=[0,0,0];for(const z of lift){const exponent=mod(dot(k,mv(G,mv(B,z))));ok(exponent===mod(-dot(Q(k),mv(J,Q(z)))),"original first-layer phase");counts[Number(exponent)]++;fibrePairs++}
 const keep=Q(k).every(v=>v===0n);ok(eq(counts,keep?[81,0,0]:[27,27,27]),"exact cyclotomic cancellation");ok((down(k)!==null)===keep,"dual membership");maskChecks++;}
 const maxDepth=24,powers=[I];for(let n=1;n<=maxDepth;n++)powers.push(mm(B,powers[n-1]));
 const direct=(k,d)=>mv(T(mm(G,powers[d])),k).every(v=>v%(3n**BigInt(d))===0n);
 let constructed=0,coarseMasks=0,inflationChecks=0,roundtrips=0;
 for(let n=1;n<=maxDepth;n++)for(let level=0;level<=n;level++)for(let s=0;s<12;s++){
  // Exact conductor n-level, including constant via additional adjoint power.
  let k=prim[(s*7+n*3+level)%80],original=k;
  for(let j=0;j<level;j++)k=mv(adj,k);
  let z=k;
  for(let j=0;j<level;j++){z=down(z);ok(z!==null,"explicit dual reopening");roundtrips++}
  ok(eq(z,original),"exact reopened frequency");ok(down(z)===null,"primitive remainder");
  for(let depth=0;depth<=n;depth++){
   const expected=depth>=n-level;
   ok(direct(k,n-depth)===expected,"all-depth conductor mask");coarseMasks++;
  }
  const x=prim[(s*11+level)%80],a=dot(k,mv(G,mv(powers[n],x))),b=dot(mv(adj,k),mv(G,mv(mm(B,powers[n]),x)));
  ok(b===3n*a,"actual dual character inflation");inflationChecks++;
  constructed++;
 }
 // Nontrivial representative changes of k: add (D*)^n z.
 for(let n=1;n<=maxDepth;n++)for(let s=0;s<12;s++){
  let k=prim[(s+n)%80],h=prim[(s*3+n)%80];
  for(let j=0;j<n;j++)h=mv(adj,h);
  const m=k.map((v,i)=>v+h[i]),x=prim[(s*5+n)%80];
  ok((dot(m,mv(G,mv(powers[n],x)))-dot(k,mv(G,mv(powers[n],x))))%(3n**BigInt(n))===0n,"dual representative invariance");divisibilityChecks++;
 }
 return {maxDepth,firstLayerCharacterPairs:fibrePairs,exactAdjacentMasks:maskChecks,constructedFrequencyLabels:constructed,allDepthConductorMasks:coarseMasks,explicitDualDivisionSteps:roundtrips,characterInflationChecks:inflationChecks,dualRepresentativeChecks:divisibilityChecks};
}
const fs=require('node:fs'),path=require('node:path');
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const s=fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8');
console.log(JSON.stringify(conductorAudit(s,audit(s,true)),null,2));
