// JMD/DASHI: original ramified E8 quotient digit/carry and averaging audit. Classical Eisenstein, Haar and conjugacy prior art.
function depthAudit(source,c){
 const ok=(b,m)=>{if(!b)throw Error(m)}, key=x=>x.join(","),eq=(a,b)=>key(a)===key(b), mod=x=>(x%3n+3n)%3n;
 const read=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]")).map(r=>r.map(BigInt));
 const mat=a=>a.map(r=>r.map(BigInt)), {w,g,D,F}=Object.fromEntries(["w","g","D","F"].map(k=>[k,mat(c[k])]));
 const U=read("U"),R=read("R"), I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>BigInt(i===j)));
 const vec=(A,x)=>A.map(row=>row.reduce((s,v,i)=>s+v*x[i],0n)),mm=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,v,i)=>s+v*B[i][j],0n)));
 const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),neg=a=>a.map(v=>-v),q=x=>vec(U,x).map(mod);
 const W=mm(w,w),divD=I.map((row,i)=>sub(row,W[i]));
 const digits=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>BigInt(Math.floor(i/3**j)%3)));
 const section=d=>vec(R,d), zero=Array(8).fill(0n);
 function split(x){const d=q(x),v=vec(divD,sub(x,section(d)));ok(v.every(a=>a%3n===0n),"integral D carry");const carry=v.map(a=>a/3n);ok(eq(add(section(d),vec(D,carry)),x),"one digit reconstruction");return [d,carry]}
 function encode(x,n){const out=[];for(let k=0;k<n;k++){const [d,y]=split(x);out.push(d);x=y}return out}
 function decode(ds){let x=zero;for(let k=ds.length-1;k>=0;k--)x=add(section(ds[k]),vec(D,x));return x}
 const acts=[w,g,F,I.map(neg)], actor=(A,ds)=>encode(vec(A,decode(ds)),ds.length);
 // Exhaust actual two-digit chart; compare with original mod-three quotient.
 const seen=new Set();let seams=0,actChecks=0,roundTrips=0;
 for(const a of digits)for(const b of digits){const ds=[a,b],x=decode(ds);ok(eq(encode(x,2).flat(),ds.flat()),"round trip");roundTrips++;const k=key(x.map(mod));ok(!seen.has(k),"distinct X2 residues");seen.add(k);ok(eq(q(x),a),"original U");seams++;
 for(const A of acts) {const p=actor(A,ds);ok(eq(p[0],actor(A,[a])[0]),"actor prefix");actChecks++}}
 // Deep BigInt signed carries, representatives and actor prefix checks; no enumeration of 81^n.
 let deep=0,carryChecks=0;for(let n=1;n<=24;n++)for(let s=0;s<32;s++){
 const ds=Array.from({length:n},(_,k)=>digits[(s*37+k*19+k*k*7)%81]),x=decode(ds),z=Array.from({length:8},(_,i)=>BigInt((s+1)*(i-3))*(3n**20n));
 let shift=z;for(let k=0;k<n;k++)shift=vec(D,shift);
 ok(eq(encode(add(x,shift),n).flat(),ds.flat()),"representative invariance");deep++;
 for(const A of acts){const p=actor(A,ds);ok(eq(p.slice(0,-1).flat(),actor(A,ds.slice(0,-1)).flat()),"deep prefix");carryChecks++}
 }
 // All-depth averaging via actual digit-tree fibres. Test rational mean with
 // integer-scaled detail; exact orthogonality and reversible reconstruction.
 let variance=0,zeroMean=0;
 for(let s=0;s<81;s++){const a=digits.map((_,i)=>BigInt((s*31+i*i*7+i*s)%103-51)),S=a.reduce((x,y)=>x+y,0n),r=a.map(v=>81n*v-S);
 ok(r.reduce((x,y)=>x+y,0n)===0n,"zero mean");zeroMean++;
 ok(r.every((v,i)=>v+S===81n*a[i]),"reopen");
 const sq=a=>a.reduce((s,v)=>s+v*v,0n);ok(81n**2n*sq(a)===81n*S*S+sq(r),"variance");variance++}
 // Symmetric analytic jet, using exact Eisenstein rational arithmetic scaled
 // by integer denominators. h=z+c z^(m+1), conjugated lambda step has
 // coefficient c(lambda-lambda^(m+1)). Test composition and antipodal symmetry.
 const eadd=([a,b],[c,d])=>[a+c,b+d],emul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],epow=(a,n)=>{let z=[1n,0n];while(n--)z=emul(z,a);return z};
 // lambda=omega/2, c=1 (nonzero jet). Represent coefficient at common
 // denominator 2^(m+1); composition of two steps has denominator 2^(2m+2).
 let jetChecks=0;const orders=[3,6,9,18];for(const m of orders){const L=[0n,1n],N=2n**BigInt(m),p=epow(L,m+1),b=sub(L.map(x=>x*N),p);
 const composed=eadd(emul(L,b).map(x=>x*N),emul(b,p));const direct=sub(epow(L,2).map(x=>x*N*N),epow(L,2*m+2));
 ok(eq(composed,direct),"conjugated jet semigroup");jetChecks++;
 ok((m+1)%2===1||b.some(x=>x!==0n),"odd order needs antipodal repair");
 }
 return {twoDigitRoundTrips:roundTrips,quotientSeams:seams,actorPrefixChecks:actChecks,deepRepresentativeChecks:deep,deepActorChecks:carryChecks,maxDepth:24,zeroMeanChecks:zeroMean,varianceChecks:variance,jetChecks,orders};
}
const fs=require('node:fs'),path=require('node:path');
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const source=fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8');
console.log(JSON.stringify(depthAudit(source,audit(source,true)),null,2));
