// JMD/DASHI, ChatGPT-assisted. Same-object wave refinement; classical Haar/Fourier and E8 prior art. Reuses pinned #1579 donors without modification.
const fs=require('node:fs'),path=require('node:path');
function waveAudit(source,c,lie){
 const ok=(b,m)=>{if(!b)throw Error(m)}, mod=x=>((x%3)+3)%3,key=x=>x.join(","), eq=(a,b)=>key(a)===key(b);
 const vec=(A,x)=>A.map(row=>row.reduce((s,v,i)=>s+v*x[i],0));
 const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,i)=>s+v*B[i][j],0)));
 const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const pow=(A,n)=>{let z=I(A.length);for(let j=0;j<n;j++)z=mm(A,z);return z};
 const neg=A=>A.map(r=>r.map(x=>-x)),m3=A=>A.map(r=>r.map(mod)), trace=A=>A.reduce((s,r,i)=>s+r[i],0);
 const matrix=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]"));
 const U=matrix("U"),R=matrix("R"), {w,g,D,F,G,roots}=c;
 const words=n=>Array.from({length:3**n},(_,k)=>Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3));
 const X=words(8),Y=words(4), index=x=>x.reduce((s,v,i)=>s+mod(v)*3**i,0);
 const parent=x=>vec(U,x).map(mod), pi=X.map(x=>index(parent(x))), bins=Y.map(()=>[]);
 for(let i=0;i<X.length;i++)bins[pi[i]].push(i);
 ok(bins.every(b=>b.length===81),"uniform ramified child fibres");
 ok(Y.every(y=>eq(parent(vec(R,y)),y)),"original section");
 const imD=new Set(X.map(x=>index(vec(D,x))));
 ok(imD.size===81&&[...imD].every(i=>pi[i]===0),"D image = kernel U");
 ok(X.every(x=>eq(parent(vec(D,x)),[0,0,0,0])),"D killed by first quotient");
 const matrices=[w,g,F,neg(I(8))],names=["C3","C5","goldenInflation","antipode"],actors=[];
 for(let j=0;j<matrices.length;j++){
  const A=matrices[j],B=m3(mm(mm(U,A),R)),p=X.map(x=>index(vec(A,x))),q=Y.map(y=>index(vec(B,y)));
  ok(new Set(p).size===X.length&&new Set(q).size===Y.length,"finite actor permutations");
  ok(p.every((z,i)=>pi[z]===q[pi[i]]),"same-object refinement square");
  const fp=Array(X.length).fill(0);for(let i=0;i<X.length;i++)fp[p[i]]=i;
  actors.push({name:names[j],p,q,fp});
 }
 ok(actors[0].q.every((z,i)=>z===i)&&actors[0].p.some((z,i)=>z!==i),"C3 phase is lost on coarse quotient");
 ok(JSON.stringify(mm(mm(F,D),I(8)))===JSON.stringify(mm(D,F)),"same refinement/inflation");
 // Exact real integer wave on the actual distinct root residues.
 const occupancy=Array(X.length).fill(0),charge=Array(X.length).fill(0);
 for(const r of roots){const i=index(r);ok(occupancy[i]===0,"distinct root residues");occupancy[i]=1;charge[i]=vec(G,r)[0]}
 const sum=f=>f.reduce((a,b)=>a+b,0),sq=f=>sum(f.map(x=>x*x)), project=f=>bins.map(b=>sum(b.map(i=>f[i]))), lift=h=>pi.map(i=>h[i]);
 const occ=project(occupancy), ch=project(charge);
 ok(occ[0]===0&&occ.slice(1).every(x=>x===3),"root pushforward multiplicity");
 ok(ch.every(x=>x===0)&&sq(charge)>0,"nonzero odd root wave cancels under observation");
 ok(X.every((x,i)=>charge[index(x.map(v=>-v))]===-charge[i]),"odd root wave");
 ok(X.every((x,i)=>occupancy[index(x.map(v=>-v))]===occupancy[i]),"even root support");
 // Conditional expectation E = sum/81. Retain integer numerator of residual.
 const residual=occupancy.map((v,i)=>81*v-occ[pi[i]]);
 ok(project(residual).every(v=>v===0),"zero mean residual");
 ok(81**2*sq(occupancy)===sq(lift(occ))+sq(residual),"orthogonal variance identity");
 let projectionChecks=0,liftChecks=0;
 for(const {p,q,fp} of actors){
  for(const f of [occupancy,charge,residual]){
   const moved=fp.map(i=>f[i]), h=project(f), hm=project(moved);
   ok(q.every((z,i)=>hm[z]===h[i]),"conditional expectation equivariance");
   ok(sq(moved)===sq(f),"exact normalized finite wave norm");
   const lf=lift(h);ok(p.every((z,i)=>lf[z]===hm[pi[z]]),"pullback wave naturality");
   projectionChecks+=Y.length;liftChecks+=X.length;
  }
 }
 // Exact Fourier naturality in Z[zeta3] via counts of each exponent:
 // sum_x f(x) zeta^<k,Ux> = sum_y (pi_* f)(y) zeta^<k,y>.
 const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
 let characterChecks=0;
 for(const k of Y){
  const ex=Y.map(y=>mod(dot(k,y))), inflation=U[0].map((_,j)=>mod(U.reduce((s,row,i)=>s+k[i]*row[j],0)));
  const left=[0,0,0],right=[0,0,0];
  for(let i=0;i<X.length;i++){const e=mod(dot(inflation,X[i]));ok(e===ex[pi[i]],"inflated character");left[e]+=occupancy[i];characterChecks++}
  for(let j=0;j<Y.length;j++)right[ex[j]]+=occ[j];
  ok(eq(left,right),"exact cyclotomic Fourier pushforward");
 }
 // Antipodal quotient parent fibres: 1+40 at centre; 81 elsewhere.
 const canon=x=>Math.min(index(x),index(x.map(v=>-v)));
 const orbitBins=new Map();
 for(const x of X){const a=canon(parent(x)),b=canon(x);if(!orbitBins.has(a))orbitBins.set(a,new Set());orbitBins.get(a).add(b)}
 ok(orbitBins.size===41&&orbitBins.get(0).size===41&&[...orbitBins].every(([a,s])=>a===0||s.size===81),"pointed quotient ramified branches");
 for(const [a,s] of orbitBins)ok(sum([...s].map(b=>b===0?1:2))===81*(a===0?1:2),"weighted antipodal local mass");
 // Same C30 generator on the Cartan, root part free with sign lift order 30.
 const C=mm(mm(w,g),neg(I(8))),gcd=(a,b)=>b?gcd(b,a%b):a;
 ok(JSON.stringify(pow(C,30))===JSON.stringify(I(8)),"C30 Cartan order");
 const mobius=n=>{let z=1;for(let p=2;p<=n;p++)if(n%p===0){n/=p;z=-z;if(n%p===0)return 0}return z};
 const primitive=Array.from({length:30},(_,k)=>k).filter(k=>gcd(k,30)===1);
 for(let j=0;j<30;j++){let ram=0;for(let d=1;d<=30;d++)if(30%d===0&&j%d===0)ram+=d*mobius(30/d);ok(trace(pow(C,j))===ram,"Cartan primitive character trace")}
 ok(lie.coherentCoxeterLiftOrder===30&&lie.bracketLiftChecks===92628,"replayed original coherent Lie lift");
 return {coarse:81,fine:6561,childFibre:81,actorSquares:4*X.length,projectionChecks,liftChecks,characterChecks,antipodalCoarse:41,antipodalFine:3281,centreChildClasses:41,noncentreChildClasses:81,rootOccupancy:sum(occupancy),oddWaveSquaredSum:sq(charge),oddWaveCoarseNonzero:ch.filter(Boolean).length,occupancySquaredSum:sq(occupancy),projectedWaveSquaredNumerator:sq(lift(occ)),residualSquaredNumerator:sq(residual),energyScale:81**2,primitiveCharacters:primitive,adjointMultiplicity:Array.from({length:30},(_,k)=>8+ +primitive.includes(k)),bracketLiftChecks:lie.bracketLiftChecks,groupLawChecks:lie.groupLawChecks};
}
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {execFileSync}=require('node:child_process');
const source=fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8');
const lie=JSON.parse(execFileSync(process.execPath,[path.join(__dirname,'check_t5_e8_tetracode_coxeter_crosschart.cjs')],{encoding:'utf8',timeout:90000}));
console.log(JSON.stringify(waveAudit(source,audit(source,true),lie),null,2));
