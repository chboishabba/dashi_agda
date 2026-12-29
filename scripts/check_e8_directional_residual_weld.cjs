// Johl Brown / DASHI: same-lattice receiver for PR #1567 directional residual arithmetic.
// Prior art: Eisenstein integers, Basrak (2010), Golden/von Eitzen (2009),
// Aliaga-Rojas, Landero-Sepulveda, Inostroza-Ponta arXiv:2512.05421.
// Independent integer audit of their scoped directional observation, not new ring
// semantics or a claim about Snowval's untranscribed original operations.
function audit(source,coxeterAudit,fieldSource,towerSource,nativeSource){
 const c=coxeterAudit(source,true),ok=(x,m)=>{if(!x)throw Error(m)};
 const key=x=>x.join(","),eq=(x,y)=>key(x)===key(y),mod=x=>((x%3)+3)%3;
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j)));
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),vec=(a,v)=>a.map(r=>dot(r,v));
 const neg=x=>x.map(a=>-a),add=(x,y)=>x.map((a,i)=>a+y[i]),sub=(x,y)=>add(x,neg(y));
 const transpose=a=>a[0].map((_,j)=>a.map(r=>r[j])),mm=(a,b)=>a.map(r=>transpose(b).map(s=>dot(r,s)));
 const readMat=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]"));
 const U=readMat("U"),R=readMat("R"), q=x=>vec(U,x).map(mod);
 // Candidate inverse only: admission by TWO exact integer matrix products.
 function invCandidate(m){let a=m.map((r,i)=>[...r,...I[i]]);
  for(let j=0;j<8;j++){let k=a.findIndex((r,i)=>i>=j&&Math.abs(r[j])>1e-9);if(k<0)return null;[a[j],a[k]]=[a[k],a[j]];let d=a[j][j];a[j]=a[j].map(v=>v/d);for(let i=0;i<8;i++)if(i!==j){let v=a[i][j];a[i]=a[i].map((x,k)=>x-v*a[j][k])}}
  let b=a.map(r=>r.slice(8).map(Math.round));return eq(mm(m,b).flat(),I.flat())&&eq(mm(b,m).flat(),I.flat())?b:null;
 }
 let basis=null, inverse=null, seeds=null;
 outer:for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let d=b+1;d<8;d++)for(let e=d+1;e<8;e++){
  let s=[a,b,d,e],m=transpose(s.flatMap(i=>[I[i],vec(c.w,I[i])]));let z=invCandidate(m);if(z){basis=m;inverse=z;seeds=s;break outer}
 }
 ok(basis,"unimodular Eisenstein basis from original simple roots");
 const encode=x=>vec(inverse,x),decode=x=>vec(basis,x);
 const pairs=x=>Array.from({length:4},(_,i)=>x.slice(2*i,2*i+2));
 const rot=([a,b])=>[-b,a-b], residue=([a,b])=>mod(a+b);
 const units=[[1,0],[0,1],[-1,-1]];
 // Literal max-minus-middle reference from PR #1567 (integral specialization).
 const coarse=([a,b])=>{const z=[a,b,0],s=z.slice().sort((a,b)=>a-b),u=units[z.indexOf(s[2])];return u.map(v=>v*(s[2]-s[1]))};
 const opposite=x=>pairs(encode(x)).map(p=>[coarse(p),coarse(neg(p))]);
 const coarseOnly=x=>pairs(encode(x)).flatMap(coarse);
 const reopen=x=>decode(x.flatMap(([a,b])=>sub(a,b)));
 const qBasis=transpose(seeds.map(i=>q(I[i])));
 const qFromResidue=x=>vec(qBasis,pairs(encode(x)).map(residue)).map(mod);
 let rootChecks=0;
 for(const x of c.roots){const p=encode(x);ok(eq(decode(p),x),"root inverse");ok(eq(encode(vec(c.w,x)),pairs(p).flatMap(rot)),"omega action");
  ok(eq(qFromResidue(x),q(x)),"original quotient");ok(eq(reopen(opposite(x)),x),"antipodal reopen");
  ok(eq(opposite(neg(x)).flat(2),opposite(x).map(([a,b])=>[b,a]).flat(2)),"probe swap");
  rootChecks++;
 }
 const obs=new Map();for(const x of c.roots){const k=key(coarseOnly(x));if(!obs.has(k))obs.set(k,[]);obs.get(k).push(x)}
 let witness=null;
 for(const xs of obs.values())if(xs.length>1&&!witness){const [x,y]=xs;for(const z of c.roots)if(!eq(coarseOnly(add(x,z)),coarseOnly(add(y,z)))){witness={x,y,z};break}}
 // Uniform no-descent already holds in each summand, independently of
 // whether the selected root-restricted observer happens to collide.
 const x=decode([1,1,0,0,0,0,0,0]),z=decode([-1,-1,0,0,0,0,0,0]),zero=Array(8).fill(0);
 ok(eq(coarseOnly(x),coarseOnly(zero))&&!eq(coarseOnly(add(x,z)),coarseOnly(z)),"lattice translation collision");
 // Same integral pullback as PR #1567, now on four actual E8 modules.
 const vals=Array.from({length:125},(_,i)=>Array.from({length:3},(_,j)=>Math.floor(i/5**j)%5-2));
 const pull=([a,b,d])=>[a+b+d,a-d,b-d];
 const restore=([s,a,b])=>[(s+2*a-b)/3,(s-a+2*b)/3,(s-a-b)/3];
 let pullChecks=0;
 for(const x of vals){const p=pull(x);ok(mod(p[0]-p[1]-p[2])===0&&eq(restore(p),x),"pullback inverse");pullChecks++}
 // Quotient finite-field actors: g primitive fifth root, F quadratic unit.
 const induced=M=>mm(mm(U,M),R).map(r=>r.map(mod)),g=induced(c.g),F=induced(c.F);
 const mv=(M,x)=>vec(M,x).map(mod);
 const all=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3));
 const nz=all.slice(1), seen=new Set(), orbitSizes=[];
 for(const v of nz){if(seen.has(key(v)))continue;let orbit=new Set(),a=v;
  for(let i=0;i<8;i++){let b=a;for(let j=0;j<5;j++){orbit.add(key(b));b=mv(g,b)}ok(eq(b,a),"g^5");a=mv(F,a)}
  ok(eq(a,v)&&orbit.size===40,"free C40");for(const k of orbit)seen.add(k);orbitSizes.push(orbit.size)
 }
 ok(seen.size===80&&orbitSizes.length===2,"two quotient C40 orbits");
 // F^4=-I, F^2=F+I; g and F commute and are in the same F81 field.
 for(const v of all){let a=v;for(let j=0;j<4;j++)a=mv(F,a);ok(eq(a,neg(v).map(mod)),"antipode F^4");ok(eq(mv(F,mv(g,v)),mv(g,mv(F,v))),"quotient commute")}
 // Shell labels are constant along the original w fibres but not F-orbits.
 const shells=new Map();
 for(const r of c.roots){const k=key(q(r)),m=dot(r,vec(c.G,vec(c.A,r)));ok(m===0||m===-2,"shell");if(shells.has(k))ok(shells.get(k)===m,"shell descends");shells.set(k,m)}
 let shellTransitions={};for(const v of nz){let s=shells.get(key(v)),t=shells.get(key(mv(F,v))),k=s+"->"+t;shellTransitions[k]=(shellTransitions[k]||0)+1}
 ok(shellTransitions["-2->0"]===40&&shellTransitions["0->-2"]===40,"golden swaps shells on quotient");
 
 const J=readMat("J"), m3=m=>m.map(r=>r.map(mod));
 const mults={};for(const [name,m] of [["g",g],["F",F],["F2",m3(mm(F,F))]]){
  const t=m3(mm(mm(transpose(m),J),m));const mult=[1,2].filter(k=>eq(t.flat(),J.flat().map(v=>mod(k*v))));
  mults[name]=mult.length?mult[0]:null;
 }
 ok(mults.g===1&&mults.F===null&&mults.F2===2,"distinct symplectic actors");
 // Field arithmetic on the original quotient via the actual B.
 const e=all[1], columns=[];let x0=e;
 for(let i=0;i<4;i++){columns.push(x0);x0=mv(g,x0)}
 const field=new Map();
 for(const coeff of all){const v=columns[0].map((_,j)=>mod(coeff.reduce((s,a,i)=>s+a*columns[i][j],0)));ok(!field.has(key(v)),"field basis");field.set(key(v),coeff)}
 const fieldMul=(u,v)=>{const a=field.get(key(u));let t=v,out=[0,0,0,0];for(let i=0;i<4;i++){out=out.map((z,j)=>mod(z+a[i]*t[j]));t=mv(g,t)}return out};
 let products=0,fieldUnits=0;for(const x of all){const seen=new Set();for(const y of all){const p=fieldMul(x,y);ok(eq(p,fieldMul(y,x)),"commutative field");seen.add(key(p));products++}if(x.some(Boolean)){ok(seen.size===81,"unit");fieldUnits++}else ok(seen.size===1,"zero")}
 const f=mv(F,e);for(const x of all)ok(eq(fieldMul(f,x),mv(F,x)),"golden field multiplication");
 const powers=(x,n)=>{let z=e;while(n--)z=fieldMul(x,z);return z};
 const primitive=nz.find(x=>!eq(powers(x,40),e)&&!eq(powers(x,16),e));
 ok(primitive&&eq(powers(primitive,80),e),"primitive field generator");
 const quartic={};for(const v of nz){const k=key(powers(v,20)),s=shells.get(key(v));if(k in quartic)ok(quartic[k]===s,"shell is constant on C20");quartic[k]=s}
 ok(Object.keys(quartic).length===4,"quartic cosets");
 const h=fieldMul(mv(g,e),f);ok(eq(powers(h,40),e)&&!eq(powers(h,20),e)&&!eq(powers(h,8),e),"primitive C40 actor");

 
 // Recover the existing IIT/jFine quartic and quadratic tower, not a
 // cardinality-only F81 identification. The Python donor remains the owner.
 const poly=JSON.parse("["+fieldSource.match(/POLY = \(([^)]+)\)/)[1]+"]");
 const constant=k=>e.map(v=>mod(k*v)),add3=(a,b)=>add(a,b).map(mod);
 const alpha=nz.find(x=>eq(add3(add3(powers(x,4),x),constant(poly[0])),constant(0)));
 ok(alpha&&eq(poly,[2,1,0,0,1]),"original quartic root");
 const sourceMap=a=>a.reduce((s,k,i)=>add3(s,powers(alpha,i).map(v=>mod(k*v))),constant(0));
 const srcMul=(a,b)=>{let p=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)p[i+j]=mod(p[i+j]+a[i]*b[j]);for(let i=6;i>=4;i--)for(let j=0;j<4;j++)p[i-4+j]=mod(p[i-4+j]-p[i]*poly[j]);return p.slice(0,4)};
 const sourceImages=new Map(all.map(a=>[key(sourceMap(a)),a]));
 ok(sourceImages.size===81,"original field chart");
 let sourcePairs=0;for(const a of all)for(const b of all){ok(eq(sourceMap(srcMul(a,b)),fieldMul(sourceMap(a),sourceMap(b))),"original field multiplication");ok(eq(sourceMap(add3(a,b)),add3(sourceMap(a),sourceMap(b))),"original field addition");sourcePairs++}
 const read4=name=>JSON.parse("["+towerSource.match(new RegExp(name+"=\\(([^)]+)\\)"))[1]+"]");
 const gamma=sourceMap(read4("GAMMA")),beta=sourceMap(read4("BETA"));
 ok(eq(fieldMul(gamma,gamma),constant(2))&&eq(fieldMul(beta,beta),add3(e,gamma)),"same original F9 tower");
 ok(eq(powers(gamma,9),gamma)&&eq(powers(beta,9),neg(beta).map(mod)),"tower Frobenius");
 const tr=x=>[1,3,9,27].map(n=>powers(x,n)).reduce(add3,constant(0));
 const trScalar=x=>{const t=tr(x);ok(t.slice(1).every(v=>v===0),"trace scalar");return t[0]};
 const sym=(a,b)=>mod(dot(a,vec(J,b)));
 const kappa=nz.find(k=>eq(powers(k,9),neg(k).map(mod))&&I.slice(0,4).map(r=>r.slice(0,4)).every(a=>I.slice(0,4).map(r=>r.slice(0,4)).every(b=>trScalar(fieldMul(fieldMul(k,a),powers(b,9)))===sym(a,b))));
 ok(kappa,"trace-Hermitian coefficient");
 let tracePairs=0,normChecks=0;for(const x of all){const nx=powers(x,10);ok(eq(powers(nx,9),nx),"relative norm");normChecks++;for(const y of all){ok(trScalar(fieldMul(fieldMul(kappa,x),powers(y,9)))===sym(x,y),"literal symplectic trace identity");tracePairs++}}
 ok(eq(powers(f,9),f),"golden F lies in original F9 subfield");
 const srcCoord=x=>sourceImages.get(key(x));

 
 // Independent arithmetic translation of the original Agda Tower81
 // constructor/formulas, guarded by the source chart definitions.
 ok(nativeSource.includes("toOriginalKernel4 (tower81 (Ogg.f9 a0 a1) (Ogg.f9 b0 b1))")&&nativeSource.includes("times9 delta9 (times9 b d)")&&nativeSource.includes("fromTrit ((c1 +₃ c2) −₃ c3)"),"original native tower formula source");
 const toTower=([a,b,c,d])=>[a,mod(b+c-d),mod(b+d),mod(d-c)];
 const fromTower=([a,b,c,d])=>[a,mod(b+d),mod(-b+c+d),mod(-b+c-d)];
 const m9=([a,b],[c,d])=>[mod(a*c-b*d),mod(a*d+b*c)];
 const p9=(a,b)=>a.map((v,i)=>mod(v+b[i]));
 const towerMul=(x,y)=>{let a=x.slice(0,2),b=x.slice(2),c=y.slice(0,2),d=y.slice(2);return [...p9(m9(a,c),m9([1,1],m9(b,d))),...p9(m9(a,d),m9(b,c))]};
 let nativePairs=0,traceNativePairs=0,nativeActorChecks=0;
 const nativeMul=(x,y)=>fromTower(towerMul(toTower(x),toTower(y)));
 const nativeConj=x=>{let t=toTower(x);return fromTower([t[0],t[1],mod(-t[2]),mod(-t[3])])};
 const nativeCube=x=>nativeMul(nativeMul(x,x),x);
 const nativeTrace=x=>add3(add3(x,nativeCube(x)),add3(nativeConj(x),nativeCube(nativeConj(x))));
 const gold=srcCoord(f),pent=srcCoord(mv(g,e)),kap=srcCoord(kappa);
 for(const a of all){
  ok(eq(fromTower(toTower(a)),a)&&eq(nativeTrace(a),[nativeTrace(a)[0],0,0,0]),"native trace and chart");
  ok(eq(sourceMap(nativeMul(gold,a)),mv(F,sourceMap(a)))&&eq(sourceMap(nativeMul(pent,a)),mv(g,sourceMap(a))),"native actors");nativeActorChecks+=2;
  for(const b of all){
   ok(eq(nativeMul(a,b),srcMul(a,b)),"native tower vs original quartic");
   ok(eq(sourceMap(fromTower(add3(toTower(a),toTower(b)))),add3(sourceMap(a),sourceMap(b))),"native sum vs E8");nativePairs+=2;
   ok(nativeTrace(nativeMul(nativeMul(kap,a),nativeConj(b)))[0]===sym(sourceMap(a),sourceMap(b)),"native trace receiver");traceNativePairs++;
  }
 }
 // Independent table audit of ring laws; not an Agda kernel receipt.
 const ix=x=>x.reduce((s,v,i)=>s+v*3**i,0);
 const mulTable=all.map(a=>all.map(b=>ix(nativeMul(a,b)))),addTable=all.map(a=>all.map(b=>ix(add3(a,b))));
 let ringTriples=0;for(let a=0;a<81;a++)for(let b=0;b<81;b++)for(let d=0;d<81;d++){
  ok(mulTable[mulTable[a][b]][d]===mulTable[a][mulTable[b][d]],"mul associativity");
  ok(mulTable[a][addTable[b][d]]===addTable[mulTable[a][b]][mulTable[a][d]],"distributivity");
  ringTriples++;
 }

 return {nativePairs,traceNativePairs,nativeActorChecks,ringTriples,originalFieldPairs:sourcePairs,traceSymplecticPairs:tracePairs,normChecks,originalQuarticGeneratorImage:alpha,originalGammaImage:gamma,originalBetaImage:beta,traceKappa:kappa,traceKappaOriginalCoefficients:srcCoord(kappa),goldenOriginalCoefficients:srcCoord(f),fieldProducts:products,fieldUnits,symplecticMultipliers:mults,primitiveFieldVector:primitive,quarticShellTable:quartic,seeds,rootChecks,coarseRootClasses:obs.size,rootCollision:witness,pullChecks,quotientC40Orbits:orbitSizes,shellTransitions};
}
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),coxeterAudit,fs.readFileSync(path.join(__dirname,'iit_jfine_selected_punctured79_audit.py'),'utf8'),fs.readFileSync(path.join(__dirname,'iit_f81_f9_quadratic_tower_audit.py'),'utf8'),fs.readFileSync(path.join(__dirname,'../DASHI/Biology/IITF81F9ConcreteQuarticTowerExact.agda'),'utf8')),null,2));
module.exports={audit};
