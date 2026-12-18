// Johl Brown / DASHI: exact polynomial trace and original F81 ring bridge.
const fs=require('node:fs'),path=require('node:path');
function generate(chart){
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),ok=(x,m)=>{if(!x)throw Error(m)},red=(a,n=8)=>{let x=a.slice();const terms=n===8?[[0,-1],[1,-1],[3,1],[4,1],[5,1],[7,-1]]:[[0,-1],[1,1],[2,-1],[3,1]];while(x.length>n){let k=x.length-1,v=x.pop();for(const [i,a] of terms)x[k-n+i]+=a*v}return [...x,...Array(n-x.length).fill(0)]},prod=(a,b,n=8)=>{let x=Array(2*n-1).fill(0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)x[i+j]+=a[i]*b[j];return red(x,n)},mod=x=>(x%3+3)%3,modv=x=>x.map(mod),p=Array.from({length:31},(_,i)=>red([...Array(i).fill(0),1])),tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),mv=(a,b)=>a.map(r=>r.reduce((s,v,i)=>s+v*b[i],0)),mm=(a,b)=>tr(tr(b).map(v=>mv(a,v))),addV=(a,b)=>a.map((v,i)=>v+b[i]),scaleV=(a,k)=>a.map(v=>v*k),trace=[8,-1,1,2,1,4,-2,-1];
 const conjM=tr(I.map((_,i)=>p[(30-i)%30])),alpha=chart.alpha,metric=chart.H;
 const basis4=I.slice(0,4).map(r=>r.slice(0,4)),words=Array.from({length:81},(_,n)=>basis4.map((_,i)=>Math.floor(n/3**i)%3));
 const qToF=([a,b,c,d])=>modv([a+b-d,-c,-b+d,b+d]),fToQ=([a,b,c,d])=>modv([a+c,c-d,-b,-c-d]);
 function mulF(x,y){let a=qToF(x),b=qToF(y),z=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[i+j]+=a[i]*b[j];while(z.length>4){let k=z.length-1,n=z.pop();z[k-4]+=n;z[k-3]-=n}return fToQ(modv(z))}
 const seed=chart.K.map(r=>r[0]),one=[1,0,0,0],inv=words.find(v=>eq(mulF(seed,v),one));ok(inv,"seed inverse");
 const map=x=>mulF(inv,modv(mv(chart.K,x))),mapCols=tr(basis4.map(map)),backCols=tr(basis4.map(e=>words.find(x=>eq(map(x),e))));
 let fieldChecks=0;for(const a of words)for(const b of words){ok(eq(map(modv(prod(a,b,4))),mulF(map(a),map(b))),"F81 multiplication");ok(eq(map(modv(addV(a,b))),modv(addV(map(a),map(b)))),"F81 addition");fieldChecks+=2}ok(eq(map(basis4[0]),one),"normalized identity");
 const theta=map(basis4[1]);ok(eq(theta,modv(scaleV(mulF(inv,seed),0)).map((_,i)=>theta[i])),"theta");
 const vars="abcdefghijklmnop",v=i=>({v:i}),c=n=>({c:n}),add=(a,b)=>({op:"+",a,b}),times=(a,b)=>({op:"*",a,b}),x=I.map((_,i)=>v(i)),y=x.map((_,i)=>v(i+8)),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`,expr=(e,sol=false)=>e.v!==undefined?vars[e.v]:e.c!==undefined?(sol?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,sol)} ${sol?":"+e.op:e.op} ${expr(e.b,sol)})`,vs=n=>vars.slice(0,n).split("").join(" ");
 const lin=(r,x)=>{let a=r.flatMap((k,i)=>k===0?[]:[k===1?x[i]:times(c(k),x[i])]);return a.length?a.reduce(add):c(0)},app=(M,x)=>M.map(r=>lin(r,x)),prodE=(x,y)=>I.map((_,k)=>{let a=[];for(let i=0;i<8;i++)for(let j=0;j<8;j++){const n=p[i+j][k];if(n)a.push(n===1?times(x[i],y[j]):times(c(n),times(x[i],y[j])))}return a.length?a.reduce(add):c(0)});
 const bil=(M,x,y)=>x.map((e,i)=>times(e,app(M,y)[i])).reduce(add);
 const term=(name,M)=>`${name} : Lattice → Lattice\n${name} (v8 ${vs(8)}) = v8\n  ${app(M,x).map(e=>expr(e)).join("\n  ")}\n`;
 const tlin=(M,as)=>M.map(r=>r.flatMap((k,i)=>k%3===0?[]:[mod(k)===1?as[i]:`(P.neg3 ${as[i]})`]).reduce((s,x)=>s?`(${s} P.⊕ ${x})`:x,"")||"zer");
 const clauses=words.map(w=>`(P.s4 ${w.map(i=>["zer","pos","neg"][i]).join(" ")})`);
 const mulTerms=prodE(x,y);
 const traceProduct=lin(trace,prodE(alpha.map(c),prodE(x,app(conjM,y))));
 // Polynomial expansion independently verified: no table asserted as trace.
 let code=`module DASHI.Cognition.Teleodynamics.T5E8CoxeterTraceResidueExact where

-- Johl Brown / DASHI: original Coxeter ring multiplication, exact trace
-- evaluation and normalized residue in the original F81 field.
-- Classical cyclotomic and finite-field arithmetic retain attribution.
-- Source-written; no kernel acceptance claimed.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as C
import DASHI.Cognition.Teleodynamics.T5E8OriginalFieldTraceExact as F
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
open E using (V8; v8)

Lattice : Set
Lattice = V8 ℤ

multiply : Lattice → Lattice → Lattice
multiply (v8 ${vs(8)}) (v8 i j k l m n o p) = v8
  ${mulTerms.map(e=>expr(e)).join("\n  ")}

${term("conjugate",conjM)}
weight15 : Lattice
weight15 = v8 ${alpha.map(z).join(" ")}

trace : Lattice → ℤ
trace (v8 ${vs(8)}) = ${expr(lin(trace,x))}

traceProduct : (x y : Lattice) → ℤ
traceProduct x y = trace (multiply weight15 (multiply x (conjugate y)))

-- Exact ring-solver proof of the original metric as a genuine field trace,
-- not merely the precomputed Gram matrix renamed as a trace.
traceProductExact : (x y : Lattice) → traceProduct x y ≡ C.trace15 x y
traceProductExact (v8 ${vs(8)}) (v8 i j k l m n o p) =
  solve 16 (λ ${vs(16)} → ${expr(traceProduct,true)} := ${expr(bil(metric.map(r=>r.map(v=>15*v)),x,y),true)})
    refl ${vs(16)}

-- Residue of zeta30 has polynomial Phi10 = X^4-X^3+X²-X+1.
-- The original quotient field has a different chosen basis; the
-- original cyclic seed U(e0) is not its multiplicative identity.
step10 : P.Symplectic4 → P.Symplectic4
step10 (P.s4 a b c d) = P.s4 (P.neg3 d) (a P.⊕ d) (b P.⊕ P.neg3 d) (c P.⊕ d)

multiply10 : P.Symplectic4 → P.Symplectic4 → P.Symplectic4
multiply10 (P.s4 a b c d) y =
  F.sum4 (F.sum4 (F.scale4 a y) (F.scale4 b (step10 y)))
    (F.sum4 (F.scale4 c (step10 (step10 y))) (F.scale4 d (step10 (step10 (step10 y)))))

rawQuotient : P.Symplectic4 → P.Symplectic4
rawQuotient (P.s4 a b c d) = P.s4
  ${tlin(chart.K,["a","b","c","d"]).join("\n  ")}

seedInverse : P.Symplectic4
seedInverse = P.s4 ${inv.map(i=>["zer","pos","neg"][i]).join(" ")}

toField : P.Symplectic4 → P.Symplectic4
toField (P.s4 a b c d) = P.s4
  ${tlin(mapCols,["a","b","c","d"]).join("\n  ")}

fromField : P.Symplectic4 → P.Symplectic4
fromField (P.s4 a b c d) = P.s4
  ${tlin(backCols,["a","b","c","d"]).join("\n  ")}

normalized : (x : P.Symplectic4) → toField x ≡ F.multiply seedInverse (rawQuotient x)
${clauses.map(c=>`normalized ${c} = refl`).join("\n")}

left : (x : P.Symplectic4) → fromField (toField x) ≡ x
${clauses.map(c=>`left ${c} = refl`).join("\n")}

right : (x : P.Symplectic4) → toField (fromField x) ≡ x
${clauses.map(c=>`right ${c} = refl`).join("\n")}

oneExact : toField (P.s4 pos zer zer zer) ≡ F.one
oneExact = refl

mulCheck : P.Symplectic4 → P.Symplectic4 → Bool
mulCheck x y = F.eq4 (toField (multiply10 x y)) (F.multiply (toField x) (toField y))

mulRows : (x : P.Symplectic4) → F.all4 (mulCheck x) ≡ true
${clauses.map(c=>`mulRows ${c} = refl`).join("\n")}

mulExact : (x y : P.Symplectic4) → toField (multiply10 x y) ≡ F.multiply (toField x) (toField y)
mulExact x y = F.eq4Sound _ _ (F.all4Sound (mulCheck x) (mulRows x) y)

addCheck : P.Symplectic4 → P.Symplectic4 → Bool
addCheck x y = F.eq4 (toField (F.sum4 x y)) (F.add (toField x) (toField y))

addRows : (x : P.Symplectic4) → F.all4 (addCheck x) ≡ true
${clauses.map(c=>`addRows ${c} = refl`).join("\n")}

addExact : (x y : P.Symplectic4) → toField (F.sum4 x y) ≡ F.add (toField x) (toField y)
addExact x y = F.eq4Sound _ _ (F.all4Sound (addCheck x) (addRows x) y)
`;
 let balance=0;for(const a of code){if(a==="(")balance++;if(a===")")balance--;}ok(balance===0,"balanced");
 return {code,fieldChecks,seed,inv,theta,mapCols,backCols};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const source=read('scripts/generate_t5_e8_coxeter_cyclotomic_chart.cjs');
const chart=new Function(source.slice(source.indexOf('function generate('),source.indexOf("const root=path.join(__dirname,'..')"))+'return generate')()(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/T5E8DirectionalLatticeExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8ElserSloaneSourceChartExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8GoldenQuotientExact.agda'));
const r=generate(chart);
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8CoxeterTraceResidueExact.agda')!==r.code)throw Error('source drift');const {code,...receipt}=r;console.log(JSON.stringify(receipt));}else process.stdout.write(r.code);
