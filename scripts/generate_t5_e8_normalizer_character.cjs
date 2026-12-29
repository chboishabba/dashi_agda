// Johl Brown / DASHI: exact original E8 dual lattice and character action.
const fs=require('node:fs'),path=require('node:path');
function generate(owner,normalizer,history,char,action){
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),edges=[...owner.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]),G=I.map((r,i)=>r.map((v,j)=>2*v-Number(edges.some(([a,b])=>a===i&&b===j||b===i&&a===j)))),S=I.map((_,k)=>I.map((row,i)=>row.map((v,j)=>v-(i===k?G[k][j]:0))));
 const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0))),tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),key=a=>JSON.stringify(a),ok=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>key(a)===key(b),word=xs=>xs.reduce((r,i)=>mul(S[i],r),I);
 const inverse=M=>{let a=M.map((r,i)=>[...r,...I[i]]);for(let j=0;j<8;j++){let p=a.findIndex((r,i)=>i>=j&&Math.abs(r[j])>1e-10);ok(p>=0,"invert");[a[j],a[p]]=[a[p],a[j]];let v=a[j][j];a[j]=a[j].map(x=>x/v);for(let i=0;i<8;i++)if(i!==j){let c=a[i][j];a[i]=a[i].map((x,k)=>x-c*a[j][k])}}const J=a.map(r=>r.slice(8).map(Math.round));ok(eq(mul(M,J),I)&&eq(mul(J,M),I),"exact inverse admission");return J};
 const Gi=inverse(G),A=owner.match(/WORD_A = \(([^)]+)\)/)[1].split(",").map(Number),B=owner.match(/WORD_B = \(([^)]+)\)/)[1].split(",").map(Number),N=normalizer.match(/normalizerWord = "([^"]+)"/)[1].split(" ").map(s=>+s.slice(1));
 const actors=[["centralA",A],["centralB",B],["normalizer",N],["inverseA",[...A].reverse()],["inverseB",[...B].reverse()],["inverseN",[...N].reverse()]].map(([name,w])=>({name,m:word(w)}));
 const inv=[3,4,5,0,1,2];for(let i=0;i<6;i++)ok(eq(mul(tr(actors[i].m),mul(G,actors[i].m)),G),"metric isometry");
 const vars="abcdefghijklmnop",v=i=>({v:i}),c=n=>({c:n}),add=(a,b)=>({op:"+",a,b}),times=(a,b)=>({op:"*",a,b}),vec=[...vars.slice(0,8)].map((_,i)=>v(i)),other=vec.map((_,i)=>v(i+8)),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`;
 function parse(name){let start=history.indexOf("\n"+name+" (v8 a b c d e f g h) = v8\n");ok(start>=0,"missing history "+name);let s=history.slice(start).split("\n\n")[0].split("\n").slice(2).join(" ").replace(/\(-\[1\+\s*(\d+)\s*\]\)/g,(_,n)=>"#"+(-1-Number(n))).replace(/\(\+\s*(\d+)\)/g,(_,n)=>"#"+n);
 const ts=s.match(/#-?\d+|[a-h]|[()+*]/g);let i=0;
 function atom(){const t=ts[i++];if(t[0]==="#")return c(Number(t.slice(1)));if(t==="("){let e=expr();ok(ts[i++]===")","close");return e}ok(vars.includes(t),"variable");return v(vars.indexOf(t))}
 function prod(){let e=atom();while(ts[i]==="*"){i++;e=times(e,atom())}return e}
 function expr(){let e=prod();while(ts[i]==="+"){i++;e=add(e,prod())}return e}
 let out=[];while(i<ts.length)out.push(expr());ok(out.length===8,"history matrix rows");return out}
 const smithExpr=parse("smith"),unSmithExpr=parse("unSmith"),evalE=(e,x)=>e.v!==undefined?x[e.v]:e.c!==undefined?e.c:e.op==="+"?evalE(e.a,x)+evalE(e.b,x):evalE(e.a,x)*evalE(e.b,x);
 const matrix=es=>es.map(e=>I.map(x=>evalE(e,x))),H=matrix(smithExpr),Hi=matrix(unSmithExpr);ok(eq(mul(H,Hi),I)&&eq(mul(Hi,H),I),"actual Smith chart");
 const J=mul(Gi,tr(H)),K=mul(tr(Hi),G);ok(eq(mul(J,K),I)&&eq(mul(K,J),I),"unimodular dual pair");
 const lin=(r,x)=>{const ts=r.flatMap((a,i)=>a===0?[]:[a===1?x[i]:times(c(a),x[i])]);return ts.length?ts.reduce(add):c(0)},app=(m,x)=>m.map(r=>lin(r,x)),subst=(es,x)=>es.map(e=>{function f(e){return e.v!==undefined?x[e.v]:e.c!==undefined?e:{op:e.op,a:f(e.a),b:f(e.b)}}return f(e)});
 const expr=(e,sol=false)=>e.v!==undefined?vars[e.v]:e.c!==undefined?(sol?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,sol)} ${sol?":"+e.op:e.op} ${expr(e.b,sol)})`;
 const names=n=>vars.slice(0,n).split("").join(" ");
 const def=(name,m)=>`${name} : H.Lattice → H.Lattice\n${name} (v8 ${names(8)}) = v8\n  ${app(m,vec).map(e=>expr(e)).join("\n  ")}\n`;
 const proof=(name,lhs,rhs,n)=>`${name} : ∀ (${names(n)} : ℤ) → ${expr(lhs)} ≡ ${expr(rhs)}\n${name} ${names(n)} = solve ${n} (λ ${names(n)} → ${expr(lhs,true)} := ${expr(rhs,true)}) refl ${names(n)}\n`;
 const vproof=(name,stmt,left,right)=>left.map((e,i)=>proof(name+i,e,right[i],8)).join("\n")+`${name} : ${stmt}\n${name} (v8 ${names(8)}) = v8Cong\n  ${left.map((_,i)=>`(${name+i} ${names(8)})`).join("\n  ")}\n`;
 const dot=(x,y)=>x.map((e,i)=>times(e,y[i])).reduce(add),metric=(x,y)=>dot(x,app(G,y));
 const phase=(x,y)=>Array.from({length:4},(_,i)=>add(times(x[2*i],y[2*i]),times(x[2*i+1],y[2*i+1]))).reduce(add);
 ok(char.includes("pair (u , v) (x , y) = u * x + v * y")&&char.includes("phase p x = pair4 p (toPairs x)")&&char.includes("sum4 (four a b c d) = a + b + c + d"),"original character formula");
 for(const a of actors)ok(action.includes(app(a.m,vec).map(e=>expr(e)).join("\n  ")),"actual actor "+a.name);
 let code=`module DASHI.Cognition.Teleodynamics.T5E8NormalizerCharacterExact where

-- Johl Brown / DASHI: exact unimodular dual-lattice receiver and
-- contragredient normalizer transport of the original Fourier character.
-- Reuses the literal original Gram graph, Smith chart and character owner;
-- classical E8 self-duality and Fourier duality retain prior art.
-- Original Washington / Ibrahim cyclotomic attribution remains separate.
-- Source-written, not kernel-checked.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8RamifiedCharacterExact as C
import DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact as N
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
open E using (v8; v8Cong)

Rows : Set
Rows = H.Four R.Pair

${def("dualToLatticeZ",J)}
${def("latticeToDualZ",K)}
rowToLattice : Rows → H.Lattice
rowToLattice p = dualToLatticeZ (H.join4 p)

latticeToRow : H.Lattice → Rows
latticeToRow x = H.split4 (latticeToDualZ x)

metric : H.Lattice → H.Lattice → ℤ
metric (v8 a b c d e f g h) (v8 i j k l m n o p) =
  ${expr(metric(vec,other))}

`;
 code+=vproof("dualLeft","(x : H.Lattice) → dualToLatticeZ (latticeToDualZ x) ≡ x",app(J,app(K,vec)),vec);
 code+=vproof("dualRight","(x : H.Lattice) → latticeToDualZ (dualToLatticeZ x) ≡ x",app(K,app(J,vec)),vec);
 code+=`
rowLeft : (x : H.Lattice) → rowToLattice (latticeToRow x) ≡ x
rowLeft x = trans (cong dualToLatticeZ (H.joinSplit (latticeToDualZ x))) (dualLeft x)

rowRight : (p : Rows) → latticeToRow (rowToLattice p) ≡ p
rowRight p = trans (cong H.split4 (dualRight (H.join4 p))) (H.splitJoin p)

`;
 code+=proof("phaseMetricBody",phase(vec,subst(smithExpr,other)),metric(app(J,vec),other),16);
 code+=`
phaseMetric : (p : Rows) (x : H.Lattice) → C.phase p x ≡ metric (rowToLattice p) x
phaseMetric (H.four (a , b) (c , d) (e , f) (g , h)) (v8 i j k l m n o p) =
  phaseMetricBody a b c d e f g h i j k l m n o p

phaseFromLattice : (k x : H.Lattice) → C.phase (latticeToRow k) x ≡ metric k x
phaseFromLattice k x = trans (phaseMetric (latticeToRow k) x)
  (cong (λ q → metric q x) (rowLeft k))

`;
 for(let i=0;i<actors.length;i++){const a=actors[i],b=actors[inv[i]];code+=proof(a.name+"MetricBody",metric(vec,app(a.m,other)),metric(app(b.m,vec),other),16);code+=`${a.name}Metric : (k x : H.Lattice) → metric k (N.act N.${a.name} x) ≡ metric (N.act N.${b.name} k) x\n${a.name}Metric (v8 ${names(8)}) (v8 i j k l m n o p) = ${a.name}MetricBody ${names(16)}\n\n`}
 code+=`
metricPull : (a : N.Actor) (k x : H.Lattice) →
  metric k (N.act a x) ≡ metric (N.act (N.inverse a) k) x
${actors.map(a=>`metricPull N.${a.name} = ${a.name}Metric`).join("\n")}

pullRows : N.Actor → Rows → Rows
pullRows a p = latticeToRow (N.act (N.inverse a) (rowToLattice p))

phasePull : (a : N.Actor) (p : Rows) (x : H.Lattice) →
  C.phase p (N.act a x) ≡ C.phase (pullRows a p) x
phasePull a p x = trans (phaseMetric p (N.act a x))
  (trans (metricPull a (rowToLattice p) x)
    (sym (phaseFromLattice (N.act (N.inverse a) (rowToLattice p)) x)))

pullInverse : (a : N.Actor) (p : Rows) → pullRows (N.inverse a) (pullRows a p) ≡ p
pullInverse a p = trans
  (cong (λ q → latticeToRow (N.act (N.inverse (N.inverse a)) q))
    (rowLeft (N.act (N.inverse a) (rowToLattice p))))
  (trans (cong latticeToRow (N.actInverse (N.inverse a) (rowToLattice p)))
    (rowRight p))

-- Exact character conductor preservation at EVERY digit depth and modulus,
-- using the already-owned necessary/sufficient Fourier conductor theorem.
pullConductor : (a : N.Actor) (m : ℤ) (n : Nat) (p : Rows) →
  C.Conductor m n p → C.Conductor m n (pullRows a p)
pullConductor a m n p condition = C.phaseNecessary m n (pullRows a p) factors
  where
  factors : ∀ x y → H.digits4 n x ≡ H.digits4 n y →
    Data.Product.Σ ℤ (λ k → C.phase (pullRows a p) y ≡ C.phase (pullRows a p) x + m * k)
  factors x y eq with C.phaseFactors m n p condition (N.act a x) (N.act a y) (N.descends a n x y eq)
  ... | k , proof = k , trans (sym (phasePull a p y))
    (trans proof (cong (λ q → q + m * k) (phasePull a p x)))

reflectConductor : (a : N.Actor) (m : ℤ) (n : Nat) (p : Rows) →
  C.Conductor m n (pullRows a p) → C.Conductor m n p
reflectConductor a m n p condition =
  substConductor (pullInverse a p)
    (pullConductor (N.inverse a) m n (pullRows a p) condition)
  where
  substConductor : ∀ {u v} → u ≡ v → C.Conductor m n u → C.Conductor m n v
  substConductor refl proof = proof
`;
 code=code.replace("using (_×_; _,_)","using (_×_; _,_; Σ)").replaceAll("Data.Product.Σ","Σ");
 let bal=0;for(const ch of code){if(ch==="(")bal++;if(ch===")")bal--;}ok(bal===0,"balanced");
 // Exact independent audit on all native residue representatives and simple
 // basis covectors, preserving actual metric and dual chart.
 const av=(m,x)=>m.map(r=>r.reduce((s,v,i)=>s+v*x[i],0)),dp=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
 let dualChecks=0,phaseChecks=0;
 for(let n=0;n<6561;n++){const x=I.map((_,i)=>Math.floor(n/3**i)%3-1);
 ok(eq(av(J,av(K,x)),x)&&eq(av(K,av(J,x)),x),"dual exact");
 dualChecks+=2;
 for(const p of I){const y=av(J,p);ok(dp(p,av(H,x))===dp(y,av(G,x)),"dual character");
 for(let d=0;d<6;d++){ok(dp(y,av(G,av(actors[d].m,x)))===dp(av(actors[inv[d]].m,y),av(G,x)),"phase pull");phaseChecks++}}
 }
 return {code,dualChecks,phaseChecks,gramInverse:Gi};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/ExceptionalE8NormalizerE6ProjectiveActionExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8RamifiedHistoryExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8RamifiedCharacterExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8NormalizerHistoryExact.agda'));
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8NormalizerCharacterExact.agda')!==r.code)throw Error('source drift');console.log(JSON.stringify({dualChecks:r.dualChecks,phaseChecks:r.phaseChecks,gramInverse:r.gramInverse}));}else process.stdout.write(r.code);
