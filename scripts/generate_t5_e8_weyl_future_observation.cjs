// Johl Brown / DASHI: exact joint future-observation and carry proof generator.
const fs=require('node:fs'),path=require('node:path');
function generate(owner,history,residue){
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),edges=[...owner.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]),G=I.map((row,i)=>row.map((v,j)=>2*v-Number(edges.some(([a,b])=>a===i&&b===j||b===i&&a===j)))),S=I.map((_,k)=>I.map((row,i)=>row.map((v,j)=>v-(i===k?G[k][j]:0))));
 const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0))),key=a=>JSON.stringify(a),mod=x=>(x%3+3)%3,reduce=a=>a.map(r=>r.map(mod)),word=xs=>xs.reduce((r,i)=>mul(S[i],r),I),ok=(x,m)=>{if(!x)throw Error(m)};
 const U=JSON.parse(owner.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 function inverse3(M){let a=M.map((r,i)=>[...r.map(mod),...I[i]]);for(let j=0;j<8;j++){let p=a.findIndex((r,i)=>i>=j&&r[j]);if(p<0)return null;[a[j],a[p]]=[a[p],a[j]];a[j]=a[j].map(x=>mod(x*(a[j][j]===2?2:1)));for(let i=0;i<8;i++)if(i!==j){let c=a[i][j];a[i]=a[i].map((x,k)=>mod(x-c*a[j][k]))}}return a.map(r=>r.slice(8))}
 let found=null,queue=[{word:[],m:I}],seen=new Set([key(I)]);for(let q=0;q<queue.length;q++){const it=queue[q],M=[...U,...mul(U,it.m)],B=inverse3(M);if(B){found={word:it.word,m:it.m,B,M,examined:q+1};break}if(it.word.length===4)continue;for(let i=0;i<8;i++){let m=mul(S[i],it.m),k=key(reduce(m));if(!seen.has(k)){seen.add(k);queue.push({word:[...it.word,i],m})}}}
 ok(found&&key(found.word)==="[0,1,2,3]","original future word");const {m,B,M,examined}=found;
 const BM=mul(B,M),K=BM.map((r,i)=>r.map((v,j)=>{ok((v-I[i][j])%3===0,"carry");return (v-I[i][j])/3}));
 ok(key(reduce(mul(M,B)))===key(I),"right inverse");
 const act=(m,x)=>m.map(r=>r.reduce((s,v,i)=>s+v*x[i],0)),res=x=>x.map(mod),first=new Set(),joint=new Set();let checks=0;
 for(let n=0;n<3**8;n++){const x=I.map((_,i)=>Math.floor(n/3**i)%3),u=res(act(U,x)),v=res(act(U,act(m,x))),uv=[...u,...v];ok(key(res(act(B,uv)))===key(x),"left inverse");first.add(key(u));joint.add(key(uv));checks++}
 ok(first.size===81&&joint.size===6561,"complete observer");
 // Exact deeper reverse tests in actual original D tower. D²=-3w.
 const W=Array.from({length:10}).reduce(v=>mul(word([0,1,2,3,4,5,6,7]),v),I),D=I.map((r,i)=>r.map((v,j)=>v-W[i][j]));
 const D2=mul(D,D);ok(key(D2)===key(W.map(r=>r.map(x=>-3*x))),"even ideal");
 // Independent integral check using modular coordinates: all odd-layer
 // collisions modulo 3^(k+1) reduce to same first-layer test on scaled tail.
 const pow=(A,n)=>Array.from({length:n}).reduce(v=>mul(A,v),I),modN=(x,n)=>(x%n+n)%n;
 let deeper=0;
 for(let k=0;k<=5;k++){const p=3**k,n=3*p,even=pow(D,2*k),odd=pow(D,2*k+1);
 for(const row of even)for(const c of row)ok(c%p===0,"even lattice containment");
 const E=even.map(r=>r.map(x=>x/p)); // unit check via inverse word w and sign
 const Ei=pow(W,(3-(k%3))%3).map(r=>r.map(x=>(k%2?-1:1)*x));
 ok(key(mul(E,Ei))===key(I),"even lattice equality");
 for(let r=0;r<6561;r++){const x=I.map((_,i)=>Math.floor(r/3**i)%3),y=x.map(v=>p*v),uy=res(act(U,y.map(v=>v/p))),vy=res(act(U,act(m,y).map(v=>v/p)));
 ok((uy.every(v=>v===0)&&vy.every(v=>v===0))===y.every(v=>modN(v,n)===0),"odd joint tail");deeper++}
 }
 const vs="a b c d e f g h",vars=vs.split(" "),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`,c=n=>({c:n}),v=i=>({v:i}),add=(a,b)=>({op:"+",a,b}),mulE=(a,b)=>({op:"*",a,b}),vec=vars.map((_,i)=>v(i));
 const lin=(r,x)=>{const es=r.flatMap((v,i)=>v===0?[]:[v===1?x[i]:mulE(c(v),x[i])]);return es.length?es.reduce(add):c(0)},app=(m,x)=>m.map(r=>lin(r,x));
 const expr=(e,s=false)=>e.v!==undefined?vars[e.v]:e.c!==undefined?(s?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,s)} ${s?":"+e.op:e.op} ${expr(e.b,s)})`;
 // Original U expression is left-associative in H.originalU.
 const uSource=history.slice(history.indexOf("\noriginalU :"),history.indexOf("\nquotientQ :"));
 ok(uSource.includes("(a + (+ 2) * b + f + h)")&&uSource.includes("((+ 2) * c + (+ 2) * d + e + (+ 2) * f + g)")&&uSource.includes("((+ 2) * a + (+ 2) * b + (+ 2) * c + d + f)")&&uSource.includes("(b + d + e)"),"actual U source");
 ok(residue.includes("uRes : (x : H.Lattice) → res4 (H.originalU x) ≡ originalQuotient x"),"original residue bridge");
 const qexpr=app(U,vec),hExpr=app(m,vec),jExpr=[...qexpr,...app(U,hExpr)],bExpr=app(B,vec),jointExpr=app(B,jExpr);
 const trit=(e)=>e.v!==undefined?vars[e.v]:e.c===0?"zer":e.op==="+"?`(${trit(e.a)} P.⊕ ${trit(e.b)})`:e.a.c===2?`(P.neg3 ${trit(e.b)})`:null;
 const resProof=e=>e.v!==undefined?"refl":e.c===0?"refl":e.op==="+"?`(trans (R.resAdd ${expr(e.a)} ${expr(e.b)}) (cong₂ P._⊕_ ${resProof(e.a)} ${resProof(e.b)}))`:`(R.resDouble ${expr(e.b)})`;
 let code=`module DASHI.Cognition.Teleodynamics.T5E8WeylFutureObservationExact where

-- Johl Brown / DASHI: joint future observation on the actual E8 U quotient.
-- Original Weyl and U: PR #1098, exceptional_e8_centralizer_transport.py,
-- ExceptionalE8Order3SameObjectSymplecticExact, T5E8OriginalResidueExact.
-- Consumer-relative nonfactorability reuses original DASHI observation
-- programme and Loewner PR #1582; distinct from physical/social claims.
-- Classical finite linear algebra retained. Source-written, not kernel run.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.DivMod using (_/ℕ_)
open import Data.Product using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact as R
import DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact as N
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as U
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as D
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T
open E using (v8; v8Cong)

-- Original word s3 s2 s1 s0; rightmost reflection applied first.
future : H.Lattice → H.Lattice
future (v8 ${vs}) = v8
  ${hExpr.map(e=>expr(e)).join("\n  ")}

observe : H.Lattice → P.Symplectic4 × P.Symplectic4
observe x = R.originalQuotient x , R.originalQuotient (future x)

-- The literal inverse modulo three of the stacked original U and U future.
readFuture : P.Symplectic4 → P.Symplectic4 → U.E8SimpleRootMod3
readFuture (P.s4 a b c d) (P.s4 e f g h) = U.e8m3
  ${bExpr.map(trit).join("\n  ")}

readInteger : H.V4 ℤ → H.V4 ℤ → H.Lattice
readInteger (H.v4 a b c d) (H.v4 e f g h) = v8
  ${bExpr.map(e=>expr(e)).join("\n  ")}

readResidues : (x y : H.V4 ℤ) →
  R.mod3 (readInteger x y) ≡ readFuture (R.res4 x) (R.res4 y)
readResidues (H.v4 a b c d) (H.v4 e f g h) =
  modCong
    ${bExpr.map(resProof).join("\n    ")}
  where
  modCong : ∀ {a b c d e f g h i j k l m n o p : Trit} →
    a ≡ i → b ≡ j → c ≡ k → d ≡ l → e ≡ m → f ≡ n → g ≡ o → h ≡ p →
    U.e8m3 a b c d e f g h ≡ U.e8m3 i j k l m n o p
  modCong refl refl refl refl refl refl refl refl = refl

carry : H.Lattice → H.Lattice
carry (v8 ${vs}) = v8
  ${app(K,vec).map(e=>expr(e)).join("\n  ")}

`;
 const rhs=vec.map((v,i)=>add(v,mulE(c(3),app(K,vec)[i])));
 for(let i=0;i<8;i++)code+=`readCarry${i} : ∀ (${vs} : ℤ) → ${expr(jointExpr[i])} ≡ ${expr(rhs[i])}\nreadCarry${i} ${vs} = solve 8 (λ ${vs} → ${expr(jointExpr[i],true)} := ${expr(rhs[i],true)}) refl ${vs}\n\n`;
 code+=`readCarry : (x : H.Lattice) →
  readInteger (H.originalU x) (H.originalU (future x)) ≡
    H.addZ x (N.scaleZ (+ 3) (carry x))
readCarry (v8 ${vs}) = v8Cong
  ${Array.from({length:8},(_,i)=>`(readCarry${i} ${vs})`).join("\n  ")}

modCarry : (x k : H.Lattice) → R.mod3 (H.addZ x (N.scaleZ (+ 3) k)) ≡ R.mod3 x
modCarry (v8 a b c d e f g h) (v8 i j k l m n o p)
  rewrite H.residueCarry a i | H.residueCarry b j | H.residueCarry c k
    | H.residueCarry d l | H.residueCarry e m | H.residueCarry f n
    | H.residueCarry g o | H.residueCarry h p = refl

-- Exact recovery modulo three, not an assertion of whole integer recovery.
readExact : (x : H.Lattice) →
  readFuture (R.originalQuotient x) (R.originalQuotient (future x)) ≡ R.mod3 x
readExact x = trans
  (cong₂ readFuture (sym (R.uRes x)) (sym (R.uRes (future x))))
  (trans (sym (readResidues (H.originalU x) (H.originalU (future x))))
    (trans (cong R.mod3 (readCarry x)) (modCarry x (carry x))))

jointMod : (x y : H.Lattice) → observe x ≡ observe y → R.mod3 x ≡ R.mod3 y
jointMod x y p = trans (sym (readExact x))
  (trans (cong (λ { (a , b) → readFuture a b }) p) (readExact y))

-- The reverse direction has an explicit integer carry witness.
resFinEqual : ∀ x y → R.res x ≡ R.res y → H.residue x ≡ H.residue y
resFinEqual x y p = trans (sym (R.finLeft (H.residue x)))
  (trans (cong R.toFin p) (R.finLeft (H.residue y)))

resDifference : ∀ x y → R.res x ≡ R.res y →
  x + (+ 3) * ((y /ℕ 3) + (-[1+ 0 ]) * (x /ℕ 3)) ≡ y
resDifference x y p =
  trans (cong (λ a → a + (+ 3) * ((y /ℕ 3) + (-[1+ 0 ]) * (x /ℕ 3))) (D.residueEquation x))
    (trans (solve 3 (λ a b c →
      (a :+ b :* con (+ 3)) :+ con (+ 3) :* (c :+ con (-[1+ 0 ]) :* b)
      := a :+ c :* con (+ 3)) refl (T.emb (H.residue x)) (x /ℕ 3) (y /ℕ 3))
      (trans (cong (λ d → T.emb d + (y /ℕ 3) * (+ 3)) (resFinEqual x y p))
        (sym (D.residueEquation y))))

carryDifference : H.Lattice → H.Lattice → H.Lattice
carryDifference (v8 a b c d e f g h) (v8 i j k l m n o p) = v8
  ${vars.map((v,i)=>`((${ "ijklmnop"[i]} /ℕ 3) + (-[1+ 0 ]) * (${v} /ℕ 3))`).join("\n  ")}

modWitness : (x y : H.Lattice) → R.mod3 x ≡ R.mod3 y →
  H.addZ x (N.scaleZ (+ 3) (carryDifference x y)) ≡ y
modWitness (v8 a b c d e f g h) (v8 i j k l m n o p) q = v8Cong
  ${vars.map((v,i)=>`(resDifference ${v} ${"ijklmnop"[i]} (cong U.x${i} q))`).join("\n  ")}

jointWitness : (x y : H.Lattice) → observe x ≡ observe y →
  Σ H.Lattice (λ z → H.addZ x (N.scaleZ (+ 3) z) ≡ y)
jointWitness x y p = carryDifference x y , modWitness x y (jointMod x y p)
`;
 let b=0;for(const c of code){if(c==="(")b++;if(c===")")b--;}ok(b===0,"balanced");
 return {code,word:found.word,examined,checks,coarse:first.size,joint:joint.size,deeper,B,K};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/T5E8RamifiedHistoryExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8OriginalResidueExact.agda'));
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8WeylFutureObservationExact.agda')!==r.code)throw Error('source drift');console.log(JSON.stringify({word:r.word,examined:r.examined,checks:r.checks,coarse:r.coarse,joint:r.joint,deeper:r.deeper}));}else process.stdout.write(r.code);
