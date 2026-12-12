// Johl Brown / DASHI: reproduce normalizer action proofs from actual owners.
const fs=require('node:fs'),path=require('node:path');
function generate(owner,normalizer,directional){
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),edges=[...owner.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]),G=I.map((row,i)=>row.map((v,j)=>2*v-Number(edges.some(([a,b])=>a===i&&b===j||b===i&&a===j)))),S=I.map((_,k)=>I.map((row,i)=>row.map((v,j)=>v-(i===k?G[k][j]:0))));
 const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0))),key=a=>JSON.stringify(a),eq=(a,b)=>key(a)===key(b),ok=(x,m)=>{if(!x)throw Error(m)},mod=x=>(x%3+3)%3,reduce=a=>a.map(r=>r.map(mod)),word=xs=>xs.reduce((r,i)=>mul(S[i],r),I),pow=(m,n)=>Array.from({length:n}).reduce(v=>mul(m,v),I),U=JSON.parse(owner.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 const W=pow(word([0,1,2,3,4,5,6,7]),10),D=I.map((r,i)=>r.map((v,j)=>v-W[i][j])),T=pow(W,2).map(r=>r.map(x=>-x));
 const A=owner.match(/WORD_A = \(([^)]+)\)/)[1].split(",").map(Number),B=owner.match(/WORD_B = \(([^)]+)\)/)[1].split(",").map(Number),N=normalizer.match(/normalizerWord = "([^"]+)"/)[1].split(" ").map(s=>+s.slice(1));
 const actors=[["centralA",A,0],["centralB",B,0],["normalizer",N,1],["inverseA",[...A].reverse(),0],["inverseB",[...B].reverse(),0],["inverseN",[...N].reverse(),1]].map(([name,w,t])=>({name,w,t,m:word(w)}));
 const inv=[3,4,5,0,1,2];for(let i=0;i<actors.length;i++){const a=actors[i];ok(eq(mul(a.m,actors[inv[i]].m),I),"inverse");ok(eq(mul(a.m,D),mul(D,mul(a.t?T:I,a.m))),"twist");}
 ok(eq(mul(T,D),mul(D,T)),"twist commute");ok(eq(mul(D,D),W.map(r=>r.map(x=>-3*x))),"D square");
 // Parse actual original Agda prefix expression, retain association for proof.
 const vars="abcdefgh".split(""), v=i=>({v:i}),c=n=>({c:n}),add=(a,b)=>({op:"+",a,b}),times=(a,b)=>({op:"*",a,b});
 const vec=vars.map((_,i)=>v(i)),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`;
 const parse=(name)=>{const start=directional.indexOf("\n"+name+" (v8 a b c d e f g h) = v8\n");ok(start>=0,"missing original "+name);const s=directional.slice(start).split("\n\n")[0].split("\n").slice(2).join(" ");const tokens=s.match(/\(|\)|[^\s()]+/g);let i=0;function read(){let x=tokens[i++];if(vars.includes(x))return v(vars.indexOf(x));ok(x==="(","parse "+x);let op=tokens[i++],e;if(op==="Z.+")e=c(+tokens[i++]);else if(op==="Z.-"){const q=read();ok(q.c!==undefined,"constant negation");e=c(-q.c)}else{ok(op==="Z._+_"||op==="Z._*_","operator "+op);let a=read(),b=read();e=op==="Z._+_"?add(a,b):times(a,b)}ok(tokens[i++]===")","close");return e}let es=[];while(i<tokens.length)es.push(read());ok(es.length===8,"original vector");return es};
 const dExpr=parse("refineZ"),wExpr=parse("phaseZ");
 const evalE=(e,x)=>e.v!==undefined?x[e.v]:e.c!==undefined?e.c:e.op==="+"?evalE(e.a,x)+evalE(e.b,x):evalE(e.a,x)*evalE(e.b,x);
 const asMatrix=es=>es.map(e=>I.map(x=>evalE(e,x)));
 ok(eq(asMatrix(dExpr),D)&&eq(asMatrix(wExpr),W),"actual Agda original matrix agreement");
 const lin=(row,x)=>{const ts=row.flatMap((a,i)=>a===0?[]:[a===1?x[i]:times(c(a),x[i])]);return ts.length?ts.reduce(add):c(0)};
 const app=(m,x)=>m.map(r=>lin(r,x));
 const subst=(es,x)=>es.map(e=>{function f(e){return e.v!==undefined?x[e.v]:e.c!==undefined?e:{op:e.op,a:f(e.a),b:f(e.b)}}return f(e)});
 const render=(e,solver=false)=>e.v!==undefined?"abcdefghijklmnop"[e.v]:e.c!==undefined?(solver?`con ${z(e.c)}`:z(e.c)):`(${render(e.a,solver)} ${solver?":"+e.op+"_".slice(1):e.op} ${render(e.b,solver)})`;
 // explicit solver operator tokens :+ and :* (mixfix names _:+_, _:*_)
 const expr=(e,sol=false)=>e.v!==undefined?"abcdefghijklmnop"[e.v]:e.c!==undefined?(sol?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,sol)} ${sol?":"+e.op:e.op} ${expr(e.b,sol)})`;
 const vs=n=>"abcdefghijklmnop".slice(0,n).split("").join(" ");
 const def=(name,m)=>`${name} : H.Lattice → H.Lattice\n${name} (v8 ${vs(8)}) = v8\n  ${app(m,vec).map(e=>expr(e)).join("\n  ")}\n`;
 const rowProof=(name,lhs,rhs,n)=>`${name} : ∀ (${vs(n)} : ℤ) → ${expr(lhs)} ≡ ${expr(rhs)}\n${name} ${vs(n)} = solve ${n} (λ ${vs(n)} → ${expr(lhs,true)} := ${expr(rhs,true)}) refl ${vs(n)}\n`;
 const vectorProof=(name,statement,left,right,n)=>left.map((e,i)=>rowProof(name+i,e,right[i],n)).join("\n")+`${name} : ${statement}\n${name} (v8 ${vs(8)})${n===16?" (v8 i j k l m n o p)":""} = v8Cong\n  ${left.map((_,i)=>`(${name+i} ${vs(n)})`).join("\n  ")}\n`;
 const addVec=(x,y)=>x.map((e,i)=>add(e,y[i])),other=vars.map((_,i)=>v(i+8)),tExpr=app(T,vec);
 let code=`module DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact where

-- Johl Brown / DASHI: all-depth action of the ORIGINAL E8 normalizer
-- on the original Fourier Smith history. Source owners: PR #1098,
-- exceptional_e8_centralizer_transport.py, ExceptionalE8Order3CentralizerTransportExact,
-- ExceptionalE8NormalizerE6ProjectiveActionExact, T5E8RamifiedHistoryExact.
-- Classical Weyl/ramified ideal mathematics retained; no new field or lattice.
-- Source-written; no Agda kernel acceptance claimed.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
open E using (v8; v8Cong)

data Actor : Set where
  centralA centralB normalizer inverseA inverseB inverseN : Actor

inverse : Actor → Actor
${actors.map((a,i)=>`inverse ${a.name} = ${actors[inv[i]].name}`).join("\n")}

${actors.map(a=>def(a.name+"Z",a.m)).join("\n")}
${def("twistZ",T)}
act : Actor → H.Lattice → H.Lattice
${actors.map(a=>`act ${a.name} = ${a.name}Z`).join("\n")}

twist : Actor → H.Lattice → H.Lattice
${actors.map(a=>`twist ${a.name} x = ${a.t?"twistZ x":"x"}`).join("\n")}

`;
 for(const a of actors){
  const name=a.name,exprA=app(a.m,vec);
  code+=vectorProof(name+"Add",`(x y : H.Lattice) → ${name}Z (H.addZ x y) ≡ H.addZ (${name}Z x) (${name}Z y)`,app(a.m,addVec(vec,other)),addVec(exprA,app(a.m,other)),16);
  code+=vectorProof(name+"Refine",`(x : H.Lattice) → ${name}Z (E.refineZ x) ≡ E.refineZ (${a.t?"twistZ ("+name+"Z x)":name+"Z x"})`,app(a.m,dExpr),subst(dExpr,a.t?app(T,exprA):exprA),8);
  const ia=actors[inv[actors.indexOf(a)]];
  code+=vectorProof(name+"Inverse",`(x : H.Lattice) → ${ia.name}Z (${name}Z x) ≡ x`,app(ia.m,exprA),vec,8);
 }
 code+=vectorProof("twistRefine","(x : H.Lattice) → twistZ (E.refineZ x) ≡ E.refineZ (twistZ x)",app(T,dExpr),subst(dExpr,tExpr),8);
 code+=vectorProof("refineSquare","(x : H.Lattice) → E.refineZ (E.refineZ x) ≡ scaleZ (-[1+ 2 ]) (E.phaseZ x)",subst(dExpr,dExpr),wExpr.map(e=>times(c(-3),e)),8).replace("refineSquare0 :",`scaleZ : ℤ → H.Lattice → H.Lattice\nscaleZ k (v8 a b c d e f g h) = v8 (k * a) (k * b) (k * c) (k * d) (k * e) (k * f) (k * g) (k * h)\n\nrefineSquare0 :`);
 code+=`
actAdd : (a : Actor) (x y : H.Lattice) → act a (H.addZ x y) ≡ H.addZ (act a x) (act a y)
${actors.map(a=>`actAdd ${a.name} = ${a.name}Add`).join("\n")}

actRefine : (a : Actor) (x : H.Lattice) → act a (E.refineZ x) ≡ E.refineZ (twist a (act a x))
${actors.map(a=>`actRefine ${a.name} = ${a.name}Refine`).join("\n")}

actInverse : (a : Actor) (x : H.Lattice) → act (inverse a) (act a x) ≡ x
${actors.map(a=>`actInverse ${a.name} = ${a.name}Inverse`).join("\n")}

twistCommute : (a : Actor) (x : H.Lattice) → twist a (E.refineZ x) ≡ E.refineZ (twist a x)
${actors.map(a=>`twistCommute ${a.name} x = ${a.t?"twistRefine x":"refl"}`).join("\n")}

twistPower : Actor → Nat → H.Lattice → H.Lattice
twistPower a zero x = x
twistPower a (suc n) x = twist a (twistPower a n x)

twistPowerD : (a : Actor) (n : Nat) (x : H.Lattice) →
  twist a (H.powerD n x) ≡ H.powerD n (twist a x)
twistPowerD a zero x = refl
twistPowerD a (suc n) x = trans (twistCommute a (H.powerD n x))
  (cong E.refineZ (twistPowerD a n x))

-- Centralizers commute with D; normalizers have the indispensable unit twist.
actPowerD : (a : Actor) (n : Nat) (x : H.Lattice) →
  act a (H.powerD n x) ≡ H.powerD n (twistPower a n (act a x))
actPowerD a zero x = refl
actPowerD a (suc n) x = trans (actRefine a (H.powerD n x))
  (cong E.refineZ (trans (cong (twist a) (actPowerD a n x))
    (twistPowerD a n (twistPower a n (act a x)))))

-- This consumes the existing exact ideal witness rather than assuming descent.
descends : (a : Actor) (n : Nat) (x y : H.Lattice) →
  H.digits4 n x ≡ H.digits4 n y →
  H.digits4 n (act a x) ≡ H.digits4 n (act a y)
descends a n x y p = sym (trans
  (cong (H.digits4 n) (cong (act a) (sym (H.originalIdealWitness n x y p))))
  (trans (cong (H.digits4 n) (actAdd a x (H.powerD n z)))
    (trans (cong (λ q → H.digits4 n (H.addZ (act a x) q)) (actPowerD a n z))
      (H.originalIdealInvariant n (act a x) (twistPower a n (act a z))))))
  where
  z = H.fromPairs (H.tailWitness n x y)

reflects : (a : Actor) (n : Nat) (x y : H.Lattice) →
  H.digits4 n (act a x) ≡ H.digits4 n (act a y) →
  H.digits4 n x ≡ H.digits4 n y
reflects a n x y p = trans (cong (H.digits4 n) (sym (actInverse a x)))
  (trans (descends (inverse a) n (act a x) (act a y) p)
    (cong (H.digits4 n) (actInverse a y)))

-- Concrete section and action on the actual finite digit inventory.
zeroSection : ∀ {n} → H.Digits n → H.Lattice
zeroSection ds = H.encode4 (H.map4 (λ d → d , ((+ 0) , (+ 0))) ds)

digitsDecode : (n : Nat) (x : H.Lattice) →
  H.digits4 n x ≡ H.map4 proj₁ (H.decode4 n x)
digitsDecode n x with H.toPairs x
... | H.four a b c d = refl

sectionDigits : ∀ {n} (ds : H.Digits n) → H.digits4 n (zeroSection ds) ≡ ds
sectionDigits {n} ds = trans (digitsDecode n (zeroSection ds))
  (trans (cong (H.map4 proj₁) (H.decodeEncode4 (H.map4 (λ d → d , ((+ 0) , (+ 0))) ds)))
    (readWrite ds))
  where
  readWrite : ∀ (q : H.Digits n) → H.map4 proj₁ (H.map4 (λ d → d , ((+ 0) , (+ 0))) q) ≡ q
  readWrite (H.four a b c d) = refl

actDigits : (a : Actor) (n : Nat) → H.Digits n → H.Digits n
actDigits a n ds = H.digits4 n (act a (zeroSection ds))

actionSquare : (a : Actor) (n : Nat) (x : H.Lattice) →
  actDigits a n (H.digits4 n x) ≡ H.digits4 n (act a x)
actionSquare a n x = descends a n (zeroSection (H.digits4 n x)) x (sectionDigits (H.digits4 n x))

actionInverse : (a : Actor) (n : Nat) (ds : H.Digits n) →
  actDigits (inverse a) n (actDigits a n ds) ≡ ds
actionInverse a n ds = trans (actionSquare (inverse a) n (act a (zeroSection ds)))
  (trans (cong (H.digits4 n) (actInverse a (zeroSection ds))) (sectionDigits ds))
`;
 let balance=0;for(const c of code){if(c==="(")balance++;if(c===")")balance--;}ok(balance===0,"paren balance");
 return {code,actors:actors.map(a=>({name:a.name,wordLength:a.w.length,twist:a.t})),checks:actors.length*2+2};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/ExceptionalE8NormalizerE6ProjectiveActionExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8DirectionalLatticeExact.agda'));
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8NormalizerHistoryExact.agda')!==r.code)throw Error('source drift');console.log(JSON.stringify({actors:r.actors,checks:r.checks}));}else process.stdout.write(r.code);
