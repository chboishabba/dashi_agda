// Johl Brown / DASHI. Reproducible native indexed free-module source.
const fs=require('node:fs'),path=require('node:path');
const {build}=require('./check_t5_antipodal5_e8_chevalley.cjs');
function generate(source,indexedSource,build){
 const t=build(source),{assert:ok,key,roots,sc,hc,H,T,S,epsilon,index,labelIndex,dot,add,N}=t;
 const rootLabels=indexedSource.split("rootLabels =")[1].split("basisForward :")[0],tr={zer:0,pos:1,neg:2};
 const order=[...rootLabels.matchAll(/\(([^()]*∷ᵥ \[\]ᵥ)\)/g)].map(m=>labelIndex.get(key([...m[1].matchAll(/(zer|pos|neg)/g)].map(x=>tr[x[1]]))));
 ok(order.length===240&&new Set(order).size===240&&!order.includes(undefined),"native indexed root order");
 const perm=[...order,...Array.from({length:8},(_,i)=>240+i)],rev=new Map(perm.map((v,i)=>[v,i]));
 const coeffs=order.map(i=>sc[i]),cartan=order.map(i=>hc[i]),weights=order.map(i=>H.map(h=>3*dot(h,roots[i])/4));
 const gram=S.map((r,i)=>S.map((s,j)=>i===j?1:i>j?dot(r,s)/4:0));
 // Independent formula compared with EVERY ordered basis pair of shared producer.
 const eps=(a,b)=>a.reduce((n,x,i)=>n+x*dot(gram[i],b),0)%2===0?1:-1;
 let pairs=0,terms=0;
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
 let out=[];
 if(i<240&&j<240){const a=order[i],b=order[j],sum=add(roots[a],roots[b]),k=index.get(key(sum)),sign=eps(coeffs[i],coeffs[j]);
 if(k!==undefined)out=[[rev.get(k),3*sign]];
 else if(sum.every(v=>v===0))out=cartan[i].flatMap((v,k)=>v?[[240+k,sign*v]]:[]);
 }else if(i>=240&&j<240){const v=weights[j][i-240];if(v)out=[[j,v]]}
 else if(i<240&&j>=240){const v=-weights[i][j-240];if(v)out=[[i,v]]}
 const expected=T[perm[i]][perm[j]].map(([k,c])=>[rev.get(k),c]).sort((a,b)=>a[0]-b[0]);ok(JSON.stringify(out)===JSON.stringify(expected),"native formula equality "+i+","+j);pairs++;terms+=out.length;
 }
 const ints=x=>x<0?`(- (+ ${-x}))`:`(+ ${x})`,ls=x=>x.map(ints).join(" ∷ ")+" ∷ []",vec=rows=>rows.map(row=>"("+ls(row)+")").join(" Vec.∷\n  ")+" Vec.∷ Vec.[]";
 const code=`module DASHI.Cognition.Teleodynamics.T5Antipodal5E8FreeModuleExact where

-- Johl Brown / DASHI: actual indexed 243+5 coefficient module and bracket.
-- Classical simply-laced lattice construction: Frenkel--Kac; tetracode:
-- Conway--Sloane; Z3² E8 grading: Laurent Manivel. Original Griess M81
-- product is not this bracket. JMD contributions remain separate.
-- Generated coordinate data reuses the original indexed basis and shared
-- executable chart; every ordered basis pair is cross-checked by generator.
-- Source-written, not Agda-kernel checked. Bracket below is 3 times the
-- usual rational bracket in the selected A2 Cartan basis.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_) renaming (_+_ to _+ℕ_)
open import Data.Integer using (ℤ; +_; -_; _+_; _*_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.List.Base as L using (List; []; _∷_; _++_)
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import Data.Fin as Fin
import Data.Vec as Vec
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8IndexedBasisExact as B
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact as Native

Coordinate : Set
Coordinate = B.Coordinate

cartans : List Native.CartanCoordinate
cartans =
  (Native.blockSecondAxis , false) ∷ (Native.blockSecondAxis , true) ∷
  (Native.blockFirstAxis , false) ∷ (Native.blockFirstAxis , true) ∷
  (Native.blockSameSign , false) ∷ (Native.blockSameSign , true) ∷
  (Native.blockOppositeSign , false) ∷ (Native.blockOppositeSign , true) ∷ []

cartanCode : Native.CartanCoordinate → Nat
${["blockSecondAxis","blockFirstAxis","blockSameSign","blockOppositeSign"].flatMap((s,i)=>[`cartanCode (Native.${s} , false) = ${2*i}`,`cartanCode (Native.${s} , true) = ${2*i+1}`]).join("\n")}

code : Coordinate → Nat
code (inj₁ i) = Fin.toℕ i
code (inj₂ h) = 240 +ℕ cartanCode h

rootIndices : List B.RootIndex
rootIndices = Vec.toList (B.allIndices 240)

coordinates : List Coordinate
coordinates = L.map inj₁ rootIndices ++ L.map inj₂ cartans

simpleCoordinates : Vec.Vec (List ℤ) 240
simpleCoordinates =
  ${vec(coeffs)}

-- Three times the rational Cartan coordinates of h_alpha.
cartanCoordinates3 : Vec.Vec (List ℤ) 240
cartanCoordinates3 =
  ${vec(cartan)}

cartanWeights3 : Vec.Vec (List ℤ) 240
cartanWeights3 =
  ${vec(weights)}

cocycleRows : List (List ℤ)
cocycleRows =
  ${gram.map(row=>"("+ls(row)+")").join(" ∷\n  ")} ∷ []

dot : List ℤ → List ℤ → ℤ
dot [] ys = + 0
dot (x ∷ xs) [] = + 0
dot (x ∷ xs) (y ∷ ys) = (x * y) + dot xs ys

even : Nat → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

epsilon : B.RootIndex → B.RootIndex → ℤ
epsilon i j with even (∣ dot (Vec.lookup simpleCoordinates i)
  (L.map (λ row → dot row (Vec.lookup simpleCoordinates j)) cocycleRows) ∣)
... | true = + 1
... | false = - (+ 1)

root : B.RootIndex → List ℤ
root i = L.map B.doubled (Vec.toList (B.rootAt i))

addCoordinates : List ℤ → List ℤ → List ℤ
addCoordinates [] ys = ys
addCoordinates (x ∷ xs) [] = x ∷ xs
addCoordinates (x ∷ xs) (y ∷ ys) = (x + y) ∷ addCoordinates xs ys

equalCoordinates : List ℤ → List ℤ → Bool
equalCoordinates [] [] = true
equalCoordinates [] (y ∷ ys) = false
equalCoordinates (x ∷ xs) [] = false
equalCoordinates (x ∷ xs) (y ∷ ys) with Z._≟_ x y
... | yes p = equalCoordinates xs ys
... | no p = false

findRoot : List ℤ → List B.RootIndex → Maybe B.RootIndex
findRoot r [] = nothing
findRoot r (i ∷ is) with equalCoordinates r (root i)
... | true = just i
... | false = findRoot r is

at : Nat → List ℤ → ℤ
at n [] = + 0
at zero (x ∷ xs) = x
at (suc n) (x ∷ xs) = at n xs

Term : Set
Term = Coordinate × ℤ

Sparse : Set
Sparse = List Term

term : Coordinate → ℤ → Sparse
term i c with Z._≟_ c (+ 0)
... | yes p = []
... | no p = (i , c) ∷ []

cartanTerms : List Native.CartanCoordinate → List ℤ → ℤ → Sparse
cartanTerms [] cs s = []
cartanTerms (h ∷ hs) [] s = []
cartanTerms (h ∷ hs) (c ∷ cs) s =
  term (inj₂ h) (s * c) ++ cartanTerms hs cs s

zeroRoot : List ℤ
zeroRoot = ${ls(Array(8).fill(0))}

rootBracket : (i j : B.RootIndex) → List ℤ → Maybe B.RootIndex → Sparse
rootBracket i j r (just k) = term (inj₁ k) ((+ 3) * epsilon i j)
rootBracket i j r nothing with equalCoordinates r zeroRoot
... | true = cartanTerms cartans (Vec.lookup cartanCoordinates3 i) (epsilon i j)
... | false = []

basisBracket : Coordinate → Coordinate → Sparse
basisBracket (inj₁ i) (inj₁ j) =
  rootBracket i j (addCoordinates (root i) (root j))
    (findRoot (addCoordinates (root i) (root j)) rootIndices)
basisBracket (inj₂ h) (inj₁ i) =
  term (inj₁ i) (at (cartanCode h) (Vec.lookup cartanWeights3 i))
basisBracket (inj₁ i) (inj₂ h) =
  term (inj₁ i) (- (at (cartanCode h) (Vec.lookup cartanWeights3 i)))
basisBracket (inj₂ h) (inj₂ k) = []

sum : {A : Set} → List A → (A → ℤ) → ℤ
sum [] f = + 0
sum (x ∷ xs) f = f x + sum xs f

contribution : Coordinate → Term → ℤ
contribution k (j , c) with code k == code j
... | true = c
... | false = + 0

coefficient : Sparse → Coordinate → ℤ
coefficient ts k = sum ts (contribution k)

C : Coordinate → Coordinate → Coordinate → ℤ
C i j k = coefficient (basisBracket i j) k

-- Actual free module of integer coefficients on the finite native basis.
-- Pointwise equality avoids an assumed function-extensionality axiom.
Module : Set
Module = Coordinate → ℤ

NativeModule : Set
NativeModule = Native.BasisLabel → ℤ

toModule : NativeModule → Module
toModule f i = f (B.basisBackward i)

fromModule : Module → NativeModule
fromModule f x = f (B.basisForward x)

nativeLeft : (f : NativeModule) (x : Native.BasisLabel) →
  fromModule (toModule f) x ≡ f x
nativeLeft f x = cong f (B.basisLeft x)

nativeRight : (f : Module) (i : Coordinate) →
  toModule (fromModule f) i ≡ f i
nativeRight f i = cong f (B.basisRight i)

zeroM : Module
zeroM i = + 0

addM : Module → Module → Module
addM f g i = f i + g i

scaleM : ℤ → Module → Module
scaleM s f i = s * f i

bracket : Module → Module → Module
bracket f g k =
  sum coordinates (λ i → f i * sum coordinates (λ j → g j * C i j k))

nativeBracket : NativeModule → NativeModule → NativeModule
nativeBracket f g = fromModule (bracket (toModule f) (toModule g))

-- Actual coefficient-wise proofs of bilinearity, using the original
-- standard-library integer ring laws rather than authority flags.
sumCong : {A : Set} (xs : List A) (f g : A → ℤ) →
  ((x : A) → f x ≡ g x) → sum xs f ≡ sum xs g
sumCong [] f g p = refl
sumCong (x ∷ xs) f g p = cong₂ _+_ (p x) (sumCong xs f g p)

middleSwap : (a b c d : ℤ) →
  (a + b) + (c + d) ≡ (a + c) + (b + d)
middleSwap a b c d =
  trans (Z.+-assoc a b (c + d))
    (trans (cong (a +_) (sym (Z.+-assoc b c d)))
      (trans (cong (λ z → a + (z + d)) (Z.+-comm b c))
        (trans (cong (a +_) (Z.+-assoc c b d))
          (sym (Z.+-assoc a c (b + d))))))

sumAdd : {A : Set} (xs : List A) (f g : A → ℤ) →
  sum xs (λ x → f x + g x) ≡ sum xs f + sum xs g
sumAdd [] f g = refl
sumAdd (x ∷ xs) f g rewrite sumAdd xs f g =
  middleSwap (f x) (g x) (sum xs f) (sum xs g)

sumScale : {A : Set} (xs : List A) (s : ℤ) (f : A → ℤ) →
  sum xs (λ x → s * f x) ≡ s * sum xs f
sumScale [] s f = sym (Z.*-zeroʳ s)
sumScale (x ∷ xs) s f rewrite sumScale xs s f =
  sym (Z.*-distribˡ-+ s (f x) (sum xs f))

rightDistribute : (a b c : ℤ) → (a + b) * c ≡ a * c + b * c
rightDistribute a b c =
  trans (Z.*-comm (a + b) c)
    (trans (Z.*-distribˡ-+ c a b)
      (cong₂ _+_ (Z.*-comm c a) (Z.*-comm c b)))

mulSwap : (a b c : ℤ) → a * (b * c) ≡ b * (a * c)
mulSwap a b c =
  trans (sym (Z.*-assoc a b c))
    (trans (cong (_* c) (Z.*-comm a b)) (Z.*-assoc b a c))

bracketAddLeft : (f g h : Module) (k : Coordinate) →
  bracket (addM f g) h k ≡ bracket f h k + bracket g h k
bracketAddLeft f g h k =
  trans (sumCong coordinates _ _
    (λ i → rightDistribute (f i) (g i)
      (sum coordinates (λ j → h j * C i j k))))
    (sumAdd coordinates _ _)

bracketAddRight : (f g h : Module) (k : Coordinate) →
  bracket f (addM g h) k ≡ bracket f g k + bracket f h k
bracketAddRight f g h k =
  trans (sumCong coordinates _ _ (λ i →
    trans (cong (f i *_) (trans
      (sumCong coordinates _ _ (λ j → rightDistribute (g j) (h j) (C i j k)))
      (sumAdd coordinates _ _)))
      (Z.*-distribˡ-+ (f i)
        (sum coordinates (λ j → g j * C i j k))
        (sum coordinates (λ j → h j * C i j k)))))
    (sumAdd coordinates _ _)

bracketScaleLeft : (s : ℤ) (f g : Module) (k : Coordinate) →
  bracket (scaleM s f) g k ≡ s * bracket f g k
bracketScaleLeft s f g k =
  trans (sumCong coordinates _ _ (λ i →
    Z.*-assoc s (f i) (sum coordinates (λ j → g j * C i j k))))
    (sumScale coordinates s _)

bracketScaleRight : (s : ℤ) (f g : Module) (k : Coordinate) →
  bracket f (scaleM s g) k ≡ s * bracket f g k
bracketScaleRight s f g k =
  trans (sumCong coordinates _ _ (λ i →
    trans (cong (f i *_) (trans
      (sumCong coordinates _ _ (λ j → Z.*-assoc s (g j) (C i j k)))
      (sumScale coordinates s _)))
      (mulSwap (f i) s (sum coordinates (λ j → g j * C i j k)))))
    (sumScale coordinates s _)

-- Finite structure-tensor Jacobi target; not assumed or promoted.
-- Its proof plus finite-sum exchange supplies arbitrary-vector Jacobi.
tensorJacobi : Coordinate → Coordinate → Coordinate → Coordinate → ℤ
tensorJacobi i j k l = sum coordinates (λ m →
  (C j k m * C i m l) + ((C k i m * C j m l) + (C i j m * C k m l)))

TensorJacobiLaw : Set
TensorJacobiLaw = (i j k l : Coordinate) → tensorJacobi i j k l ≡ + 0

-- Finite-sum exchange, with no assumption about order of enumeration.
sumZero : {A : Set} (xs : List A) → sum xs (λ _ → + 0) ≡ + 0
sumZero [] = refl
sumZero (x ∷ xs) rewrite sumZero xs = refl

sumRightScale : {A : Set} (xs : List A) (f : A → ℤ) (s : ℤ) →
  sum xs f * s ≡ sum xs (λ x → f x * s)
sumRightScale xs f s =
  trans (Z.*-comm (sum xs f) s)
    (trans (sym (sumScale xs s f))
      (sumCong xs _ _ (λ x → Z.*-comm s (f x))))

sumSwap : {A D : Set} (xs : List A) (ys : List D) (f : A → D → ℤ) →
  sum xs (λ x → sum ys (f x)) ≡ sum ys (λ y → sum xs (λ x → f x y))
sumSwap [] ys f = sym (sumZero ys)
sumSwap (x ∷ xs) ys f
  rewrite sumSwap xs ys f =
  sym (sumAdd ys (f x) (λ y → sum xs (λ z → f z y)))

nestedTensor : Coordinate → Coordinate → Coordinate → Coordinate → ℤ
nestedTensor i j k l = sum coordinates (λ m → C j k m * C i m l)

-- Expand the inner bracket coefficient through the second structure constant.
innerExpand : (g h : Module) (i m l : Coordinate) →
  bracket g h m * C i m l ≡
  sum coordinates (λ j → sum coordinates (λ k →
    g j * (h k * (C j k m * C i m l))))
innerExpand g h i m l =
  trans (sumRightScale coordinates _ (C i m l))
    (sumCong coordinates _ _ (λ j →
      trans (Z.*-assoc (g j)
        (sum coordinates (λ k → h k * C j k m)) (C i m l))
        (trans (cong (g j *_) (trans
          (sumRightScale coordinates (λ k → h k * C j k m) (C i m l))
          (sumCong coordinates _ _ (λ k → Z.*-assoc (h k) (C j k m) (C i m l)))))
          (sym (sumScale coordinates (g j) _)))))

-- Exchange m,j,k to j,k,m and factor coefficients back out.
middleExpand : (g h : Module) (i l : Coordinate) →
  sum coordinates (λ m → bracket g h m * C i m l) ≡
  sum coordinates (λ j → sum coordinates (λ k →
    g j * (h k * nestedTensor i j k l)))
middleExpand g h i l =
  trans (sumCong coordinates _ _ (λ m → innerExpand g h i m l))
    (trans (sumSwap coordinates coordinates
      (λ m j → sum coordinates (λ k →
        g j * (h k * (C j k m * C i m l)))))
      (sumCong coordinates _ _ (λ j →
        trans (sumSwap coordinates coordinates (λ m k →
          g j * (h k * (C j k m * C i m l))))
          (sumCong coordinates _ _ (λ k →
            trans (sumScale coordinates (g j) _)
              (cong (g j *_) (sumScale coordinates (h k) _)))))))

Tensor : Set
Tensor = Coordinate → Coordinate → Coordinate → ℤ

evalTensor : Module → Module → Module → Tensor → ℤ
evalTensor f g h K =
  sum coordinates (λ i → sum coordinates (λ j → sum coordinates (λ k →
    f i * (g j * (h k * K i j k)))))

nestedExpand : (f g h : Module) (l : Coordinate) →
  bracket f (bracket g h) l ≡ evalTensor f g h (λ i j k → nestedTensor i j k l)
nestedExpand f g h l =
  sumCong coordinates _ _ (λ i →
    trans (cong (f i *_) (middleExpand g h i l))
      (trans (sym (sumScale coordinates (f i) _))
        (sumCong coordinates _ _ (λ j → sym (sumScale coordinates (f i) _)))))

evalCong : (f g h : Module) (K L : Tensor) →
  ((i j k : Coordinate) → K i j k ≡ L i j k) →
  evalTensor f g h K ≡ evalTensor f g h L
evalCong f g h K L p =
  sumCong coordinates _ _ (λ i → sumCong coordinates _ _ (λ j →
    sumCong coordinates _ _ (λ k → cong (λ v → f i * (g j * (h k * v))) (p i j k))))

evalAdd : (f g h : Module) (K L : Tensor) →
  evalTensor f g h (λ i j k → K i j k + L i j k) ≡
  evalTensor f g h K + evalTensor f g h L
evalAdd f g h K L =
  trans (sumCong coordinates _ _ (λ i →
    trans (sumCong coordinates _ _ (λ j →
      trans (sumCong coordinates _ _ (λ k →
        trans (cong (λ v → f i * (g j * v))
          (Z.*-distribˡ-+ (h k) (K i j k) (L i j k)))
          (trans (cong (f i *_) (Z.*-distribˡ-+ (g j) (h k * K i j k) (h k * L i j k)))
            (Z.*-distribˡ-+ (f i) (g j * (h k * K i j k)) (g j * (h k * L i j k))))))
        (sumAdd coordinates _ _)))
      (sumAdd coordinates _ _)))
    (sumAdd coordinates _ _)

-- Cyclic variable exchange on the original finite coordinate inventory.
rotateSum : (K : Tensor) →
  sum coordinates (λ i → sum coordinates (λ j → sum coordinates (λ k → K i j k))) ≡
  sum coordinates (λ k → sum coordinates (λ i → sum coordinates (λ j → K i j k)))
rotateSum K =
  trans (sumCong coordinates _ _ (λ i → sumSwap coordinates coordinates (K i)))
    (sumSwap coordinates coordinates (λ i k → sum coordinates (λ j → K i j k)))

evalRotate : (f g h : Module) (K : Tensor) →
  evalTensor g h f (λ j k i → K i j k) ≡ evalTensor f g h K
evalRotate f g h K =
  trans (rotateSum (λ j k i → g j * (h k * (f i * K i j k))))
    (sumCong coordinates _ _ (λ i → sumCong coordinates _ _ (λ j →
      sumCong coordinates _ _ (λ k →
        trans (cong (g j *_) (mulSwap (h k) (f i) (K i j k)))
          (mulSwap (g j) (f i) (h k * K i j k))))))

evalZero : (f g h : Module) → evalTensor f g h (λ i j k → + 0) ≡ + 0
evalZero f g h =
  trans (sumCong coordinates _ _ (λ i →
    trans (sumCong coordinates _ _ (λ j →
      trans (sumCong coordinates _ _ (λ k →
        trans (cong (λ v → f i * (g j * v)) (Z.*-zeroʳ (h k)))
          (trans (cong (f i *_) (Z.*-zeroʳ (g j))) (Z.*-zeroʳ (f i)))))
        (sumZero coordinates)))
      (sumZero coordinates)))
    (sumZero coordinates)

tensorSplit : (i j k l : Coordinate) →
  tensorJacobi i j k l ≡
  nestedTensor i j k l + (nestedTensor j k i l + nestedTensor k i j l)
tensorSplit i j k l =
  trans (sumAdd coordinates _ _)
    (cong (nestedTensor i j k l +_) (sumAdd coordinates _ _))

-- The universal Jacobi reduction is an actual proof body. Only the finite
-- structure-tensor identity remains as an explicit input.
jacobiFromTensor : TensorJacobiLaw → (f g h : Module) (l : Coordinate) →
  bracket f (bracket g h) l +
    (bracket g (bracket h f) l + bracket h (bracket f g) l) ≡ + 0
jacobiFromTensor law f g h l =
  trans (cong₂ _+_ (nestedExpand f g h l)
    (cong₂ _+_
      (trans (nestedExpand g h f l)
        (evalRotate f g h (λ i j k → nestedTensor j k i l)))
      (trans (nestedExpand h f g l)
        (trans (evalRotate g h f (λ j k i → nestedTensor k i j l))
          (evalRotate f g h (λ i j k → nestedTensor k i j l))))))
    (trans (cong (evalTensor f g h (λ i j k → nestedTensor i j k l) +_)
      (sym (evalAdd f g h (λ i j k → nestedTensor j k i l) (λ i j k → nestedTensor k i j l))))
      (trans (sym (evalAdd f g h (λ i j k → nestedTensor i j k l)
        (λ i j k → nestedTensor j k i l + nestedTensor k i j l)))
        (trans (evalCong f g h _ _ (λ i j k →
          trans (sym (tensorSplit i j k l)) (law i j k l)))
          (evalZero f g h))))
`;
 return {code,pairs,terms};
}
const dir=path.join(__dirname,'..'),out=path.join(dir,'DASHI/Cognition/Teleodynamics/T5Antipodal5E8FreeModuleExact.agda');
const r=generate(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8'),fs.readFileSync(path.join(dir,'DASHI/Cognition/Teleodynamics/T5Antipodal5E8IndexedBasisExact.agda'),'utf8'),build);
if(process.argv.includes('--check')){if(fs.readFileSync(out,'utf8')!==r.code)throw Error('source drift');console.log(JSON.stringify({pairs:r.pairs,terms:r.terms}));}else process.stdout.write(r.code);
