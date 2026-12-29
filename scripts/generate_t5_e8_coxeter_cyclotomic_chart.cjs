// Johl Brown / DASHI: original E8 cyclotomic chart and trace audit.
const fs=require('node:fs'),path=require('node:path');
function generate(owner,directional,sourceChart,quotient){
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),edges=[...owner.match(/edges = \((.*)\)/)[1].matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]),G=I.map((r,i)=>r.map((x,j)=>2*x-Number(edges.some(([a,b])=>a===i&&b===j||b===i&&a===j)))),S=I.map((_,k)=>I.map((r,i)=>r.map((x,j)=>x-(i===k?G[k][j]:0))));
 const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0))),tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),mv=(a,b)=>a.map(r=>r.reduce((s,v,i)=>s+v*b[i],0)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(b,m)=>{if(!b)throw Error(m)},addM=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j])),scaleM=(a,k)=>a.map(r=>r.map(x=>x*k)),c=S.reduce((v,s)=>mm(s,v),I),p=[I];for(let i=1;i<31;i++)p.push(mm(c,p[i-1]));
 const B=tr(p.slice(0,8).map(a=>a.map(r=>r[0])));
 function inv(M){let a=M.map((r,i)=>[...r,...I[i]]);for(let j=0;j<8;j++){let i=a.findIndex((r,i)=>i>=j&&Math.abs(r[j])>1e-12);ok(i>=0,"inverse");[a[i],a[j]]=[a[j],a[i]];let d=a[j][j];a[j]=a[j].map(x=>x/d);for(let i=0;i<8;i++)if(i!==j){let d=a[i][j];a[i]=a[i].map((x,k)=>x-d*a[j][k])}}let m=a.map(r=>r.slice(8).map(Math.round));ok(eq(mm(M,m),I)&&eq(mm(m,M),I),"integral inverse");return m}
 const Bi=inv(B);for(let j=0;j<8;j++)inv(tr(p.slice(0,8).map(a=>a.map(r=>r[j]))));
 const reduce=v=>{let x=v.slice();while(x.length>8){let k=x.length-1,n=x.pop();for(const [i,a] of [[0,-1],[1,-1],[3,1],[4,1],[5,1],[7,-1]])x[k-8+i]+=a*n}return [...x,...Array(8-x.length).fill(0)]};
 const prod=(a,b)=>{let x=Array(15).fill(0);for(let i=0;i<8;i++)for(let j=0;j<8;j++)x[i+j]+=a[i]*b[j];return reduce(x)};
 const zeta=I[1],one=I[0],powers=[one];for(let i=1;i<=60;i++)powers.push(prod(zeta,powers[i-1]));ok(eq(powers[30],one),"order");
 const P=tr(powers.slice(1,9));ok(eq(mm(c,B),mm(B,P)),"cyclic chart");
 const w=p[10],g=p[6],A=addM(g,p[24]),F=addM(I,A),D=addM(I,scaleM(w,-1));
 const conj=x=>x.reduce((s,v,i)=>s.map((u,j)=>u+v*powers[(30-i)%30][j]),Array(8).fill(0));
 const gcd=(a,b)=>b?gcd(b,a%b):a,mu=n=>{let v=1;for(let p=2;p<=n;p++)if(n%p===0){n/=p;v=-v;if(n%p===0)return 0}return v};
 const trace=k=>[1,2,3,5,6,10,15,30].reduce((s,d)=>s+(k%d===0?d*mu(30/d):0),0),traceV=x=>x.reduce((s,v,i)=>s+v*trace(i),0),alpha=[3,-3,0,1,-1,1,2,-2],H=mm(tr(B),mm(G,B));
 ok(eq(conj(alpha),alpha),"real trace weight");
 let traceChecks=0;for(let i=0;i<8;i++)for(let j=0;j<8;j++){ok(traceV(prod(alpha,prod(I[i],conj(I[j]))))===15*H[i][j],"trace metric");traceChecks++}
 const roots=new Map(),todo=[I[0]],key=x=>x.join(",");roots.set(key(I[0]),I[0]);for(let i=0;i<todo.length;i++)for(const m of S){let x=mv(m,todo[i]);if(!roots.has(key(x))){roots.set(key(x),x);todo.push(x)}}ok(todo.length===240,"root inventory");
 let rootChecks=0;for(const x of todo)for(const y of todo){const a=mv(Bi,x),b=mv(Bi,y);ok(traceV(prod(alpha,prod(a,conj(b))))===15*x.reduce((s,v,i)=>s+v*mv(G,y)[i],0),"actual root trace");rootChecks++}
 const modes=[1,7,11,13,17,19,23,29],phys=modes.filter(m=>[1,4].includes(m%5)),internal=modes.filter(m=>[2,3].includes(m%5));
 // Exact Fourier identity using powers in Z[zeta30]; no floating roots.
 const embedding=(a,m)=>a.reduce((s,v,i)=>s.map((u,j)=>u+v*powers[(m*i)%30][j]),Array(8).fill(0));
 const sum=xs=>xs.reduce((s,x)=>s.map((v,i)=>v+x[i]),Array(8).fill(0));
 let fourierChecks=0;for(let i=0;i<8;i++)for(let j=0;j<8;j++){let a=I[i],b=I[j];const z=sum(modes.map(m=>prod(embedding(alpha,m),prod(embedding(a,m),conj(embedding(b,m))))));ok(eq(z,one.map(v=>v*15*H[i][j])),"exact spectral metric");fourierChecks++}
 // CRT primitive root substitution: w=ζ^10, g=ζ^6, ζ=-wg.
 ok(eq(powers[1],prod(powers[10],powers[6]).map(v=>-v)),"CRT generator");
 // mod 3 Phi30 = Phi10^2. Original quotient coordinates of all
 // 6561 points in cyclic basis; reduction by Phi10 has 81 values.
 const U=JSON.parse(owner.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]")),mod=x=>(x%3+3)%3;
 function red4(a){let x=a.slice();while(x.length>4){let n=x.pop(),k=x.length-4;for(const [i,v] of [[0,-1],[1,1],[2,-1],[3,1]])x[k+i]+=v*n}return [...x,...Array(4-x.length).fill(0)].map(mod)}
 const K=tr(I.slice(0,4).map(e=>mv(U,mv(B,e)).map(mod))),fibres=new Map();let residueChecks=0;
 for(let n=0;n<6561;n++){let a=I.map((_,i)=>Math.floor(n/3**i)%3),r=red4(a),q=mv(U,mv(B,a)).map(mod);ok(eq(q,mv(K,r).map(mod)),"actual original U reduction");let s=key(r);if(fibres.has(s))ok(fibres.get(s)===key(q),"well-defined");fibres.set(s,key(q));residueChecks++}
 ok(fibres.size===81&&new Set(fibres.values()).size===81,"first layer bijection");
 const vars="abcdefghijklmnop",v=i=>({v:i}),cn=n=>({c:n}),add=(a,b)=>({op:"+",a,b}),times=(a,b)=>({op:"*",a,b}),vec=I.map((_,i)=>v(i)),other=vec.map((_,i)=>v(i+8)),z=n=>n<0?`(-[1+ ${-n-1} ])`:`(+ ${n})`;
 const lin=(r,x)=>{const ts=r.flatMap((a,i)=>a===0?[]:[a===1?x[i]:times(cn(a),x[i])]);return ts.length?ts.reduce(add):cn(0)},app=(m,x)=>m.map(r=>lin(r,x)),expr=(e,sol=false)=>e.v!==undefined?vars[e.v]:e.c!==undefined?(sol?`con ${z(e.c)}`:z(e.c)):`(${expr(e.a,sol)} ${sol?":"+e.op:e.op} ${expr(e.b,sol)})`,vs=n=>vars.slice(0,n).split("").join(" ");
 function parse(name){const start=directional.indexOf("\n"+name+" (v8 a b c d e f g h) = v8\n");ok(start>=0,"missing original "+name);const s=directional.slice(start).split("\n\n")[0].split("\n").slice(2).join(" "),tokens=s.match(/\(|\)|[^\s()]+/g);let i=0;function read(){let x=tokens[i++];if(vars.slice(0,8).includes(x)&&x.length===1)return v(vars.indexOf(x));ok(x==="(","parse");let op=tokens[i++],e;if(op==="Z.+")e=cn(+tokens[i++]);else if(op==="Z.-"){let q=read();e=cn(-q.c)}else{ok(op==="Z._+_"||op==="Z._*_","op");let a=read(),b=read();e=op==="Z._+_"?add(a,b):times(a,b)}ok(tokens[i++]===")","close");return e}let es=[];while(i<tokens.length)es.push(read());return es}
 const subst=(es,x)=>es.map(e=>{function f(e){return e.v!==undefined?x[e.v]:e.c!==undefined?e:{op:e.op,a:f(e.a),b:f(e.b)}}return f(e)}),ev=(e,x)=>e.v!==undefined?x[e.v]:e.c!==undefined?e.c:e.op==="+"?ev(e.a,x)+ev(e.b,x):ev(e.a,x)*ev(e.b,x),mat=es=>es.map(e=>I.map(x=>ev(e,x)));
 const def=(name,m)=>`${name} : Lattice → Lattice\n${name} (v8 ${vs(8)}) = v8\n  ${app(m,vec).map(e=>expr(e)).join("\n  ")}\n`;
 const proof=(name,l,r,n)=>`${name} : ∀ (${vs(n)} : ℤ) → ${expr(l)} ≡ ${expr(r)}\n${name} ${vs(n)} = solve ${n} (λ ${vs(n)} → ${expr(l,true)} := ${expr(r,true)}) refl ${vs(n)}\n`;
 const vp=(name,stmt,l,r)=>l.map((e,i)=>proof(name+i,e,r[i],8)).join("\n")+`${name} : ${stmt}\n${name} (v8 ${vs(8)}) = v8Cong\n  ${l.map((_,i)=>`(${name+i} ${vs(8)})`).join("\n  ")}\n`;
 let code=`module DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact where

-- Johl Brown / DASHI: integral cyclic chart on the ORIGINAL E8 lattice.
-- Classical Coxeter and cyclotomic fields, E8 trace lattice and
-- Elser--Sloane geometry retain original attribution. No novelty claim
-- for Z[zeta30] itself. Source-written; not kernel checked.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
open E using (V8; v8; v8Cong)

Lattice : Set
Lattice = V8 ℤ

${def("toLattice",B)}
${def("fromLattice",Bi)}
${def("coxeter",c)}
-- Multiplication by z in Z[z]/(z^8+z^7-z^5-z^4-z^3+z+1).
${def("zetaStep",P)}
`;
 code+=vp("chartLeft","(x : Lattice) → fromLattice (toLattice x) ≡ x",app(Bi,app(B,vec)),vec);
 code+=vp("chartRight","(x : Lattice) → toLattice (fromLattice x) ≡ x",app(B,app(Bi,vec)),vec);
 code+=vp("coxeterWeld","(x : Lattice) → coxeter (toLattice x) ≡ toLattice (zetaStep x)",app(c,app(B,vec)),app(B,app(P,vec)));
 for(const [name,original,M] of [["phase","phaseZ",w],["refinement","refineZ",D],["golden","inflateZ",F]]){
 const es=parse(original);ok(eq(mat(es),M),"original "+name);
 const m=mm(Bi,mm(M,B));code+=def(name+"Polynomial",m);
 code+=vp(name+"Weld",`(x : Lattice) → E.${original} (toLattice x) ≡ toLattice (${name}Polynomial x)`,subst(es,app(B,vec)),app(B,app(m,vec)));
 }
 const dot=(a,b)=>a.map((x,i)=>times(x,b[i])).reduce(add),bil=(M,x,y)=>dot(x,app(M,y));
 code+=`\nmetric : Lattice → Lattice → ℤ\nmetric (v8 ${vs(8)}) (v8 i j k l m n o p) = ${expr(bil(G,vec,other))}\n\n-- Cleared trace pairing Tr(15 alpha * x * conjugate y), exact integer.\ntrace15 : Lattice → Lattice → ℤ\ntrace15 (v8 ${vs(8)}) (v8 i j k l m n o p) = ${expr(bil(scaleM(H,15),vec,other))}\n\n`;
 code+=proof("traceWeldBody",times(cn(15),bil(G,app(B,vec),app(B,other))),bil(scaleM(H,15),vec,other),16);
 code+=`traceWeld : (x y : Lattice) → (+ 15) * metric (toLattice x) (toLattice y) ≡ trace15 x y\ntraceWeld (v8 ${vs(8)}) (v8 i j k l m n o p) = traceWeldBody ${vs(16)}\n`;
 code+=`\nstepPower : Nat → Lattice → Lattice\nstepPower zero x = x\nstepPower (suc n) x = zetaStep (stepPower n x)\n\n${def("identity30",p[30])}\n`;
 // independent polynomial identities with direct linear receiver, no exponent reduction at runtime
 const pm=Array.from({length:31},(_,i)=>tr(I.map(e=>prod(powers[i],e))));
 ok(eq(pm[30],I),"companion order");
 code+=def("zetaThirtyMatrix",pm[30]);code+=vp("zetaThirtyIdentity","(x : Lattice) → zetaThirtyMatrix x ≡ x",app(pm[30],vec),vec);
 // Exact source stepPower 30 reduction via generated expression would be huge; use explicit linear composition chain.
 for(let n=2;n<=30;n++){code+=def("zetaPower"+n,pm[n]);code+=vp("stepPower"+n,`(x : Lattice) → zetaStep (${n===2?"zetaStep":"zetaPower"+(n-1)} x) ≡ zetaPower${n} x`,app(P,app(pm[n-1],vec)),app(pm[n],vec));}
 code+=`\nzetaThirty : (x : Lattice) → stepPower 30 x ≡ x\nzetaThirty x = trans (stepThirty x) (zetaThirtyIdentity x)\n  where\n`;
 // Use zetaPower30 definitional identity (same generated expression).
 for(let n=2;n<=30;n++){code+=`  step${n} : (x : Lattice) → stepPower ${n} x ≡ zetaPower${n} x\n  step${n} x = ${n===2?"stepPower2 x":`trans (cong zetaStep (step${n-1} x)) (stepPower${n} x)`}\n`}
 code=code.replace("stepThirty x","step30 x");
 let balance=0;for(const ch of code){if(ch==="(")balance++;if(ch===")")balance--;}ok(balance===0,"balanced");
 return {code,traceChecks,rootChecks,fourierChecks,residueChecks,phys,internal,B,Bi,H,K,alpha,cyclicBasisCount:8};
}
const root=path.join(__dirname,'..'),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const r=generate(read('scripts/exceptional_e8_centralizer_transport.py'),read('DASHI/Cognition/Teleodynamics/T5E8DirectionalLatticeExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8ElserSloaneSourceChartExact.agda'),read('DASHI/Cognition/Teleodynamics/T5E8GoldenQuotientExact.agda'));
if(process.argv.includes('--check')){if(read('DASHI/Cognition/Teleodynamics/T5E8CoxeterCyclotomicChartExact.agda')!==r.code)throw Error('source drift');const {code,...receipt}=r;console.log(JSON.stringify(receipt,null,2));}else process.stdout.write(r.code);
