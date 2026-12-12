// Johl Brown / DASHI, ChatGPT-assisted. Literal source receipts; original geometry and constructive order retained.
function produce(data,old,lexReceipt,patchReceipt,receiver,lexFactory,patchFactory,enumerator){
 const a=receiver(data),l=lexFactory(data,receiver),p=patchFactory(data,receiver,lexFactory,enumerator),{q,sign,eq,plus,sub,mul,neg,dot,mv,P,M,roots}=a;
 const ok=(b,s)=>{if(!b)throw Error(s)},I=Array.from({length:8},(_,i)=>i),J=Array.from({length:6},(_,i)=>i),z=q(0),one=q(1),half=q(1,0,2),four=q(4),read=x=>q(...x),str=x=>x.map(String),constant=x=>J.map(j=>j===0?x:z),pa=(u,v)=>u.map((x,i)=>plus(x,v[i])),ps=(u,v)=>u.map((x,i)=>sub(x,v[i])),sc=(u,c)=>u.map(x=>mul(c,x)),pd=(r,u)=>r.reduce((s,x,i)=>pa(s,sc(u[i],x)),constant(z)),eqp=(u,v)=>u.every((x,i)=>eq(x,v[i])),ab=x=>sign(x)<0?neg(x):x;
 const basis=I.slice(0,4).map(j=>M.map(row=>row[j])),shifted=y=>y.map((x,i)=>[x,...basis.map(b=>b[i]),z]);
 function isqrt(n){let l=0n,u=n+1n;while(u-l>1n){let m=(l+u)/2n;if(m*m<=n)l=m;else u=m}return l}
 const stats={cases:0,primal:0,dual:0,guards:0,projectionCoefficients:0,dualFixedCoefficients:0,orderChecks:0,maxBracketBits:0};
 function inspect(raw,collect=true){
  const y=raw.y.map(read),e=read(raw.scale),c=raw.certificate,Y=shifted(y),signs=[];
  const nn=x=>{ok(sign(x)>=0,"negative order");if(sign(x)>0)signs.push(x);if(collect)stats.orderChecks++};
  const pos=x=>{ok(sign(x)>0,"nonpositive order");nn(x)};
  pos(e);nn(sub(one,e));
  function guard(poly){const k=poly.findIndex(x=>sign(x)!==0);ok(k>=0,"zero guard");pos(poly[k]);let budget=z;for(const x of poly.slice(k+1)){let t=ab(x);nn(t);budget=plus(budget,t)}nn(sub(mul(half,poly[k]),mul(e,budget)));if(collect)stats.guards++}
  if(c.kind==="inside"){
   const u=c.lift.map(row=>row.map(read));ok(u.length===8&&u.every(row=>row.length===6),"lift dimensions");
   for(const i of I){ok(eqp(pd(M[i],u),Y[i]),"projection identity");if(collect)stats.projectionCoefficients+=6}
   for(const r of roots)guard(ps(constant(four),pd(r,u)));
   if(collect)stats.primal++;
  }else{
   ok(c.kind==="outside"&&c.weights.length>0&&c.weights.length<=5,"dual inventory");let n=I.map(()=>z),mass=z;
   const used=new Set();for(const [i,s] of c.weights){ok(Number.isInteger(i)&&i>=0&&i<240&&!used.has(i),"support index");used.add(i);const w=read(s);nn(w);mass=plus(mass,w);n=a.vadd(n,a.vs(roots[i],w))}
   for(const j of I){const r=n.reduce((s,x,i)=>plus(s,mul(x,M[i][j])),z);ok(eq(r,n[j]),"dual row fixed");if(collect)stats.dualFixedCoefficients++}
   guard(ps(pd(n,Y),constant(mul(four,mass))));if(collect)stats.dual++;
  }
  let bits=0,L,U,D;
  for(;bits<=512;bits++){D=1n<<BigInt(bits);L=isqrt(5n*D*D);U=L+1n;
    if(signs.every(([aa,b])=>aa*D+b*(b>=0n?L:U)>0n))break;
  }
  ok(bits<=512&&L*L<=5n*D*D&&U*U>=5n*D*D,"native bracket");
  if(collect){stats.cases++;stats.maxBracketBits=Math.max(stats.maxBracketBits,bits)}
  return {lower:[String(L),String(D)],upper:[String(U),String(D)],bits};
 }
 const groups=[];
 const cases=old.receipts.map((t,i)=>{const c=lexReceipt.certificates[i];ok(t.label===c.label,"literal old receipt alignment");const raw={label:t.label,y:t.y,scale:lexReceipt.commonEpsilon,certificate:c};return {...raw,bracket:inspect(raw)}});
 groups.push({name:"Fixtures",cases});
 const zero=I.map(()=>z),queries=[["Origin",zero,z],["Unit",zero,one],["RootShell",zero,q(25,0,4)],["Shifted",mv(P,a.source(data.orbits[0].representative)),z]];
 for(let j=0;j<queries.length;j++){
  const [name,center,radius]=queries[j],patch=p.enumerate(center,radius);ok(patch.complete,"patch incomplete");const prior=patchReceipt.patches[j];ok(patch.decisions.length===prior.decisions&&patch.candidates.length===prior.admissions&&eq(read(patch.epsilon),read(prior.epsilon)),"parallel patch receipt mismatch");
  const cs=patch.decisions.map((d,i)=>{const raw={label:name+" "+i,y:d.internal,scale:patch.epsilon,certificate:d.certificate};ok((raw.certificate.kind==="inside")===d.accepted,"patch decision");return {...raw,bracket:inspect(raw)}});
  groups.push({name,cases:cs});
 }
 const reject=raw=>{try{inspect(raw,false);return false}catch(e){return true}};
 const good=cases.find(c=>c.certificate.kind==="inside"),bad=cases.find(c=>c.certificate.kind==="outside");
 const corrupt=JSON.parse(JSON.stringify(good));corrupt.certificate.lift[0][0]=str(plus(read(corrupt.certificate.lift[0][0]),one));
 const weight=JSON.parse(JSON.stringify(bad));weight.certificate.weights[0][1]=str(q(-1));
 const controls={wrongProjection:reject(corrupt),negativeWeight:reject(weight),unsafeScale:reject({...good,scale:["2","0","1"]}),nonpositiveScale:reject({...good,scale:["0","0","1"]})};ok(Object.values(controls).every(Boolean),"negative control");
 return {groups,stats,controls,inventory:groups.map(g=>({name:g.name,cases:g.cases.length,inside:g.cases.filter(c=>c.certificate.kind==="inside").length})),scope:"exact JS replay of native checker premises and source generation; Agda kernel not executed"};
}
function render(result){
 const dir="DASHI/Cognition/Teleodynamics/",prefix="T5E8NativeBishopWindowReplay",ns="DASHI.Cognition.Teleodynamics.",out=[];
 const zi=x=>BigInt(x)>=0n?`(+ ${x})`:`(-[1+ ${-BigInt(x)-1n} ])`,rat=(n,d)=>`(${zi(n)} / ${d})`,quad=([a,b,d])=>`(Q.quad ${rat(a,d)} ${rat(b,d)})`,vec=xs=>"("+xs.join(" V.∷ ")+" V.∷ V.[])",
 list=xs=>"("+xs.join(" ∷ ")+" ∷ [])",vf=xs=>`(λ i → V.lookup ${vec(xs)} i)`,fin=i=>`(Fin.fromℕ< (toWitness {a? = NP._<?_ ${i} 240} _))`;
 for(const group of result.groups)for(let j=0;j<group.cases.length;j+=48){
  const name=prefix+group.name+(group.cases.length>48?String(j/48).padStart(2,"0"):"")+"Exact";
  const head=`module ${ns+name} where

-- Generated from literal existing window receipts. Johl Brown / DASHI,
-- ChatGPT-assisted; Elser--Sloane, Bishop and Farkas retain attribution.
-- Kernel acceptance and normalization costs are not yet qualified.
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Unnormalised using (_/_)
import Data.Vec.Base as V
import Data.Fin.Base as Fin
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable.Core using (toWitness)
import ${ns}T5E8NativeBishopQuadraticGuardReadExact as Q
import ${ns}T5E8NativeBishopWindowCheckExact as C

`;
  const text=group.cases.slice(j,j+48).map((c,i)=>{
    const n="case"+(j+i),b=c.bracket,cert=c.certificate;
    const raw=cert.kind==="inside"?`(C.rawPrimal ${vf(cert.lift.map(p=>list(p.map(quad))))})`:
      `(C.rawDual ${cert.weights.length} ${vf(cert.weights.map(([k])=>fin(k)))} ${vf(cert.weights.map(([,w])=>quad(w)))})`;
    return `-- ${c.label.replace(/[\r\n]/g," ")}\n${n} : C.Case\n${n} = C.receipt ${quad(c.scale)} ${vf(c.y.map(quad))} (C.bracket ${rat(...b.lower)} ${rat(...b.upper)}) ${raw}\n\n${n}Verified : C.Verified ${n}\n${n}Verified = C.extract {m = C.checkCase ${n}} C.found\n`;
  }).join("\n");
  out.push({path:dir+name+".agda",content:head+text});
 }
 out.push({path:dir+prefix+"Everything.agda",content:`module ${ns+prefix}Everything where\n\n-- Opt-in full certificate normalization aggregate.\n`+out.map(x=>"import "+x.path.slice(0,-5).replaceAll("/",".")).join("\n")+"\n"});
 return out;
}
module.exports={produce,render};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),root=path.join(__dirname,'..'),read=p=>JSON.parse(fs.readFileSync(path.join(root,p),'utf8'));const out=produce(read('outputs/e8_elser_sloane_window_exact_receipt.json'),read('Docs/receipts/E8LiteralWindowThreeWay20261207.json'),read('Docs/receipts/E8WindowLexShift20261207.json'),read('Docs/receipts/E8LexPatchAndFormalSerialization20261207.json'),require('./e8_literal_window_receiver.cjs').receiver,require('./e8_window_lex_shift.cjs').lexReceiver,require('./e8_window_lex_patch.cjs').patchReceiver,require('./e8_model_set_enumerate.cjs').enumerator);const generated=render(out);for(const x of generated){const p=path.join(root,x.path);if(process.argv.includes('--write'))fs.writeFileSync(p,x.content);else if(fs.readFileSync(p,'utf8')!==x.content)throw Error('generated source mismatch '+x.path)}const {groups,...receipt}=out;console.log(JSON.stringify(receipt,null,2));}
