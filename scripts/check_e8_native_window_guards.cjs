// Johl Brown / DASHI, ChatGPT-assisted. Exact native guard input witnesses, original window and classical Horner bounds retained.
function audit(data,old,receiver,lexFactory,patchFactory,enumerator){
 const a=receiver(data),l=lexFactory(data,receiver),p=patchFactory(data,receiver,lexFactory,enumerator),{q,sign,eq,plus,sub,mul,neg,dot,mv,M,P,roots}=a;
 const ok=(b,s)=>{if(!b)throw Error(s)},z=q(0),half=q(1,0,2),I=Array.from({length:8},(_,i)=>i),J=Array.from({length:6},(_,i)=>i),constant=x=>J.map(j=>j===0?x:z),pa=(a,b)=>a.map((x,i)=>plus(x,b[i])),ps=(a,b)=>a.map((x,i)=>sub(x,b[i])),sc=(a,c)=>a.map(x=>mul(x,c)),pd=(r,u)=>r.reduce((s,x,i)=>pa(s,sc(u[i],x)),constant(z)),abs=t=>sign(t)<0?neg(t):t;
 const b=I.slice(0,4).map(j=>M.map(r=>r[j])),shifted=y=>y.map((t,i)=>[t,...b.map(r=>r[i]),z]);
 const isqrt=n=>{let lo=0n,hi=n+1n;while(hi-lo>1n){let m=(lo+hi)/2n;if(m*m<=n)lo=m;else hi=m}return lo};
 let count=0,zero=0,strict=0,maxBits=0,guards=0,maxLeading=0,primal=0,dual=0;const witnesses=new Map();
 function nonnegative(x){
  ok(sign(x)>=0,"negative order witness");count++;if(!sign(x)){zero++;ok(x[0]===0n&&x[1]===0n,"noncanonical zero");return}
  strict++;const key=x.map(String).join(",");if(witnesses.has(key))return;
  const [aa,bb,d]=x;for(let bits=0;bits<=512;bits++){const D=1n<<BigInt(bits),lo=isqrt(5n*D*D),hi=lo+1n,num=aa*D+bb*(bb>=0n?lo:hi);if(num>0n){ok(lo*lo<=5n*D*D&&hi*hi>=5n*D*D,"bracket");maxBits=Math.max(maxBits,bits);witnesses.set(key,{scalar:x.map(String),lower:[String(lo),String(D)],upper:[String(hi),String(D)],positiveNumerator:String(num),denominator:String(d*D)});return}}
  throw Error("unresolved scalar");
 }
 function guard(poly,e){
  const k=poly.findIndex(x=>sign(x)!==0);ok(k>=0&&sign(poly[k])>0,"leading sign");guards++;maxLeading=Math.max(maxLeading,k);
  for(let j=0;j<k;j++)nonnegative(poly[j]);nonnegative(poly[k]);
  const tail=poly.slice(k+1);let budget=z;for(const x of tail){const v=abs(x);nonnegative(sub(v,x));nonnegative(plus(v,x));budget=plus(budget,v)}
  nonnegative(sub(half,e));nonnegative(e);ok(sign(e)>0,"positive scale");
  nonnegative(sub(mul(half,poly[k]),mul(e,budget)));
 }
 function inspect(y,c,e){
  l.verify(y,c);ok(sign(sub(c.epsilon,e))>=0,"common scale");
  if(c.kind==="inside"){primal++;for(const r of roots)guard(ps(constant(q(4)),pd(r,c.lift)),e)}
  else{dual++;let n=I.map(()=>z),mass=z;for(const [i,w] of c.weights){nonnegative(w);mass=plus(mass,w);n=a.vadd(n,a.vs(roots[i],w))}nonnegative(mass);guard(ps(pd(n,shifted(y)),constant(mul(q(4),mass))),e)}
 }
 const oldCases=old.receipts.map(t=>{const y=t.y.map(x=>q(...x));return {y,c:l.classify(y)}});
 const common=oldCases.reduce((e,t)=>l.min(e,t.c.epsilon),half);for(const t of oldCases)inspect(t.y,t.c,common);
 const patches=[p.enumerate(I.map(()=>z),q(1)),p.enumerate(mv(P,a.source(data.orbits[0].representative)),q(0))];
 for(const patch of patches){ok(patch.complete,"patch");const e=q(...patch.epsilon);for(const d of patch.decisions){const y=d.internal.map(x=>q(...x));const c=l.classify(y);ok((c.kind==="inside")===d.accepted,"same decision");inspect(y,c,e)}}
 const result={points:primal+dual,primal,dual,guards,maxLeading,comparisons:count,exactZeros:zero,positiveComparisons:strict,uniquePositiveWitnesses:witnesses.size,maxDyadicPrecisionBits:maxBits,examples:[...witnesses.values()].slice(0,6),scope:"exact Q(sqrt5) guard and rational bracket replay; no Agda kernel or GPU"};
 return {result,witnesses:[...witnesses.values()]};
}
module.exports={audit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,'..',p),'utf8'));const x=audit(read('outputs/e8_elser_sloane_window_exact_receipt.json'),read('Docs/receipts/E8LiteralWindowThreeWay20261207.json'),require('./e8_literal_window_receiver.cjs').receiver,require('./e8_window_lex_shift.cjs').lexReceiver,require('./e8_window_lex_patch.cjs').patchReceiver,require('./e8_model_set_enumerate.cjs').enumerator);console.log(JSON.stringify(process.argv.includes('--all-witnesses')?x:x.result,null,2));}
