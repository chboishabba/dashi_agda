// Johl Brown / DASHI. Produce rational square-root bracket witnesses
// for all nonnegative comparisons in the actual serialized receipts.
const fs=require('node:fs'),path=require('node:path');
const {receiver}=require('./e8_literal_window_receiver.cjs');
const audit=function audit(data,receipt,receiver){
 const a=receiver(data),{q,sign,dot,vs,vadd,roots,verifySerialized,deserializePoint,deserialize}=a,ok=(b,m)=>{if(!b)throw Error(m)};
 const plus=(x,y)=>vadd([x],[y])[0],sub=(x,y)=>plus(x,vs([y],q(-1))[0]);
 const isqrt=n=>{let lo=0n,hi=n+1n;while(hi-lo>1n){let m=(lo+hi)/2n;if(m*m<=n)lo=m;else hi=m}return lo};
 let checked=0,zeros=0,strict=0,maxBits=0;const examples=[];
 function nonnegative(t,label){
  ok(sign(t)>=0,label);checked++;
  const [a,b,d]=t;if(a===0n&&b===0n){zeros++;return}
  for(let bits=0;bits<=512;bits++){
   const D=1n<<BigInt(bits),l=isqrt(5n*D*D),u=l+1n;
   ok(l*l<=5n*D*D&&u*u>=5n*D*D,"sqrt witness");
   const bound=a*D+b*(b>=0n?l:u);
   if(bound>0n){strict++;maxBits=Math.max(maxBits,bits);if(examples.length<4)examples.push({label,scalar:t.map(String),lower:[String(l),String(D)],upper:[String(u),String(D)],positiveNumerator:String(bound),denominator:String(d*D)});return}
  }
  throw Error("unresolved positive algebraic scalar "+label)
 }
 for(const {label,y,...serialized} of receipt.receipts){
  ok(verifySerialized(y,serialized),label);
  const p=deserializePoint(y),c=deserialize(serialized);
  if(c.lift)for(let i=0;i<roots.length;i++)nonnegative(sub(sub(q(4),dot(roots[i],c.lift)),c.kind==="interior"?c.margin:q(0)),label+" root "+i);
  if(c.kind==="interior")nonnegative(c.margin,label+" margin");
  else{
   let mass=q(0),n=Array(8).fill(q(0));
   for(const [i,w] of c.weights){nonnegative(w,label+" weight "+i);mass=plus(mass,w);n=vadd(n,vs(roots[i],w))}
   nonnegative(mass,label+" mass");const gap=sub(dot(p,n),vs([mass],q(4))[0]);nonnegative(gap,label+" support gap");ok(c.kind==="outside"?sign(gap)>0:sign(gap)===0,label+" kind");
  }
 }
 return {checked,zeroByExactCoefficient:zeros,strictByRationalBracket:strict,maxDyadicPrecisionBits:maxBits,examples,scope:"actual receipt signs; native Bishop proof bodies not kernel-run"};
};
if(require.main===module)console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8')),JSON.parse(fs.readFileSync(path.join(__dirname,'../Docs/receipts/E8LiteralWindowThreeWay20261207.json'),'utf8')),receiver),null,2));
module.exports={audit};
