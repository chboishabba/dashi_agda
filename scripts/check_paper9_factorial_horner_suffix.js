// Exact original Chudnovsky factorial Horner numerator suffix. Finite check only.
function audit(run){
 const A=13591409n,B=545140134n,C=640320n**3n,abs=x=>x<0n?-x:x;
 const mod=(a,b)=>(a%b+b)%b;
 const v=(x,p)=>{let r=0;x=abs(x);if(!x)throw Error("zero valuation");while(x%p===0n){x/=p;r++}return r};
 const bits=i=>i.toString(2).replaceAll("0","").length;
 let checks=0,rows=[],get;
 const ck=(x,msg)=>{if(!x)throw Error(msg);checks++};
 const sourceReceipt=run(null,null,fn=>get=fn);
 let M=1n,H=0n,terms=[],powers=[1n],E=1n;
 const selected=new Set([...Array.from({length:64},(_,i)=>i+1),73,147,220,294,512]);
 for(let i=0;i<=512;i++){
  if(i){
   let j=BigInt(i),num=M*24n*(2n*j-1n)*(6n*j-5n)*(6n*j-1n),den=j**3n;
   ck(num%den===0n,"literal factorial multinomial integrality");M=num/den;
   powers.push(powers.at(-1)*C);
  }
  let q=(i%2?-1n:1n)*M*(A+B*BigInt(i));terms.push(q);
  ck(v(q,2n)===3*bits(i),"binary valuation of factorial multinomial");
  H=C*H+q;
  let e=18*i-3*bits(i);
  ck(v(H,2n)===3*bits(i),"strict last-term valuation");
  ck(e>=0,"denominator exponent");
  if(!selected.has(i+1))continue;
  const n=i+1,z=get(n),T=n%2?z.seriesHighN:z.seriesLowN,Q=n%2?z.seriesHighD:z.seriesLowD;
  const TT=n%2?z.seriesLowN:z.seriesHighN,QQ=n%2?z.seriesLowD:z.seriesHighD;
  ck(H*Q===T*powers[i],"original adjacent source cross ratio");
  let j=BigInt(n),nn=M*24n*(2n*j-1n)*(6n*j-5n)*(6n*j-1n),dd=j**3n;
  ck(nn%dd===0n,"next term");
  let next=C*H+(n%2?-1n:1n)*(nn/dd)*(A+B*j);
  ck(next*QQ===TT*powers[i]*C,"original next source cross ratio");
  ck(v(Q,2n)-v(T,2n)===e,"projective-gauge invariant 2-adic denominator");
  const suffix=[];
  for(let k of [1,2,3,4,8,16,32,64,128]){
   const ten=10n**BigInt(k),r=Math.min(n,Math.ceil(k/3));let h=0n;
   for(let u=n-r;u<n;u++)h=mod(C*h+terms[u],ten);
   ck(h===mod(H,ten),"exact decimal suffix contraction");
   let p=2n**BigInt(k),s=Math.min(n,Math.ceil(k/18)),hh=0n;
   for(let u=n-s;u<n;u++)hh=mod(C*hh+terms[u],p);
   ck(hh===mod(H,p),"exact binary suffix contraction");
   let five=5n**BigInt(k),g=0n;
   for(let u=n-r;u<n;u++)g=mod(C*g+terms[u],five);
   ck(g===mod(H,five),"exact quinary suffix contraction");
   suffix.push({k,decimalTerms:r,binaryTerms:s,quinaryTerms:r,decimalResidue:h.toString()});
  }
  rows.push({n,valuation2Numerator:v(H,2n),valuation2ReducedDenominator:e,valuation5Numerator:v(H,5n),integerBits:H.toString(2).length,suffix});
 }
 // An exact low decimal suffix constrains an integer residue, not its
 // leading ratio. Same modulus and denominator, distinct leading buckets.
 let controls=0;
 for(let k of [1,4,16,64]){
  let d=10n**BigInt(k+2),m=10n**BigInt(k),a=3n*d+1n,b=3n*d+d/2n+1n;
  ck(mod(a,m)===mod(b,m)&&10n*a/d!==10n*b/d,"low residue not real cylinder");controls++;
 }
 return {schema:"paper9-factorial-horner-suffix-v1",checks,rows,controls,source:{cross:sourceReceipt.cross,carries:sourceReceipt.carries,windows:sourceReceipt.windows},normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
