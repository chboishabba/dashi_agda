// Bounded prime-power factorial units, actual suffix and peeled quotient checks.
// Modular checks are consistency checks, not independent full certificates.
function audit(run){
 const C=640320n**3n,A=13591409n,B=545140134n,K=426880n;
 const mod=(a,m)=>(a%m+m)%m;
 const v2=x=>{let v=0;if(x<=0n)throw Error("positive valuation");while(!(x&1n)){x>>=1n;v++}return v};
 const pop=n=>n.toString(2).replaceAll("0","").length;
 function inv(a,m){let b=m,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("nonunit");return mod(x,m)}
 function power(a,n,m){let r=1n;while(n){if(n&1)r=r*a%m;a=a*a%m;n=Math.floor(n/2)}return r}
 function sqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 function atlas(p,k,max){
  const base=BigInt(p),m=base**BigInt(k),prefix=[1n];
  for(let i=1;i<=max;i++)prefix.push(i%p?prefix.at(-1)*BigInt(i)%m:prefix.at(-1));
  function fact(n){let a=1n,v=0;while(n){a=a*prefix[n]%m;n=Math.floor(n/p);v+=n}return [a,v]}
  function coeff(i){let [a,av]=fact(6*i),[b,bv]=fact(3*i),[c,cv]=fact(i),v=av-bv-3*cv;if(v<0)throw Error("negative factorial valuation");if(v>=k)return 0n;return mod(a*inv(b*c*c*c%m,m)*base**BigInt(v),m)}
  function suffix(n){let l=Math.max(0,n-Math.ceil(k/(p===2?18:3))),h=0n;for(let i=l;i<n;i++){let t=coeff(i)*(A+B*BigInt(i));h=mod(C*h+(i&1?-t:t),m)}return h}
  return {m,coeff,suffix};
 }
 let checks=0,rows=[],get,modularChecks=0,shiftCounts={left:0,right:0,zero:0},rejected=0;
 const ck=(x,msg)=>{if(!x)throw Error(msg);checks++};
 const src=run(null,null,x=>get=x);
 let M=1n,H=0n,Ms=[],Hs=[];
 for(let i=0;i<513;i++){if(i){let j=BigInt(i);let num=M*24n*(2n*j-1n)*(6n*j-5n)*(6n*j-1n);ck(num%j**3n===0n,"integral term");M=num/j**3n}let t=M*(A+B*BigInt(i));H=C*H+(i&1?-t:t);Ms.push(M);Hs.push(H)}
 const ns=[...Array.from({length:64},(_,i)=>i+1),73,147,220,294,512];
 for(const p of [2,5])for(const k of [1,4,8,16,32,64,128]){
  const a=atlas(p,k+(p===2?30:0),6*513),small=atlas(p,k,6*513);
  for(const n of ns){
   ck(small.coeff(n-1)===Ms[n-1]%small.m,"unit factorial term");
   ck(small.suffix(n)===Hs[n-1]%small.m,"bounded suffix reconstruction");modularChecks+=2;
   if(p===2){
    const h=3*pop(n-1),v=a.suffix(n);
    ck(v%(1n<<BigInt(h))===0n,"normalized H valuation");
    const mod2=1n<<BigInt(k),ho=(v>>BigInt(h))%mod2;
    const z=get(n),T=n&1?z.seriesHighN:z.seriesLowN,Q=n&1?z.seriesHighD:z.seriesLowD;
    const to=T>>BigInt(v2(T)),qo=Q>>BigInt(v2(Q)),co=C>>18n;
    ck(v2(Q)-v2(T)===18*(n-1)-h,"original gauge exponent");
    ck(mod(ho*qo-to*power(co,n-1,mod2),mod2)===0n,"original odd unit cross");modularChecks++;
    if(k>=4){ck(mod(ho*qo-(to+2n)*power(co,n-1,mod2),mod2)!==0n,"odd corrupt unit rejection");rejected++}
   }
  }
 }
 for(const n of [1,2,3,7,16,73,147,220,294,512]){
  const z=get(n),d=14*n-2,e=18*(n-1)-3*pop(n-1),five=5n**BigInt(d),ten=10n**BigInt(d);
  for(const bits of [...new Set([2,Math.max(1,d+e-1),Math.max(1,d+e),d+e+1,4*d+32])]){
   const scale=1n<<BigInt(bits),r=sqrt(10005n*scale*scale);
   const result=[];
   for(const [T,Q,root,cutoff] of [[z.seriesHighN,z.seriesHighD,r,n&1?n:n+1],[z.seriesLowN,z.seriesLowD,r+1n,n&1?n+1:n]]){
    const vq=v2(Q),vt=v2(T),ex=18*(cutoff-1)-3*pop(cutoff-1);
    ck(vq-vt===ex,"adjacent expected valuation");
    let a=K*root*five*(Q>>BigInt(vq)),shift=bits-d-ex;
    if(shift<0){a<<=BigInt(-shift);shiftCounts.left++}
    else {a>>=BigInt(shift);shiftCounts[shift===0?"zero":"right"]++}
    let q=a/(T>>BigInt(vt)),literal=K*root*ten*Q/(scale*T);
    ck(q===literal,"literal peeled quotient");result.push(q);
   }
   let strict=K*(r+1n)*ten*z.seriesLowD<(result[0]+1n)*scale*z.seriesLowN;
   ck(result[0]<=result[1]&&(result[0]===result[1])===strict,"strict admission equivalence");
   rows.push({n,d,bits,admitted:strict});
  }
 }
 return {schema:"paper9-modular-factorial-peeled-corner-v1",checks,modularChecks,rejected,shiftCounts,rows,source:{cross:src.cross,carries:src.carries,windows:src.windows},kernelChecked:false,normalityProved:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
