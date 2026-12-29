// Classical Hensel/binomial digit lifting of the base-10 exponent in 1+9 Z_3; original phase guard retained.
function lifting(){
 let checks=0,allUnits=0,primeHistories=0,seed=369;
 const ck=(a,m)=>{checks++;if(!a)throw Error(m)};
 const mod=(a,m)=>(a%m+m)%m;
 const pow=(a,k,m)=>{let b=1n;for(;k;k/=2n,a=a*a%m)if(k%2n)b=b*a%m;return b};
 function lift(u,n){
  if(mod(u,9n)!==1n) return null;
  let h=0n,step=1n,m=9n;
  for(let j=2;j<n;j++){
   let next=3n*m;
   let inverse=pow(10n,mod(-h,3n*step),next);
   let residue=mod(u*inverse,next);
   ck(residue%m===1n,"retained previous precision");
   let digit=(residue-1n)/m;
   ck(digit>=0n&&digit<3n,"unique digit");
   ck(pow(10n,step,next)===1n+m,"normalized first digit");
   h+=digit*step;step*=3n;m=next;
   ck(pow(10n,h,m)===mod(u,m),"original exponent replay");
  }
  return h;
 }
 for(let n=2;n<=9;n++){let m=3n**BigInt(n),N=3n**BigInt(n-2);for(let h=0n;h<N;h++){ck(lift(pow(10n,h,m),n)===h,"all digit histories");allUnits++}}
 for(let t=0;t<200;t++){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  let n=12+(seed%32),m=3n**BigInt(n),N=3n**BigInt(n-2),p=BigInt([2,5,7,13,19,31,37,73][seed%8]),j=6n*BigInt(seed);
  let u=pow(p,j,m),h=lift(u,n);ck(h!==null&&h<N&&pow(10n,h,m)===u,"high-depth actual prime Frobenius");primeHistories++;
 }
 ck(lift(4n,5)===null,"coarse phase refusal");
 return {checks,allUnits,primeHistories};
}
console.log(JSON.stringify(lifting(),null,2));
