// Paper 9: original signed source cross increment, no floating-point digits.
// Exact arithmetic; the source's convergence/normality are not inferred.
function run() {
 const K=426880n,A=13591409n,B=545140134n,C=640320n**3n;
 function isqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 function leaf(n){let i=BigInt(n);return n===0?[1n,1n,A]:[-24n*(2n*i-1n)*(6n*i-5n)*(6n*i-1n),C*i**3n,A+B*i]}
 let triples=[[1n,1n,0n]],delta=[];
 for(let n=0;n<97;n++){let [p,q,t]=triples[n],[u,v,w]=leaf(n),d=p*u*w;delta.push(d);triples.push([p*u,q*v,t*v+d])}
 let crosses=0,bits0=0,bits1=0,positive=0,negative=0,zeros=0,carry=0;
 for(let b=0;b<129;b++){
   let s=1n<<BigInt(b),r=isqrt(10005n*s*s),R=isqrt(10005n*4n*s*s),bit=R-2n*r;
   assert(bit===0n||bit===1n,"root bit");
   assert(R*R<=40020n*s*s&&(R+1n)**2n>40020n*s*s,"root sandwich");
   if(bit===0n)bits0++;else bits1++;
   for(let n=1;n<=96;n++){
     let [p,Q,T]=triples[n],[P,Qn,Tn]=triples[n+1],[u,q,w]=leaf(n),d=delta[n];
     let a=K*r*Q,D=s*T,ap=K*R*Qn,Dp=2n*s*Tn;
     let root=K*s*bit*Q*q*T,series=2n*K*s*r*Q*d,flux=root-series;
     assert(T>0n&&Tn>0n,"positive series");
     assert(ap*D+series===a*Dp+root,"signed cross");
     crosses++;if(flux>0n)positive++;else if(flux<0n)negative++;else zeros++;
     for(let j of [0,1,4,16,32]){
       let ten=10n**BigInt(j),x=ten*a/D,y=ten*ap/Dp,rx=ten*a%D,ry=ten*ap%Dp;
       assert((y-x)*D*Dp+ry*D-rx*Dp===ten*flux,"signed carry transfer");carry++;
     }
   }
 }
 return {crosses,bits0,bits1,positive,negative,zeros,carry,normalityProved:false};
}
if(typeof console!=="undefined")console.log(JSON.stringify(run()));
