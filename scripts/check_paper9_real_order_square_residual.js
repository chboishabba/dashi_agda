// Actual adjacent source square-residual recurrence and cross transport.
// Finite checks, not an asymptotic distribution estimate.
function audit(run){
 const K=426880n,abs=x=>x<0n?-x:x;
 function sqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 let checks=0,rows=[],get;
 const ck=(p,s)=>{if(!p)throw Error(s);checks++};
 function initial(T,Q){const a=10005n*(K*Q)**2n,b=T*T,x=sqrt(a/b);return {a,b,x,r:a-b*x*x}}
 function advance(s){
  let d=0n;const v=100n*s.r;
  for(let i=1n;i<10n;i++){if(s.b*(20n*s.x*i+i*i)>v)break;d=i}
  return {a:100n*s.a,b:s.b,x:10n*s.x+d,r:v-s.b*(20n*s.x*d+d*d),d};
 }
 function word(s,B){
  let lo=0n,hi=B;
  while(hi-lo>1n){let w=(lo+hi)/2n;if(B*B*s.r>=s.b*(2n*s.x*B*w+w*w))lo=w;else hi=w}
  return lo;
 }
 const receipt=run((L,digits,moving,z)=>{
  if(L>2048)return;
  let stats=[];
  for(const n of [...new Set([Math.max(1,Math.floor(z.n/2)),z.n])]){
   const y=get(n),aT=y.seriesHighN,aQ=y.seriesHighD,bT=y.seriesLowN,bQ=y.seriesLowD;
   let a=initial(aT,aQ),b=initial(bT,bQ),a0=a.x,b0=b.x,ad="",bd="",shared=0,allEqual=true,forced=0,possible=0;
   const target=BigInt("3"+digits);
   ck(a0<=b0,"ordered reciprocal");
   for(let j=0;j<=L;j++){
    for(const s of [a,b])ck(s.r===s.a-s.b*s.x*s.x&&s.r>=0n&&s.r<s.b*(2n*s.x+1n),"square residual invariant");
    // Retained source change: normalize both residuals to the SAME
    // floor, then factor the signed difference of the reciprocal squares.
    let delta=b.r*a.b-a.r*b.b;
    let edge=10005n*K*K*10n**BigInt(2*j)*(bQ*aT-aQ*bT)*(bQ*aT+aQ*bT);
    ck(delta===edge+a.b*b.b*(a.x*a.x-b.x*b.x),"signed reciprocal cross transport");
    ck(edge>=0n,"ordered edge sign");
    ck(a.x<=b.x,"ordered square floors");
    const prefix=target/10n**BigInt(L-j);
    ck(a.x<=prefix&&prefix<=b.x,"literal admitted source prefix enclosed");
    if(a.x===b.x){ck(delta===edge,"same cylinder exact source defect");shared++}
    if(j+1<=L){
     let an=advance(a),bn=advance(b);
     ck(an.x===10n*a.x+an.d&&bn.x===10n*b.x+bn.d,"literal digit recurrence");
     ck(an.d===word(a,10n)&&bn.d===word(b,10n),"threshold without sqrt");
     if(j%31===0||j+1===L){ck(an.x===sqrt(an.a/an.b)&&bn.x===sqrt(bn.a/bn.b),"independent square readout")}
     if(j+2<=L){
      const aw=word(a,100n),bw=word(b,100n);
      ck(aw===10n*an.d+advance(an).d&&bw===10n*bn.d+advance(bn).d,"two-digit threshold");
      const w=BigInt(digits.slice(j,j+2));
      // A common floor and common word give a forced literal word;
      // across wrap or unequal floor, do not promote endpoint words.
      if(a.x===b.x&&aw===bw){ck(w===aw,"forced original word");forced++}
      else possible++;
     }
     ad+=String(an.d);bd+=String(bn.d);
     a=an;b=bn;
    }
   }
   allEqual=a.x===b.x;
   if(allEqual)ck(ad===digits&&bd===digits,"full source square readback");
   stats.push({n,sharedPrefixDepths:shared,forcedTwoDigitWords:forced,unresolvedTwoDigitWords:possible,deepAdmitted:allEqual});
  }
  rows.push({L,stats});
 },null,x=>get=x);
 return {schema:"paper9-real-order-square-residual-v1",checks,rows,source:{cross:receipt.cross,carries:receipt.carries,windows:receipt.windows},normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
