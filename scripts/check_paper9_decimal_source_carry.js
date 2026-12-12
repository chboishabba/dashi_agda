// Actual original Chudnovsky P,Q,T source; finite exact integer audit only.
// Independent Machin bracket checks are in check_paper9_decimal_normality_geometry.py.
function run(observe = null, inspectNative = null, inspectSeries = null) {
 const A=13591409n,B=545140134n,C=640320n**3n,K=426880n;
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const sqrt=x=>{if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}};
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const valuation=(x,p)=>{let e=0;while(x%p===0n){x/=p;e++}return [e,x]};
 const sum=a=>a.reduce((s,x)=>s+x,0);
 function split(a,b,cancel){
   if(a===b)return [1n,1n,0n];
   if(b-a===1){let i=BigInt(a),p=i?-24n*(2n*i-1n)*(6n*i-5n)*(6n*i-1n):1n,q=i?C*i**3n:1n;return [p,q,p*(A+B*i)]}
   const m=(a+b)>>1;let [p,q,t]=split(a,m,cancel),[P,Q,T]=split(m,b,cancel);
   const g=cancel?gcd(p,Q):1n;p/=g;Q/=g;return [p*P,q*Q,t*Q+p*T];
 }
 function sourceWindow(n,bits,cancel){
     const [p,q,t]=split(0,n,cancel),i=BigInt(n),pn=-24n*(2n*i-1n)*(6n*i-5n)*(6n*i-1n),qn=C*i**3n;
     let x=[t,q],y=[t*qn+p*pn*(A+B*i),q*qn];
     if(x[0]*y[1]>y[0]*x[1])[x,y]=[y,x];
     let s=1n<<BigInt(bits),z=sqrt(10005n*s*s);
     assert(z*z<=10005n*s*s&&(z+1n)**2n>10005n*s*s,"root");
     let a=K*z*y[1],d=s*y[0],u=K*(z+1n)*x[1],v=s*x[0];

     assert(a*v<=u*d,"ordered window");
     return {a,d,u,v,n,bits,seriesLowN:x[0],seriesLowD:x[1],seriesHighN:y[0],seriesHighD:y[1]};
 }
 function bracket(L,cancel){
   let n=Math.floor(L/14)+2,bits=4*L+32,ten=10n**BigInt(L);
   while(true){
     let z=sourceWindow(n,bits,cancel),P=z.a*ten/z.d;
     if(z.u*ten<(P+1n)*z.v)return {...z,P};
     n+=Math.max(1,n>>4);bits+=Math.max(32,bits>>4);
   }
 }
 if(inspectNative)inspectNative(k=>sourceWindow(1+Math.floor((k+4)/41),k+2,true));
 if(inspectSeries)inspectSeries(n=>sourceWindow(n,2,true));
 let carries=0, coarsen=0, cross=0, windows=0, dyadic=0, cylinderChecks=0, signedCells=0, pointwiseCells=0, zeroControls=0, rows=[];
 for(const L of [32,64,128,256,512,1024,2048,4096]){
   let z=bracket(L,true),raw=bracket(L,false);
   assert(z.P===raw.P&&z.a*raw.d===raw.a*z.d&&z.u*raw.v===raw.u*z.v,"same rational endpoint");cross++;
   let g=gcd(z.a,z.d),a=z.a/g,d=z.d/g,p=a/d,r=a%d, digits="";
   let scale=1n,two=1n,five=1n,ten=10n**BigInt(L);
   for(let j=0;j<L;j++){
      let c=10n*r/d,R=10n*r%d;
      assert(c<10n,"digit bound");p=10n*p+c;r=R;scale*=10n;
      assert(p*d+r===scale*a,"carry reconstruction");
      assert(r>=0n&&r<d,"remainder bound");
      assert(p===z.P/(ten/scale),"prefix quotient");
      assert(z.u*scale<(p+1n)*z.v&&p*z.d<=z.a*scale,"strict shallow bucket");
      two*=2n;five*=5n;
      assert(z.d%two===0n,"raw dyadic factor");
      let den=z.d/two, rr=z.a*five%den;
      assert(p===z.a*five/den,"dyadic quotient peel");
      assert((z.a*scale)%z.d===two*rr,"dyadic residual peel");
      assert(2n*five===2n*scale/two,"5^j recurrence");
      dyadic++;
      digits+=String(c);carries++;coarsen++;
   }
   assert(p===z.P,"final prefix");
   if(observe){
     // The exact moving quotient chart for every prefix, including
     // j=0. Source endpoints are unchanged; no independent digit oracle.
     let mp=z.a/z.d,md="",five=1n,den=z.d;
     for(let j=1;j<=L;j++){
       five*=5n;den/=2n;let q=z.a*five/den;
       let e=q-10n*mp;assert(e>=0n&&e<10n,"moving digit");
       md+=String(e);mp=q;
     }
     assert(md===digits,"moving prefix whole readback");
     observe(L,digits,md,Object.freeze({...z}));
   }
   let [v2,t]=valuation(d,2n),[v5,unit]=valuation(t,5n);
   let defect=[];
   for(let m=1;m<=3;m++){
     let S=10**m,tail=S/10,c=Array(S).fill(0);
     let rawR=z.a%z.d, twoJ=1n, fiveJ=1n, reducedR=a%d, W=BigInt(S);
     for(let j=0;j+m<=digits.length;j++){
       let w=Number(digits.slice(j,j+m));
       let movingD=z.d/twoJ, movingR=(z.a*fiveJ)%movingD;
       assert(rawR===twoJ*movingR,"moving residue same source");
       assert(BigInt(w)===W*rawR/z.d&&BigInt(w)===W*movingR/movingD&&BigInt(w)===W*reducedR/d,"source cylinder");
       c[w]++;windows++;cylinderChecks++;
       rawR=10n*rawR%z.d;reducedR=10n*reducedR%d;twoJ*=2n;fiveJ*=5n;
     }
     let M=Array(S).fill(0);
     for(let w=0;w<S;w++)for(let e=0;e<10;e++)M[(w%tail)*10+e]+=c[w];
     let N=digits.length-m+1,R=sum(c.map((v,i)=>Math.abs(10*v-M[i])));
     const step=v=>{let u=Array(S).fill(0n);for(let w=0;w<S;w++)for(let e=0;e<10;e++)u[(w%tail)*10+e]+=v[w];return u};
     const bc=c.map(BigInt), total=BigInt(N);
     let rplus=bc.map(x=>10n*x),rminus=step(bc),Ip=Array(S).fill(0n),Im=Array(S).fill(0n);
     for(let j=0;j<m;j++){let weight=10n**BigInt(m-j-1);for(let w=0;w<S;w++){Ip[w]+=weight*rplus[w];Im[w]+=weight*rminus[w]}rplus=step(rplus);rminus=step(rminus)}
     for(let w=0;w<S;w++){assert(Ip[w]+total===BigInt(S)*bc[w]+Im[w],"signed inverse on actual counts");signedCells++}
     const D=bc.reduce((s,x)=>s+abs(BigInt(S)*x-total),0n);
     assert(D<=BigInt(m)*10n**BigInt(m-1)*BigInt(R),"L1 source bound");
     const E=bc.reduce((e,x,i)=>{let v=abs(10n*x-BigInt(M[i]));return v>e?v:e},0n);
     const budget=(n,e)=>n===0?0n:10n**BigInt(n-1)*e+budget(n-1,10n*e);
     assert(budget(m,E)===BigInt(m)*10n**BigInt(m-1)*E&&budget(m,E)===budget(m,1n)*E,"homogeneous budget");
     for(const x of bc){assert(abs(BigInt(S)*x-total)<=budget(m,E),"pointwise inverse");pointwiseCells++}
     defect.push({m,N,l1:R});
   }
   // Negative control: an equally deep dyadic bracket, odd numerator,
   // strict same-bucket endpoints, all-zero digits. Valuation depth alone
   // does not imply even single-digit uniformity. Not a pi bracket.
   const badD=1n<<BigInt(4*L+32),badA=3n*badD+1n;
   assert(gcd(badA,badD)===1n&&badD>2n*ten,"deep reduced denominator");
   assert(badA*ten/badD===3n*ten&&(badA+1n)*ten< (3n*ten+1n)*badD,"strict bad bucket");
   zeroControls++;
   rows.push({L,n:z.n,bits:z.bits,v2,v5,unitBits:unit.toString(2).length,defect});
 }
 // A uniformly sampled residue set and one multiplicative orbit differ.
 // x=1/11 repeats 09, despite gcd(10,11)=1 and exact carry/zero retention.
 let r=1n,orbit=[];for(let j=0;j<12;j++){orbit.push(Number(10n*r/11n));r=10n*r%11n}
 assert(orbit.join("")==="090909090909","periodic control");
 return {carries,coarsen,cross,windows,dyadic,cylinderChecks,signedCells,pointwiseCells,zeroControls,rows,normalityProved:false};
}
if(typeof module!=="undefined" && module.exports)module.exports=run;
if(typeof console!=="undefined" && (typeof require==="undefined" || require.main===module))console.log(JSON.stringify(run()));
