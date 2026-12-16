// Exact integer sphere identities and non-certified numerical conditional SU2 quadrature, not Wilson equilibrium.
function strongScoreControls(){
 let exact=0,numerical=0,maxResidual=0;
 const ck=(b,m)=>{if(!b)throw Error(m);exact++};
 const near=(a,b,t,m)=>{maxResidual=Math.max(maxResidual,Math.abs(a-b));if(!(Math.abs(a-b)<=t))throw Error(m);numerical++};
 const nc=(b,m)=>{if(!b)throw Error(m);numerical++};
 // Scaled stereographic rational unit quaternions; keep integer numerators.
 for(let i=1n;i<=512n;i++){
  const v=[i%13n-6n,i%19n-9n,i%23n-11n],ss=v.reduce((a,x)=>a+x*x,0n),den=1n+ss,q=[1n-ss,...v.map(x=>2n*x)];
  const w=[0n,i%7n-3n,i%11n-5n,i%17n-8n],dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0n);
  ck(dot(q,q)===den*den,"unit quaternion");
  const angular=w.map((x,j)=>q[0]*x-(j===0?dot(w,q):0n));
  ck(dot(q,angular)===0n,"rotation tangent");
  ck(-angular[0]===dot(w,q),"angular score derivative");
  const radial=q.map((x,j)=>(j===0?den*den:0n)-q[0]*x);
  ck(dot(q,radial)===0n,"radial tangent");
  ck(radial[0]===den*den-q[0]*q[0],"radial projection");
 }
 const records=[];
 for(const t of [0,.25,1,2,4,8,16,32,64,128,256,512]){
  const N=32768,d=Math.PI/N,xs=[],weights=[];let z=0,m=0,m2=0;
  for(let i=0;i<N;i++){const th=(i+.5)*d,x=Math.cos(th),p=Math.sin(th)**2*Math.exp(t*(x-1))*d;xs.push(x);weights.push(p);z+=p;m+=p*x;m2+=p*x*x;}
  m/=z;m2/=z;let lower=0,upper=0,htop=new Array(N),hbottom=new Array(N);
  for(let i=0;i<N;i++){const u=(xs[i]-m)*weights[i];htop[i]=upper+u/2;upper+=u;}
  for(let i=N-1;i>=0;i--){const u=(m-xs[i])*weights[i];hbottom[i]=lower+u/2;lower+=u;}
  let tauMean=0,hMax=0,v2=0,regularH=0,moments=[0,0,0,0];
  for(let i=0;i<N;i++){const x=xs[i],p=weights[i],sin=Math.sin((i+.5)*d);if(p===0)continue;const mass=x>=m?htop[i]:hbottom[i];const tau=mass*d*sin/p,h=tau/(sin*sin);tauMean+=mass*d*sin/z;v2+=h*h*(1-x*x)*p/z;
   if(i%113===0&&Math.abs(x)<.999&&p>1e-260){nc(h>=-1e-7,"positive radial coefficient");nc(h<=2/3+2e-4,"global radial cap");hMax=Math.max(hMax,h);if(x>=0){regularH=Math.max(regularH,h);if(t>=1)nc(t*h<10,"regular radial cap");}}
   for(let k=1;k<=4;k++)moments[k-1]+=p/z*Math.pow(x,k)*(x-m)-k*Math.pow(x,k-1)*mass*d*sin/z;
  }
  near(tauMean,m2-m*m,2e-7,"Stein variance identity");for(const e of moments)near(e,0,2e-7,"Stein polynomial identity");
  if(t>=1){nc(t*(1-m)<3,"axial moment");nc(t**3*v2<30,"scaled mobility");nc(Math.abs(t*t*(m-1+1.5/t))<5,"vacuum correction remainder");}
  records.push({t,m,hMax,regularH,scaledV2:t**3*v2});
 }
 return {exact,numerical,maxResidual,records};
}
console.log(JSON.stringify(strongScoreControls(),null,2));
