// Exact conditioned signed carry-return energies and actual Mathieu projection.
// Finite diagnostics only; no normality or kernel claim.
function wordAudit(s,m,N,os,source=null){
 const B=10**m,check=(v,msg)=>{if(!v)throw Error(msg);checks++};
 let checks=0;
 const words=Array.from({length:N},(_,i)=>Number(s.slice(i,i+m))),C=Array(B).fill(0),group=Array(B).fill(-1);
 for(const w of words)C[w]++;
 for(let g=0;g<os.length;g++)for(const w of os[g]){check(group[w]===-1,"orbit disjoint");group[w]=g}
 check(group.every(x=>x>=0),"orbit cover");
 const U=N-B*Math.min(...C),D=C.map(c=>B*c-N);
 const scales=[1,4,16,64,256,1024,4096].filter(H=>H<=N&&2*N*(B*H)**2<=Number.MAX_SAFE_INTEGER),Hmax=scales.at(-1);
 const pair=[],left=[],right=[];
 for(let h=1;h<Hmax;h++){
  const a=new Int32Array(B);
  for(let j=0;j<N-h;j++)if(words[j]===words[j+h])a[words[j]]++;
  pair.push(a);
 }
 if(source)for(const h of [1,2,5,16,64].filter(h=>h<Hmax)){
  const c=new Int32Array(B),f=new Int32Array(B),b=new Int32Array(B);
  let r=source.a%source.d,d=source.d,bb=BigInt(B),mult=10n**BigInt(h)-1n;
  for(let j=0;j<N-h;j++){
   let w=Number(bb*r/d),t=bb*r%d,delta=mult*r%d;
   const forward=bb*delta+t<d,backward=bb*(d-delta)<=t;
   check(w===words[j]&&!(forward&&backward)&&(forward||backward)===(words[j]===words[j+h]),"literal conditioned signed return");
   if(forward)f[w]++;if(backward)b[w]++;
   r=10n*r%d;
  }
  for(let w=0;w<B;w++)check(f[w]+b[w]===pair[h-1][w],"conditioned modular pair count");
 }
 const abs=x=>x<0n?-x:x;
 function sqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 const rows=[];
 for(const H of scales){
  const W=N+H-1,hh=BigInt(H),WW=BigInt(W),bb=BigInt(B),nn=BigInt(N);
  const count=new Int32Array(B),mass=new Int32Array(os.length);
  const E=Array(B).fill(0),minus=Array(B).fill(0),A2=Array(B).fill(0),Am=Array(B).fill(0),cross=Array(B).fill(0),F2=Array(os.length).fill(0),Fm=Array(os.length).fill(0),ss=Array(B).fill(0);
  let len=1;count[words[0]]=1;mass[group[words[0]]]=1;
  for(let j=1-H;j<N;j++){
   for(let g=0;g<os.length;g++){
    const k=os[g].length,M=mass[g],F=B*M-k*len;
    F2[g]+=F*F;Fm[g]+=Math.max(0,-F);
    let sumA=0;
    for(const w of os[g]){
     const d=B*count[w]-len,A=k*count[w]-M;
     if(k*d!==B*A+F)throw Error("literal orbit residual");
     sumA+=A;ss[w]+=d;E[w]+=d*d;minus[w]+=Math.max(0,-d);
     A2[w]+=A*A;Am[w]+=Math.max(0,-A);cross[w]+=A*F;
    }
    if(sumA!==0)throw Error("within zero sum");
   }
   if(j>=0){let w=words[j];count[w]--;mass[group[w]]--;len--}
   if(j+H<N){let w=words[j+H];count[w]++;mass[group[w]]++;len++}
  }
  check(len===0&&count.every(x=>x===0)&&mass.every(x=>x===0),"padded windows exhausted");
  // Independent signed lag expansion; prefix/suffix singletons enter
  // only the centered conditional energy, not the pair-only bound.
  const front=new Int32Array(B),back=new Int32Array(B),S=Array(B).fill(0),corr=Array(B).fill(0);
  for(let h=1;h<H;h++){
   front[words[h-1]]++;back[words[N-h]]++;
   for(let w=0;w<B;w++){
    S[w]+=(H-h)*pair[h-1][w];
    corr[w]+=(H-h)*(B*B*pair[h-1][w]-B*(2*C[w]-front[w]-back[w])+N-h);
   }
  }
  let V=0n,maxE=0n,maxMinus=0n,sumUpper=0n,minUpper=nn,minPair=nn;
  const upper=[],lower=[],splitNeg=[],orbits=[];
  for(let g=0;g<os.length;g++){
   const k=BigInt(os[g].length),F=BigInt(F2[g]);
   let sumCross=0n,sumA2=0n,sumE=0n,maxSplit=0n,maxDirect=0n;
   for(const w of os[g]){
    check([E[w],minus[w],A2[w],Am[w],cross[w],F2[g],Fm[g],S[w],corr[w]].every(Number.isSafeInteger),"exact bounded integers");
    let e=BigInt(E[w]),a=BigInt(A2[w]),x=BigInt(cross[w]),neg=BigInt(minus[w]);
    let expected=hh*(BigInt(B*B-2*B)*BigInt(C[w])+nn)+2n*BigInt(corr[w]);
    check(e===expected&&BigInt(ss[w])===hh*BigInt(D[w]),"conditioned lag identity and mass");
    check(k*k*e===bb*bb*a+F+2n*bb*x,"signed within between energy");
    const nsplit=bb*BigInt(Am[w])+BigInt(Fm[g]);
    check(k*neg<=nsplit&&hh*BigInt(Math.max(0,-D[w]))<=neg&&neg*neg<=WW*e,"one sided and energy bound");
    sumCross+=x;sumA2+=a;sumE+=e;V+=e;
    maxE=e>maxE?e:maxE;maxMinus=neg>maxMinus?neg:maxMinus;
    const sd=(nsplit+k-1n)/k;splitNeg[w]=sd;
    maxSplit=sd>maxSplit?sd:maxSplit;maxDirect=neg>maxDirect?neg:maxDirect;
    // Pair-only upper: H² c² <= W(Hc+2S). Exact floor positive root.
    const S0=BigInt(S[w]),r=(WW+sqrt(WW*WW+8n*WW*S0))/(2n*hh),u=r<nn?r:nn;
    let p0=0;for(let h=1;h<H;h++)p0=Math.max(p0,pair[h-1][w]);
    upper[w]=u;lower[w]=BigInt(p0);
    check(BigInt(C[w])<=u&&BigInt(C[w])>=lower[w],"pair-only count bounds");
    sumUpper+=u;minUpper=u<minUpper?u:minUpper;minPair=lower[w]<minPair?lower[w]:minPair;
   }
   check(sumCross===0n&&k*k*sumE===bb*bb*sumA2+k*F,"orthogonal orbit energy");
   orbits.push({size:Number(k),energy:String(sumE),withinEnergyNumerator:String(bb*bb*sumA2),betweenEnergyNumerator:String(k*F),denominator:String(k*k),maxDirectDeficit:String(maxDirect),maxSplitDeficit:String(maxSplit)});
  }
  let pairLower=nn;
  for(let w=0;w<B;w++){
   const fromOther=nn-(sumUpper-upper[w]),l=fromOther>lower[w]?fromOther:lower[w];
   check(l<=BigInt(C[w]),"pair-only complement lower");
   pairLower=l<pairLower?l:pairLower;
  }
  const uPair=nn-bb*pairLower;
  const eBoundNum=(bb-1n)*WW*V,eBoundDen=bb*hh*hh;
  const scalarBoundNum=WW*maxE,scalarBoundDen=hh*hh;
  const oneBound=maxMinus/hh; // floor valid, U integer
  check(BigInt(U)<=oneBound&&BigInt(U)<=uPair&&BigInt(U)**2n*scalarBoundDen<=scalarBoundNum&&BigInt(U)**2n*eBoundDen<=eBoundNum,"all lower occupancy certificates");
  check(maxMinus*maxMinus<=WW*maxE,"one sided tighter than scalar Cauchy");
  rows.push({H,aggregateEnergy:String(V),scalarMaxEnergy:String(maxE),maxNegativeMass:String(maxMinus),orbits,pairOnlyUpperUnmatched:String(uPair),oneSidedUpperUnmatched:String(oneBound),aggregateUpper:Math.sqrt(Number(eBoundNum)/Number(eBoundDen))/N,scalarUpper:Math.sqrt(Number(scalarBoundNum)/Number(scalarBoundDen))/N,oneSidedUpper:Number(oneBound)/N,pairOnlyUpper:Number(uPair)/N});
 }
 return {m,N,U,checks,rows};
}
function referenceAudit(){
 let checks=0,rows=[];
 for(let m=1;m<=3;m++)for(let h=1;h<=3;h++){
  let B=10**m,T=10**h,diag=Array(B).fill(0),count=0;
  for(let k=0;k<B*T;k++){let w=Math.floor(k/T);if(k%B===w){diag[w]++;count++}}
  for(let w=0;w<B;w++){
   let n=Math.floor(((w+1)*T-1-w)/B)-Math.floor((w*T-1-w)/B);
   if(n!==diag[w])throw Error("reference interval count");checks++;
   if(h>=m&&diag[w]!==T/B)throw Error("long lag baseline");
   if(h<m&&diag[w]!==Number(w%10**(m-h)===Math.floor(w/10**h)))throw Error("short lag overlap");
   checks++;
  }
  if(count!==T)throw Error("aggregate reference");checks++;
  rows.push({m,h,intervals:B*T,matching:count,wordMin:Math.min(...diag),wordMax:Math.max(...diag)});
 }
 return {checks,rows};
}
function audit(run,orbitRun,prior=null){
 let partitions,orbit=orbitRun(()=>({carries:0}),p=>partitions=p),rows=[],controls=[],checks=0;
 if(!partitions||orbit.orbitCounts.join(",")!=="1,2,5,21,153")throw Error("actual orbit partitions");
 const reference=referenceAudit();checks+=reference.checks;
 const source=run((L,s,moving,z)=>{
  if(s!==moving||!z)throw Error("source");
  for(let m=1;m<=3;m++){
   const r=wordAudit(moving,m,L-m+1,partitions[m-1],z);
   const before=prior?.rows.find(x=>x.L===L&&x.m===m);
   if(before)for(const x of r.rows){const p=before.rows.find(y=>y.H===x.H);if(p){if(p.Vlin!==x.aggregateEnergy)throw Error("prior aggregate energy mismatch");checks++}}
   rows.push({L,...r});checks+=r.checks;
  }
 });
 const clustered=Array.from({length:10},(_,i)=>String(i).repeat(100)).join("");
 const debruijn="0010203040506070809112131415161718192232425262728293343536373839445464748495565758596676869778798899";
 for(const [kind,s,m,N] of [["zero","0".repeat(1026),2,1024],["clustered",clustered,1,1000],["interleaved","0123456789".repeat(100),1,1000],["periodic-order2",debruijn.repeat(11),2,1000],["periodic-order2",debruijn.repeat(11),3,1000]]){
  const r=wordAudit(s,m,N,partitions[m-1]);controls.push({kind,...r});checks+=r.checks;
 }
 if(controls[0].U!==1024||controls[1].U!==0||controls[2].U!==0||controls[3].U!==0||controls[4].U!==1000)throw Error("negative controls");checks++;
 return {schema:"paper9-conditioned-return-energy-v1",checks,source:{cross:source.cross,carries:source.carries,windows:source.windows},orbitCounts:orbit.orbitCounts,reference,rows,controls,normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=audit;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'),require('./check_paper9_mathieu_signed_reflection_weld.js'),require('../Docs/support/reference/Paper9LagReturnEnergy20261201.json'))));
