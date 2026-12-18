// Section87: exact discrete moment dual, independent all-root reference,
// original-source witness and singleton support acceptance.
function campaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};let seed=87369,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const choose=(n,k)=>{let c=1n;for(let j=0;j<k;j++)c=c*BigInt(n-j)/BigInt(j+1);return c};
 const cmp=(a,b)=>a.num*b.den-b.num*a.den;
 let histograms=0,rootChecks=0,pointChecks=0,tamper=0,parity=[],sourceChecks=0,sourceWitness=0,sourceRefusal=0;
 for(let t=0;t<180;t++){
  let m=1+rand(10),d=rand(m+1),H=K.seq(m+1).map(()=>BigInt(rand(20))),T=K.seq(d+1).map(j=>H.reduce((a,v,i)=>a+v*choose(i,j),0n)),B=new K.Work(30000000),D=K.dualEnvelope(m,T,B);
  let L={num:0n,den:1n},U={num:T[0],den:1n};
  // Independent exhaustive all degree-d root subsets, direct evaluation
  // against the underlying histogram, not Newton coefficient conversion.
  function visit(i,R){
   if(R.length===d){
    if(!R.length)return;
    let den=R.reduce((a,b)=>a*BigInt(b),1n),v=H.map((_,x)=>R.reduce((a,r)=>a*BigInt(r-x),1n)),num=v.reduce((a,b,i)=>a+b*H[i],0n),q={num,den};
    if(v.slice(1).every(x=>x<=0n)&&cmp(q,L)>0n)L=q;
    if(v.slice(1).every(x=>x>=0n)&&cmp(q,U)<0n)U=q;
    rootChecks++;return
   }
   for(let j=i;j<=m-d+R.length+1;j++)visit(j+1,R.concat(j))
  }
  visit(1,[]);
  ck(cmp(D.lo,L)===0n&&cmp(D.hi,U)===0n,"optimal vertices");
  ck(D.lo.num<=H[0]*D.lo.den&&H[0]*D.hi.den<=D.hi.num,"sound");
  ck(K.dualVerify(m,T,D.lo,true,B)&&K.dualVerify(m,T,D.hi,false,B));
  ck(!K.dualVerify(m,T,{...D.lo,num:D.lo.num+1n},true,B));tamper++;
  if(d===m)ck(D.lo.num===H[0]*D.lo.den&&D.hi.num===H[0]*D.hi.den,"exact full moment");
  histograms++;
 }
 // Source-level ambiguity: identical moment orders on even/odd charts.
 for(let d=0;d<=7;d++){
  let n=d+1,F=K.seq(n).map(i=>[[1n<<BigInt(i),1]]),v=(1n<<BigInt(n))-1n;
  let A=K.indexedMoments(F,[[v,0]],n,d,new K.Work(3000000)),B=K.indexedMoments(F,[[v,1]],n,d,new K.Work(3000000));
  ck(A.moments.map(String).join()===B.moments.map(String).join(),"same truncated moments");
  let Z=K.dualEnvelope(n,A.moments,new K.Work(3000000));ck(Z.lo.num===0n&&Z.hi.num>=Z.hi.den,"ambiguity");
  parity.push({n,degree:d,moments:A.moments.map(String),evenZero:1,oddZero:0,lo:String(Z.lo.num),hi:String(Z.hi.num),den:String(Z.hi.den)});
 }
 // Source chart counting with a known anchor (C2b) and independently verified witnesses.
 let counts={EMPTY:0,SINGLETON:0,MULTIPLE:0,UNKNOWN:0},classified=0,improved=0,worse=0,oldWitness=0;
 let control=[];
 for(let i=0;i<120;i++){
  let n=2+rand(6),m=1+rand(12),F=K.seq(m).map(()=>K.seq(1+rand(3)).map(()=> (1+rand(n))*(rand(2)?1:-1)));
  let truth=K.seq(1<<n).filter(x=>K.valid(F,BigInt(x)));pointChecks+=1<<n;
  let q=K.enclosureSolve(n,F,3000000,2,"dual-indexed",true,truth.length?BigInt(truth[0]):null);
  counts[q.status]++;if(q.countBounds){let [l,u]=q.countBounds.map(BigInt);ck(l<=BigInt(truth.length)&&BigInt(truth.length)<=u,"source count");sourceChecks++}
  if(q.status!=="UNKNOWN"){ck(q.status===(truth.length===0?"EMPTY":truth.length===1?"SINGLETON":"MULTIPLE"));classified++}
  let a=K.enclosureSolve(n,F,3000000,2,"indexed"),b=K.enclosureSolve(n,F,3000000,2,"dual-indexed");
  if(a.status==="WITNESS"){ck(K.valid(F,BigInt(a.witness)));oldWitness++}
  if(b.status==="WITNESS"){ck(K.valid(F,BigInt(b.witness)));sourceWitness++}else sourceRefusal++;
  improved+=Number(a.status!=="WITNESS"&&b.status==="WITNESS");worse+=Number(a.status==="WITNESS"&&b.status!=="WITNESS");
 }
 // Actual Section81 negative-Hunter source, and guarded sources with
 // known anchor. No hidden planted assignment passed to witness solver.
 const H=[[1,-3,4],[1,-3,-5],[1,3,-4],[-1,-3,4],[-2,4,5],[-1,3,-4],[2,3,-4],[-2,-3,5],[1,2,-5],[1,4,5],[1,-2,-5],[1,4,-5],[2,-3,-4],[2,4,-5],[-1,3,-5],[-2,3,-4]];
 for(let mode of ["indexed","dual-indexed","dual-spectral","dual-boundary"]){
  let q=K.enclosureSolve(5,H,10000000,2,mode);ck(q.status==="WITNESS"&&K.valid(H,BigInt(q.witness)));
  control.push({mode,work:q.work,degree:q.stats.degree,root:q.stats.rootBounds,dual:q.stats.dualQueries});
 }
 let guarded=[];
 for(let n=2;n<=5;n++)for(let unsat of [true,false]){
  // G has all assignments forbidden if unsat, otherwise all except one.
  // Guard selector=0 fixes original x=0. Known anchor is 0.
  let G=K.seq(1<<n).filter(x=>unsat||x!==((1<<n)-1)).map(x=>K.seq(n).map(i=>x>>i&1?-(i+1):i+1));
  let F=K.seq(n).map(i=>[n+1,-i-1]).concat(G.map(c=>[-n-1,...c]));
  let q=K.enclosureSolve(n+1,F,10000000,2,"dual-indexed",true,0n),truth=unsat?1n:2n;
  if(q.countBounds){let [l,u]=q.countBounds.map(BigInt);ck(l<=truth&&truth<=u)}
  if(q.status!=="UNKNOWN")ck(q.status===(unsat?"SINGLETON":"MULTIPLE"));
  guarded.push({n,unsat,status:q.status,bounds:q.countBounds,work:q.work});
 }
 // Dense random near-threshold sources, shared caps; no truth oracle.
 let dense=[];
 for(let n of [12,20,32,48,72,96]){
  let row={n,fixtures:4,old:0,dual:0,oldWork:0,dualWork:0};
  for(let j=0;j<4;j++){
   let F=K.seq(Math.round(4.26*n)).map(()=>{let v=[];while(v.length<3){let i=1+rand(n);if(!v.includes(i))v.push(i)}return v.map(i=>rand(2)?i:-i)});
   for(let [name,mode] of [["old","indexed"],["dual","dual-indexed"]]){
    let q=K.enclosureSolve(n,F,2000000,2,mode);if(q.status==="WITNESS"){ck(K.valid(F,BigInt(q.witness)));row[name]++}row[name+"Work"]+=q.work;
   }
  }dense.push(row);
 }
 // Targeted same maximum order3 cohort, new deterministic seed stream.
 let rr=87369,rd=n=>{rr=(Math.imul(rr,1664525)+1013904223)>>>0;return(rr>>>8)%n},target={oldOnly:0,dualOnly:0,both:0,neither:0,sat:0,unsat:0,oldWork:0,dualWork:0,oldCap:0,dualCap:0},newRecoveries=[];
 for(let t=0;t<120;t++){
  let n=5,m=12+rd(7),F=K.seq(m).map(()=>{let I=[];while(I.length<3){let x=1+rd(n);if(!I.includes(x))I.push(x)}return I.map(i=>rd(2)?i:-i)});
  let truth=K.seq(32).filter(x=>K.valid(F,BigInt(x)));target[truth.length?"sat":"unsat"]++;
  let a=K.enclosureSolve(n,F,3000000,1,"indexed"),b=K.enclosureSolve(n,F,3000000,1,"dual-indexed"),A=a.status==="WITNESS",D=b.status==="WITNESS";
  if(A)ck(truth.includes(Number(a.witness)));if(D)ck(truth.includes(Number(b.witness)));
  target[A?D?"both":"oldOnly":D?"dualOnly":"neither"]++;target.oldWork+=a.work;target.dualWork+=b.work;target.oldCap+=Number(a.reason==="work");target.dualCap+=Number(b.reason==="work");
  if(D&&!A)newRecoveries.push({i:t,F,oldReason:a.reason,work:[a.work,b.work],bounds:b.stats.rootBounds,witness:b.witness,models:truth.length});
 }
 return {status:"PASS",histograms,rootChecks,pointChecks,tamper,parity,sourceChecks,counts,classified,sourceWitness,sourceRefusal,oldWitness,improved,worse,control,guarded,dense,target,newRecoveries};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));}
