"use strict";
// Classical C3 character orthogonality, conjugation, coefficient extraction.
// Reuses DASHI wave/phase and original cardinality logic. No universal complexity claim.
function engine(){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),mod=x=>(x%3+3)%3;
 const O=[[1n,0n],[0n,1n],[-1n,-1n]],add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],scale=([a,b],c)=>[a*c,b*c];
 const conj=([a,b])=>[a-b,-b],zero=()=>[0n,0n];
 function chart(C,n,bank,pins,pay){
  ck(Number.isInteger(n)&&n>=0&&n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source");
  ck(new Set(bank).size===bank.length&&bank.every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&new Set(pins).size===pins.length&&pins.every(j=>bank.includes(j)),"scope");
  const paid=new Set(pins.flatMap(j=>C[j]));ck(paid.size===3*pins.length,"pins");
  const V=bank.filter(j=>!pins.includes(j)&&C[j].every(r=>!paid.has(r))),U=range(n).filter(r=>!paid.has(r)),m=V.length,k=U.length/3;
  // Deterministic exact affine row reduction, target included. Keep
  // the original row representatives that form a basis of H.
  const basis=[],pivot=[],rows=[];
  for(const r of U){let a=V.map(j=>Number(C[j].includes(r))).concat(1);pay(m+1);
   for(let i=0;i<basis.length;i++){const v=a[pivot[i]];if(v){pay(m+1);a=a.map((x,j)=>mod(x-v*basis[i][j]));}}
   const p=a.slice(0,m).findIndex(x=>x);
   if(p<0){if(a[m])return {inconsistent:true,V,U,k};continue;}
   if(a[p]===2)a=a.map(x=>mod(2*x));basis.push(a);pivot.push(p);rows.push(r);
  }
  return {V,U,k,rows,rank:rows.length,columns:V.map(j=>C[j].flatMap(r=>rows.includes(r)?[rows.indexOf(r)]:[]))};
 }
 function count(C,n,bank=range(C.length),pins=[],opt={}){
  const cap=opt.work??2000000,T={work:0,rank:null,modes:0,paired:0,coeffUpdates:0,groups:0},stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;};
  const out=(status,e={})=>({status,T,...e});
  try{
   pay(n+C.length+bank.length);const g=chart(C,n,bank,pins,pay);if(g.inconsistent)return out("COUNT",{count:"0",kind:"affine"});
   const {rank:r,k,columns}=g;T.rank=r;if(k>columns.length)return out("COUNT",{count:"0",kind:"capacity"});
   if(r>Math.min(33,opt.rankLimit??12))return out("UNKNOWN",{reason:"rank cap"});
   const y=Array(r).fill(0);let total=zero();const M=3**r;
   for(let code=0;code<M;code++){
    pay(1+r);let t=code,first=0,charge=0;for(let i=0;i<r;i++){y[i]=t%3;t=Math.floor(t/3);charge+=y[i];if(!first&&y[i])first=y[i];}
    if(first===2)continue; // conjugate mate, identical real contribution
    const counts=[0,0,0];for(const a of columns){pay(1+a.length);counts[mod(a.reduce((s,i)=>s+y[i],0))]++;}
    // Group equal characters: (1+z omega^a)^count[a].
    let P=[O[0]];for(let a=0;a<3;a++){
     if(!counts[a])continue;T.groups++;const c=counts[a],Q=[],lim=Math.min(k,c);let bin=1n;
     for(let j=0;j<=lim;j++){pay();Q.push(scale(O[(a*j)%3],bin));bin=bin*BigInt(c-j)/BigInt(j+1);}
     const R=Array.from({length:Math.min(k,P.length-1+lim)+1},zero);
     for(let i=0;i<P.length;i++)for(let j=0;j<Q.length&&i+j<R.length;j++){pay();T.coeffUpdates++;R[i+j]=add(R[i+j],mul(P[i],Q[j]));}P=R;
    }
    let z=mul(P[k]??zero(),O[mod(-charge)]);if(first){z=add(z,conj(z));T.paired++;}total=add(total,z);T.modes++;
   }
   const den=3n**BigInt(r);ck(total[1]===0n&&total[0]>=0n&&total[0]%den===0n,"integer nonnegative exact projection");
   return out("COUNT",{count:(total[0]/den).toString(),kind:"wave",numerator:total[0].toString(),denominator:den.toString()});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"work cap"});throw e;}
 }
 // Independent primal replay on the original syndrome and fixed
 // cardinality. This is a separate bounded verifier, not a cheap oracle.
 function replay(C,n,bank,pins,q,opt={}){
  if(q.status==="UNKNOWN")return {status:"UNKNOWN"};
  const g=chart(C,n,bank,pins,()=>{}),cap=opt.work??2000000;let work=0;
  if(q.kind==="affine"){ck(g.inconsistent&&q.count==="0","affine refusal");return {status:"VERIFIED",work};}
  if(q.kind==="capacity"){ck(!g.inconsistent&&g.k>g.V.length&&q.count==="0","capacity refusal");return {status:"VERIFIED",work};}
  ck(q.kind==="wave"&&!g.inconsistent,"wave scope");
  // Exact independent original-row DP: select or omit each original
  // column. Keep full original row counts modulo three, not producer basis.
  let D=new Map([["0:"+ "0".repeat(g.U.length),1n]]),index=new Map(g.U.map((r,i)=>[r,i]));
  for(const j of g.V){const E=new Map(D);for(const [key,v] of D){if(++work>cap)return {status:"UNKNOWN",work};const [a,s]=key.split(":"),t=Number(a);if(t>=g.k)continue;const b=s.split("");for(const r of C[j]){const i=index.get(r);b[i]=String((Number(b[i])+1)%3);}const k=(t+1)+":"+b.join("");E.set(k,(E.get(k)??0n)+v);}D=E;}
  const ans=D.get(g.k+":"+"1".repeat(g.U.length))??0n;ck(ans.toString()===q.count,"independent count");return {status:"VERIFIED",work};
 }
 // Count-guided BIDI acquisition; no target given. All count queries
 // obey aggregate cap. Refusal returns a complete certified count query.
 function acquire(C,n,bank=range(C.length),pins=[],opt={}){
  let work=0,queries=0,P=pins.slice(),B=bank.slice(),cap=opt.work??2000000;
  function query(B,P){const z=count(C,n,B,P,{...opt,work:Math.max(0,cap-work)});work+=z.T.work;queries++;return z;}
  const first=query(B,P);if(first.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};
  if(first.count==="0"){
   const v=replay(C,n,B,P,first,{work:opt.replayWork??2000000});
   if(v.status!=="VERIFIED")return {status:"UNKNOWN",reason:"negative replay cap",work,queries,replay:v};
   return {status:"REFUSED",cert:{bank:B,pins:P,query:first},work,queries,replay:v};
  }
  while(P.length<n/3){
   const paid=new Set(P.flatMap(j=>C[j])),r=range(n).find(r=>!paid.has(r));let found=false;
   for(const j of B.filter(j=>C[j].includes(r)&&C[j].every(r=>!paid.has(r)))){
    const q=query(B,P.concat(j));if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};if(q.count!=="0"){P.push(j);found=true;break;}
   }ck(found,"positive count partition");
  }
  ck(P.length===n/3&&new Set(P.flatMap(j=>C[j])).size===n,"original witness");return {status:"WITNESS",W:P,work,queries};
 }
 function verifyReturn(C,n,cert,opt={}){
  ck(cert.query.status==="COUNT"&&cert.query.count==="0","zero count premise");
  const v=replay(C,n,cert.bank,cert.pins,cert.query,opt);if(v.status!=="VERIFIED")return {status:"UNKNOWN",replay:v};
  const g=chart(C,n,cert.bank,cert.pins,()=>{}),B=new Set(cert.pins.concat(g.V));
  return {status:"VERIFIED",E:range(C.length).filter(j=>!B.has(j)),replay:v};
 }
 return {count,replay,acquire,chart,verifyReturn};
}
function controls(E){
 let seed=369917,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const T={sources:0,queries:0,subsets:0,positive:0,zero:0,wave:0,affine:0,modes:0,paired:0,replay:0,acquired:0,refused:0,caps:0};
 for(let t=0;t<120;t++){
  const n=3*(1+rnd(3)),C=Array.from({length:3+rnd(8)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const W=C.map((_,j)=>j).filter(j=>b>>j&1);if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)Ws.push(W);}
  for(let k=0;k<3;k++){
   const B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),P=k&&B.length?[B[rnd(B.length)]]:[],a=Ws.filter(w=>P.every(j=>w.includes(j))&&w.every(j=>B.includes(j))).length,z=E.count(C,n,B,P,{work:10000000});
   if(z.status!=="COUNT"||BigInt(z.count)!==BigInt(a))throw Error("count oracle");
   const v=E.replay(C,n,B,P,z,{work:10000000});if(v.status!=="VERIFIED")throw Error("replay");T.replay++;T.queries++;T.positive+=a>0;T.zero+=a===0;T.wave+=z.kind==="wave";T.affine+=z.kind==="affine";T.modes+=z.T.modes;T.paired+=z.T.paired;
  }
  const z=E.acquire(C,n,C.map((_,j)=>j),[],{work:10000000});if(z.status!==(Ws.length?"WITNESS":"REFUSED"))throw Error("acquire");if(z.status==="WITNESS"){if(!Ws.some(w=>w.every(j=>z.W.includes(j))))throw Error("witness");T.acquired++;}else{if(E.replay(C,n,z.cert.bank,z.cert.pins,z.cert.query).status!=="VERIFIED")throw Error("refusal");T.refused++;}
  if(E.count(C,n,C.map((_,j)=>j),[],{work:0}).status!=="UNKNOWN")throw Error("cap");T.caps++;T.sources++;
 }
 // Mod-3 alone admits four selections on the same triple; exact
 // cardinality removes that alias, while retaining original IDs.
 const C=Array.from({length:4},()=>[0,1,2]),q=E.count(C,3);if(q.count!=="4"||E.replay(C,3,[0,1,2,3],[],q).status!=="VERIFIED")throw Error("alias");
 return {T,alias:{modularAssignments:5,exactCovers:q.count}};
}
module.exports={engine,controls};
if(require.main===module)console.log(JSON.stringify(controls(engine())));
