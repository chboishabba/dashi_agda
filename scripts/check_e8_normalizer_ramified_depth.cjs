// Johl Brown / DASHI, ChatGPT-assisted. Classical Weyl/dual lattice transport.
// Original Gram and words from exceptional_e8_centralizer_transport.py and normalizer owner.
function normalizerDepthAudit(source,normalizer){
 const ok=(v,m)=>{if(!v)throw Error(m)},key=x=>x.flat().join(","),eq=(a,b)=>key(a)===key(b),dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n),mv=(A,x)=>A.map(a=>dot(a,x)),T=A=>A[0].map((_,i)=>A.map(row=>row[i])),mm=(A,B)=>A.map(a=>T(B).map(b=>dot(a,b))),mod=x=>(x%3n+3n)%3n;
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>BigInt(i===j))),sub=(a,b)=>a.map((x,i)=>x-b[i]),add=(a,b)=>a.map((x,i)=>x+b[i]),neg=a=>a.map(x=>-x);
 const G=I.map(row=>row.map(x=>2n*x));for(const [i,j] of [[0,1],[1,2],[2,3],[3,4],[4,5],[5,6],[2,7]])G[i][j]=G[j][i]=-1n;
 const refl=I.map((_,i)=>I.map((row,j)=>j===i?sub(row,G[i]):row.slice()));
 const word=ws=>ws.reduce((a,i)=>mm(refl[i],a),I);
 const pow=(A,n)=>{let x=I;while(n--)x=mm(A,x);return x};
 const c=word([0,1,2,3,4,5,6,7]),w=pow(c,10),w2=mm(w,w),D=I.map((a,i)=>sub(a,w[i])),B=I.map((a,i)=>sub(a,w2[i]));
 const get=name=>source.match(new RegExp(name+" = \\(([^)]+)\\)"))[1].split(",").map(Number);
 const N=normalizer.match(/normalizerWord = "([^"]+)"/)[1].split(" ").map(s=>Number(s.slice(1)));
 const actors=[get("WORD_A"),get("WORD_B"),[...Array(10)].flatMap(()=>[0,1,2,3,4,5,6,7]),N];
 const read=name=>JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]")).map(a=>a.map(BigInt));
 const U=read("U"),R=read("R"),digits=x=>mv(U,x).map(mod),split=x=>{const d=digits(x),a=mv(B,sub(x,mv(R,d)));ok(a.every(v=>v%3n===0n),"integer tail");return [d,a.map(v=>v/3n)]};
 function history(x,n){const ds=[];while(n--){const [d,k]=split(x);ds.push(d);x=k}return [ds,x]}
 let matrixChecks=0,tailChecks=0,phaseChecks=0,dualRefinementChecks=0,nontrivialTwist=0;
 const report=[];
 for(let i=0;i<actors.length;i++){
  const A=word(actors[i]),Ai=word(actors[i].slice().reverse()),u=i===3?w2.map(neg):I,ui=i===3?w.map(neg):I;
  ok(eq(mm(A,Ai),I)&&eq(mm(Ai,A),I),"inverse");ok(eq(mm(mm(T(A),G),A),G),"isometry");ok(eq(mm(A,D),mm(mm(D,u),A)),"normalizer twist");
  for(let n=0;n<=24;n++){
   const Dn=pow(D,n),Bn=pow(B,n),un=pow(u,n),uin=pow(ui,n),tail=mm(un,A),freq=mm(Ai,uin);
   ok(eq(mm(A,Dn),mm(Dn,tail)),"all depth tail");matrixChecks++;
   if(!eq(tail,A))nontrivialTwist++;
   // B^n A = u^n A B^n, actual numerator, no floating phases.
   ok(eq(mm(Bn,A),mm(mm(un,A),Bn)),"frequency transport numerator");matrixChecks++;
   for(let s=0;s<16;s++){
    const x=I.map((_,j)=>BigInt((s*29+j*j*11+n*7)%97-48)),z=I.map((_,j)=>BigInt((s*7-j*13+n)%37-18)),k=I.map((_,j)=>BigInt((s*5+j*17+n*3)%43-21));
    const ax=mv(A,x),ay=mv(A,add(x,mv(Dn,z))),[h,p]=history(ax,n),[hh,pp]=history(ay,n);
    ok(eq(h,hh)&&eq(sub(pp,p),mv(tail,z)),"exact translated tail witness");tailChecks++;
    ok(dot(k,mv(G,mv(Bn,ax)))===dot(mv(freq,k),mv(G,mv(Bn,x))),"dual phase identity");phaseChecks++;
    const next=mm(Ai,pow(ui,n+1));ok(eq(mv(next,mv(B,k)),mv(B,mv(freq,k))),"dual actor naturality with inflation");dualRefinementChecks++;
   }
  }
  report.push({name:["centralizer A","centralizer B","w","normalizer"][i],wordLength:actors[i].length,firstLayerAction:mm(mm(U,A),R).map(row=>row.map(x=>Number(mod(x))))});
 }
 return {depth:24,matrixChecks,tailChecks,phaseChecks,dualRefinementChecks,nontrivialTwist,actors:report};
}
const fs=require('node:fs'),path=require('node:path');
const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
console.log(JSON.stringify(normalizerDepthAudit(read('exceptional_e8_centralizer_transport.py'),read('../DASHI/Cognition/Teleodynamics/ExceptionalE8NormalizerE6ProjectiveActionExact.agda')),null,2));
