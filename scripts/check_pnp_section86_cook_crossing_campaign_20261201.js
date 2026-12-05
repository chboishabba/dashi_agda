function campaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};let cases=0,points=0,inject=0,events=0,splices=0,counts=[],maxStates=0;
 let seed=86369,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 for(let k=1;k<=3;k++){
  let m=2**k,A=K.population(k),R=[],T=0,min=Infinity;
  for(let x of A){
   let S=K.source(x,x,k),z=K.run(S);ck(!z.halt);R.push(z);T+=z.t;min=Math.min(min,z.t);events+=z.events.length;cases++;
   ck(S.bits.length===3*(2*(11*m-2*k-10)+2*m+4),"size");
   for(let a=0;a<m;a++){ck(!K.evalSource(S.bits,a));points++}
  }
  let S=K.source(A[0],A[0],k);
  for(let j=0;j<S.cuts.length;j++){ck(K.findCollision(R,j)===null,"diagonal crossing injectivity");inject+=A.length}
  let pairs=k<=2?A.flatMap(x=>A.map(y=>[x,y])):Array.from({length:120},()=>[A[rand(A.length)],A[rand(A.length)]]);
  for(let [x,y] of pairs){
   let S=K.source(x,y,k),z=K.run(S),expected=x.some((b,i)=>b&&!y[i]);ck(z.halt===expected,"literal comparator");
   for(let a=0;a<m;a++){ck(K.evalSource(S.bits,a)===Boolean(x[a]&&!y[a]),"actual formula");points++}
   events+=z.events.length;cases++;
   // Fixed padding means every cut produces EXACT cross-source bit string.
   let L=K.source(x,x,k),R=K.source(y,y,k);
   for(let c of S.cuts){ck(L.bits.slice(0,c+1).concat(R.bits.slice(c+1)).join("")===S.bits.join(""));splices++}
  }
  counts.push({k,m,inputBits:S.bits.length,population:A.length,cuts:S.cuts.length,minDiagonal:min,meanDiagonal:T/A.length});
 }
 // A finite total constant-reject decider with no crossings has a collision
 // at every cut; spliced unequal source is a literal false negative.
 let A=K.population(3),fake=A.map(()=>({readout:[{word:[],side:0,verdict:false}]})),p=K.findCollision(fake,0);ck(p&&p[0]!==p[1]);
 let S=K.source(A[p[0]],A[p[1]],3),w=A[p[0]].findIndex((b,i)=>b&&!A[p[1]][i]);ck(w>=0&&K.evalSource(S.bits,w));
 let failures={FALSE_POSITIVE:0,FALSE_NEGATIVE:0,UNKNOWN:0},localChecks=0,timeout=0;
 for(let i=0;i<160;i++){
  let q=1+rand(6),table=Array.from({length:q},()=>Array.from({length:3},()=>[rand(q+2)-2,rand(3),rand(3)-1]));
  let z=K.failure(table,2,rand(70));failures[z.status]++;
  if(z.run){timeout+=Number(z.run.q>=0);localChecks+=z.localChecks??0}
 }
 // A machine crossing the band but not reading semantic content: fixed
 // finite clock preserves exact local histories even on timeout.
 let scan=[[[0,0,1],[0,1,1],[0,2,1]]],z=K.failure(scan,2,180);
 ck(z.status==="FALSE_NEGATIVE"&&z.run.t===180&&z.run.q===0);localChecks+=z.localChecks;timeout++;
 return {status:"PASS",cases,points,inject,events,splices,counts,failures,localChecks,timeout,constantRejectFailure:{witness:w,bits:S.bits.length}};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_section86_cook_crossing_20261201.js")()),null,2));}
