// Section93: watched normal invalidation and source-owned clause propagation.
function campaign(K,old){
 const ck=(v,m)=>{if(!v)throw Error(m||"check")};let seed=930370;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let points=0,witness=0,empty=0,checks=0;
 for(let i=0;i<400;i++){let n=1+rnd(10),F=Array.from({length:rnd(30)},()=>Array.from({length:rnd(6)},()=>{let j=1+rnd(n);return rnd(2)?j:-j}));
 if(n>=3&&i%3===0)F.push(...K.clauses([1,2,3],rnd(2)));
 let truth=[];for(let x=0n;x<(1n<<BigInt(n));x++){points++;if(K.valid(F,x))truth.push(x)}
 for(let mode of ["direct","unit"]){let q=mode==="unit"?K.unitGeometrySolve(n,F,20000000,"watched"):K.watchedSolve(n,F,20000000);
 ck(q.status===(truth.length?"WITNESS":"EMPTY"),"status "+i+" "+mode);
 if(q.status==="WITNESS"){witness++;ck(truth.includes(BigInt(q.witness)))}else{empty++;let B=new K.Work(20000000);ck(mode==="unit"?K.verifyUnit(n,F,q.receipt,B):K.verify(n,F,q.receipt,B),"proof")}checks++}
 }
 let rows=[];
 for(let f of old.rows){let z=K.factor(f.bits/2,BigInt(f.N)),q=K.unitGeometrySolve(z.n,z.F,2000000,"watched");
  ck(q.status!=="EMPTY","known satisfiable");if(q.status==="WITNESS"){let x=BigInt(q.witness),w=BigInt(f.bits/2),mask=(1n<<w)-1n;ck(K.valid(z.F,x)&&(x&mask)*((x>>w)&mask)===BigInt(f.N))}
  rows.push({bits:f.bits,N:f.N,old:f.status,status:q.status,stage:q.stage,work:q.work,stats:q.stats})
 }
 let random=[];seed=930369;
 // Reproduce the precise Section93 cohort, including its tiny-case RNG.
 for(let i=0;i<240;i++){let n=1+rnd(9);Array.from({length:rnd(22)},()=>Array.from({length:rnd(5)},()=>{let j=1+rnd(n);return rnd(2)?j:-j}));if(n>=3&&i%3===0)rnd(2)}
 for(let n of [12,20,32,48,72,96])for(let trial=0;trial<3;trial++){
  let w=Array.from({length:n},()=>rnd(2)),F=Array.from({length:Math.round(4.26*n)},()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(j=>rnd(2)?j:-j);if(trial===0&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];return c});
  let a=old.random.find(x=>x.n===n&&x.trial===trial),b=K.unitGeometrySolve(n,F,2000000,"watched");
  if(trial===0)ck(b.status!=="EMPTY");if(b.status==="WITNESS")ck(K.valid(F,BigInt(b.witness)));if(b.status==="EMPTY")ck(K.verifyUnit(n,F,b.receipt,new K.Work(20000000)));
  random.push({n,trial,old:a.new,new:b.status,oldWork:a.newWork,newWork:b.work,stats:b.stats})
 }
 return {status:"PASS",checks,points,witness,empty,rows,random}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./receipts/pnp_section93_sparse_solver_20261202.json')),null,2));
