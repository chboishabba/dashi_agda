// Section93: original sparse incremental producer with independent existing proof replay.
function campaign(K,old){
 const ck=(v,m)=>{if(!v)throw Error(m||"check")};let seed=930369;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let points=0,witness=0,empty=0,checks=0,proofs=0;
 for(let i=0;i<240;i++){let n=1+rnd(9),F=Array.from({length:rnd(22)},()=>Array.from({length:rnd(5)},()=>{let j=1+rnd(n);return rnd(2)?j:-j}));
 if(n>=3&&i%3===0)F.push(...K.clauses([1,2,3],rnd(2)));
 let truth=[];for(let x=0n;x<(1n<<BigInt(n));x++){points++;if(K.valid(F,x))truth.push(x)}
 for(let mode of ["direct","unit"]){let q=mode==="unit"?K.unitGeometrySolve(n,F,20000000,"sparse"):K.solve(n,F,20000000,null,true);
 ck(q.status===(truth.length?"WITNESS":"EMPTY"),"status "+i+" "+mode);
 if(q.status==="WITNESS"){witness++;ck(truth.includes(BigInt(q.witness)))}else{empty++;let B=new K.Work(20000000);ck(mode==="unit"?K.verifyUnit(n,F,q.receipt,B):K.verify(n,F,q.receipt,B),"proof");proofs++}checks++}
 }
 let rows=[];
 for(let f of old.rows){let z=K.factor(f.bits/2,BigInt(f.N)),q=K.unitGeometrySolve(z.n,z.F,2000000,"sparse");
  ck(q.status!=="EMPTY","known satisfiable");if(q.status==="WITNESS"){let x=BigInt(q.witness),w=BigInt(f.bits/2),mask=(1n<<w)-1n;ck(K.valid(z.F,x)&&(x&mask)*((x>>w)&mask)===BigInt(f.N))}
  rows.push({bits:f.bits,N:f.N,old:f.compact.status,status:q.status,stage:q.stage,work:q.work,stats:q.stats})
 }
 let random=[];
 for(let n of [12,20,32,48,72,96])for(let trial=0;trial<3;trial++){
  let w=Array.from({length:n},()=>rnd(2)),F=Array.from({length:Math.round(4.26*n)},()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(j=>rnd(2)?j:-j);if(trial===0&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];return c});
  let a=K.unitGeometrySolve(n,F,2000000,"compact"),b=K.unitGeometrySolve(n,F,2000000,"sparse");
  for(let q of [a,b]){if(trial===0)ck(q.status!=="EMPTY");if(q.status==="WITNESS")ck(K.valid(F,BigInt(q.witness)));if(q.status==="EMPTY")ck(K.verifyUnit(n,F,q.receipt,new K.Work(20000000)))}
  random.push({n,trial,old:a.status,new:b.status,oldWork:a.work,newWork:b.work,oldStats:a.stats,newStats:b.stats})
 }
 return {status:"PASS",checks,points,witness,empty,proofs,rows,random}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./receipts/pnp_section92_unit_ingress_20261201.json')),null,2));
