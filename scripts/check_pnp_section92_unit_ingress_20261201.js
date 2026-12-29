// Section92: matched actual source contraction campaign.
function campaign(K,fixtures){
 const ck=(x,s)=>{if(!x)throw Error(s||"check")};let seed=920369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let points=0,trials=0,witnesses=0,empty=0,tamper=0;
 for(let t=0;t<160;t++){
  let n=1+rand(8),F=Array.from({length:rand(16)},()=>Array.from({length:rand(5)},()=>{let l=1+rand(n);return rand(2)?l:-l}));let truth=[];
  for(let x=0n;x<(1n<<BigInt(n));x++){points++;if(K.valid(F,x))truth.push(x)}
  const z=K.unitGeometrySolve(n,F,10000000);trials++;ck(z.status===(truth.length?"WITNESS":"EMPTY"),"tiny status");
  if(z.status==="WITNESS"){witnesses++;ck(truth.includes(BigInt(z.witness)))}else{empty++;ck(K.verifyUnit(n,F,z.receipt,new K.Work(10000000)));let P=JSON.parse(JSON.stringify(z.receipt));let T=P.trace??P.ingress.trace;if(T.length){T[0][1]=-T[0][1];ck(!K.verifyUnit(n,F,P,new K.Work(10000000)));tamper++}}
 }
 let rows=[];
 for(let f of fixtures.rows){let w=f.bits/2,N=BigInt(f.N),z=K.factor(w,N),c=K.unitChart(z.n,z.F,40000000),q=K.unitGeometrySolve(z.n,z.F,2000000),g=K.unitGeometrySolve(z.n,z.F,2000000,"geometry");
  for(let y of [q,g]){ck(y.status!=="EMPTY","false empty");if(y.status==="WITNESS"){let x=BigInt(y.witness),mask=(1n<<BigInt(w))-1n;ck(K.valid(z.F,x)&&(x&mask)*((x>>BigInt(w))&mask)===N)}}
  rows.push({bits:f.bits,N:f.N,n:z.n,m:z.F.length,oldChart:f.chart,chart:c,oldCompact:f.compact,oldGeometry:f.geometry,compact:{status:q.status,work:q.work,stage:q.stage,stats:q.stats},geometry:{status:g.status,work:g.work,stage:g.stage,stats:g.stats}});
 }
 return {status:"PASS",trials,points,witnesses,empty,tamper,rows}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./receipts/pnp_section91_factoring_scaling_20261201.json')),null,2));
