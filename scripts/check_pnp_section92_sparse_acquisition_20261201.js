// Section92: sparse exact normal acquisition on the same original sources.
function campaign(K,old){
 const ck=(x,s)=>{if(!x)throw Error(s||"check")};let seed=920370;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let checks=0;
 for(let t=0;t<300;t++){let n=1+rnd(14),F=Array.from({length:rnd(35)},()=>Array.from({length:rnd(6)},()=>{let l=1+rnd(n);return rnd(2)?l:-l}));if(t%2===0){let a=1+rnd(n);F.push([a])}if(n>=3&&t%3===0)F.push(...K.clauses([1,2,3],rnd(2)));
  let a=K.residualChart(n,F,40000000),b=K.sparseResidualChart(n,F,40000000);
  for(let key of ["status","active","free","affineRank","flats","vanished"])if(a.status==="CHART"||["status","active","free"].includes(key))ck(a[key]===b[key],"sparse exact "+key+" "+t+" "+JSON.stringify([a,b]));checks++
 }
 let rows=[];
 for(let f of old.rows){let w=f.bits/2,z=K.factor(w,BigInt(f.N)),q=K.unitChart(z.n,z.F,40000000,true);
  if(f.chart.status==="CHART")for(let key of ["status","free","active","affineRank","flats","vanished"])ck(f.chart[key]===q[key],"matched chart "+key);
  rows.push({bits:f.bits,N:f.N,old:f.chart,new:q})
 }
 return {status:"PASS",checks,rows}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./receipts/pnp_section92_unit_ingress_20261201.json')),null,2));
