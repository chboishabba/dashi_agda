// Actual mixed source factor encoder and solver; deterministic toy semiprimes only.
function factorCampaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"factor check")};
 let seed=91369;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
 function p(w){let lo=Math.ceil(Math.sqrt(2)*2**(w-1));for(;;){let x=lo+rnd(2**w-lo);if(prime(x))return x}}
 // Verify the exact gate encoding on a private known-factor assignment.
 // All gates are uniquely forced in ascending output variable order.
 // Neither factors nor the planted extension enters the producer.
 function planted(z,w,a,b){let val=Array(z.n+1).fill(-1);for(let i=0;i<w;i++){val[i+1]=(a>>i)&1;val[w+i+1]=(b>>i)&1}let groups=Array.from({length:z.n+1},()=>[]);
  for(let c of z.F){let v=Math.max(...c.map(Math.abs));groups[v].push(c)}
  for(let i=2*w+1;i<=z.n;i++){let allow=[0,1].filter(v=>groups[i].every(c=>c.some(l=>(Math.abs(l)===i?v:val[Math.abs(l)])===Number(l>0))));ck(allow.length===1,"unique planted extension "+i);val[i]=allow[0]}
  let x=0n;for(let i=1;i<=z.n;i++)if(val[i])x|=1n<<BigInt(i-1);
  ck(K.valid(z.F,x),"original planted source");return true
 }
 const rows=[];
 for(let w of [4,6,8,10,12,16,20])for(let trial=0;trial<2;trial++){
  let a=p(w),b=p(w);if(w>4){while(a===b)b=p(w)}let N=BigInt(a)*BigInt(b),z=K.factor(w,N);ck(N.toString(2).length===2*w,"bit length");planted(z,w,a,b);
  const chart=K.residualChart(z.n,z.F,40000000),q=K.compactSolve(z.n,z.F,2000000),g=K.geometricSolve(z.n,z.F,2000000,2,"raw");
  for(let x of [q,g]){ck(x.status!=="EMPTY","false empty");if(x.status==="WITNESS"){let y=BigInt(x.witness),mask=(1n<<BigInt(w))-1n;ck(K.valid(z.F,y)&&(y&mask)*((y>>BigInt(w))&mask)===N,"verified returned factor")}}
  rows.push({bits:2*w,N:String(N),factors:[a,b],trial,n:z.n,m:z.F.length,chart,compact:{status:q.status,work:q.work,stats:q.stats??null},geometry:{status:g.status,work:g.work,first:g.geometry?.status,firstWork:g.geometry?.work}});
 }
 return {status:"PASS",seed:91369,chartCap:40000000,perArmCap:2000000,rows}
}
module.exports=factorCampaign;
if(require.main===module)console.log(JSON.stringify(factorCampaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
