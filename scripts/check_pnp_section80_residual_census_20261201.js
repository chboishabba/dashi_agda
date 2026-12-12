// Section80: chart-specific residual census, no oracle or optimal-dimension claim.
function campaign(K){
 const ck=(p,m)=>{if(!p)throw Error(m||"check")};
 const cap=2000000,chartCap=40000000,rows=[];
 let seed=800369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 function random(n,m,w,planted){return K.seq(m).map(()=>{let I=new Set();while(I.size<3)I.add(1+rand(n));let c=[...I].map(i=>rand(2)?i:-i);if(planted&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];return c})}
 function measure(family,n,F,meta={},expect=null){
  const c=K.residualChart(n,F,chartCap),q=K.compactSolve(n,F,cap);
  if(q.status==="WITNESS")ck(K.valid(F,BigInt(q.witness)),"original witness");
  if(q.status==="EMPTY")ck(K.verify(n,F,q.receipt,new K.Work(40000000)),"original replay");
  if(expect!==null&&q.status!=="UNKNOWN")ck(q.status===expect,"expected decision");
  rows.push({family,n,m:F.length,...meta,chart:c,status:q.status,solveWork:q.work,stats:q.stats??null,compression:q.compression});
 }
 for(const n of [12,20,32,48,72,96])for(const planted of [false,true])for(let trial=0;trial<4;trial++){
  const w=K.seq(n).map(()=>rand(2));const F=random(n,Math.round(4.26*n),w,planted);
  measure("random3",n,F,{planted,trial},planted?"WITNESS":null);
  const h=n/2,extra=[];
  for(let i=h+1;i<=n;i++){let a=1+rand(h),b=1+rand(h-1);if(b>=a)b++;
    const rhs=planted?w[i-1]^w[a-1]^w[b-1]:rand(2);
    extra.push(...K.clauses([a,b,i],rhs));}
  measure("random3_plus_hidden_xor",n,[...F,...extra],{planted,trial,addedRank:h},planted?"WITNESS":null);
  const c=rows.at(-1).chart;if(c.status==="CHART")ck(c.affineRank>=h&&c.free<=h,"hidden independent rank");
 }
 for(const k of [4,8,16,32,64]){
  const F=[];for(let i=2;i<=k+1;i++)for(let j=i+1;j<=k+1;j++)F.push(...K.clauses([1,i,j],(i%2)^(j%2)));F.push([2,k+2,k+3]);
  measure("section79",k+3,F,{k},"WITNESS");const c=rows.at(-1).chart;ck(c.status==="CHART"&&c.active===3&&c.free===3,"section79 quotient");
 }
 for(const v of [8,12,16]){
  const E=K.seq(v).map(i=>[i,(i+1)%v]);for(let i=0;i<v/2;i++)E.push([i,i+v/2]);
  let minNum=v,minDen=1;for(let x=1;x<1<<v;x++){let k=0;for(let y=x;y;y&=y-1)k++;if(k>v/2)continue;
   const b=E.filter(([i,j])=>((x>>i)^(x>>j))&1).length;if(b*minDen<minNum*k)minNum=b,minDen=k}
  for(const odd of [false,true]){
   const F=K.seq(v).flatMap(i=>K.clauses(E.flatMap((e,j)=>e.includes(i)?[j+1]:[]),Number(i===0&&odd)));
   F.push([E.length+1,E.length+2,E.length+3]);
   measure("tseitin_gadget",E.length+3,F,{v,odd,expansion:[minNum,minDen]},odd?"EMPTY":"WITNESS");
  }
 }
 for(const [w,N] of [[3,15],[3,17],[3,21],[4,35],[4,37],[5,77],[5,83]]){
  const z=K.factor(w,N);const truth=K.seq((1<<w)-2).some((_,i)=>N%(i+2)===0&&N/(i+2)>=2&&N/(i+2)<(1<<w));
  measure("factoring",z.n,z.F,{w,N},truth?"WITNESS":"EMPTY");
 }
 for(const k of [4,10,32,64]){
  const n=3*k,F=K.seq(k).map(i=>[3*i+1,3*i+2,3*i+3]);
  measure("independent_triples",n,F,{},"WITNESS");ck(rows.at(-1).chart.active===n,"all normals active");
 }
 return {status:"PASS",seed:800369,chartCap,solveCap:cap,rows};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js")),null,2));}
