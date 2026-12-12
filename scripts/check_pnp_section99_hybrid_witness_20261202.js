// Section99: actual partial signed-cell witness projection and component representative acceptance.
function campaign(K,M){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"check")};let seed=941369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let small={tested:0,inhabited:0,old:0,new:0,oldWork:0,newWork:0,methods:{}},large=[];
 for(let n=1;n<=7;n++)for(let t=0;t<12;t++){
  let F=seq(rnd(12)).map(()=>{let I=new Set(),s=1+rnd(Math.min(n,3));while(I.size<s)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),truth=seq(2**n).filter(x=>M.valid(F,BigInt(x)));
  let a=K.portfolio(F,n,16,new M.Work(20000000),"gated"),b=K.portfolio(F,n,16,new M.Work(20000000),"gated",true);
  for(let q of [a,b])if(q.status==="WITNESS")ck(truth.includes(Number(q.witness)));
  small.tested++;small.inhabited+=Number(truth.length>0);small.old+=Number(a.status==="WITNESS");small.new+=Number(b.status==="WITNESS");small.oldWork+=a.work;small.newWork+=b.work;if(b.bypass)small.methods[b.bypass]=(small.methods[b.bypass]??0)+1;
 }
 // Same original resistant controls, no planting witness supplied.
 for(let n of [12,20,32,48]){let F=seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(i=>rnd(2)?i:-i);if(c.every(x=>x<0))c[0]=-c[0];return c});
 let a=K.portfolio(F,n,4,new M.Work(2000000),"gated"),b=K.portfolio(F,n,4,new M.Work(2000000),"gated",true);for(let q of [a,b])if(q.status==="WITNESS")ck(M.valid(F,BigInt(q.witness)));large.push({n,old:a.status,new:b.status,oldWork:a.work,newWork:b.work,oldSteps:a.steps,newSteps:b.steps,bypass:b.bypass??null})}
 let seed2=990369,rand=n=>{seed2=(Math.imul(seed2,1664525)+1013904223)>>>0;return Math.floor(seed2/4294967296*n)},checks=0,methods={},nonzero=0;
 for(let n=2;n<=8;n++)for(let i=0;i<20;i++){
  let F=seq(n+3).map(()=>{let I=new Set();while(I.size<Math.min(3,n))I.add(1+rand(n));return [...I].map(j=>rand(2)?j:-j)}),k=1+rand(3),p=seq(rand(n+k)).map(()=>rand(3)),b=p.length===n+k-1?seq(rand(k)).map(()=>rand(3)):[];
  let q=K.adaptiveObserve(F,n,k,p,b,8,new M.Work(20000000),true,null,true);
  if(q.status==="WITNESS"){ck(M.valid(F,BigInt(q.witness)));methods[q.bypass]=(methods[q.bypass]??0)+1;nonzero+=Number(q.witness!=="0")}
  else{let r=K.values(F,n,k,p,b);ck(q.lower.every((x,j)=>x<=r.v[j]&&r.v[j]<=q.upper[j]))}checks++;
 }
 return {small,large,checks,methods,nonzero}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_section94_weighted_sector_20261202.js'),require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
