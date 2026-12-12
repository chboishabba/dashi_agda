// Section100: original-source incremental defect repair; no completeness claim.
function campaign(K,M){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(v,m)=>{if(!v)throw Error(m||"repair campaign")};let seed=941369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let small={n:0,sat:0,old:0,new:0,oldWork:0,newWork:0},large=[],checks=0;
 for(let n=1;n<=7;n++)for(let t=0;t<12;t++){let F=seq(rnd(12)).map(()=>{let I=new Set(),s=1+rnd(Math.min(n,3));while(I.size<s)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),truth=seq(2**n).filter(x=>M.valid(F,BigInt(x)));
 let a=K.portfolio(F,n,16,new M.Work(20000000),"gated",true),b=K.portfolio(F,n,16,new M.Work(20000000),"gated","repair");for(let q of [a,b])if(q.status==="WITNESS")ck(truth.includes(Number(q.witness)));small.n++;small.sat+=Number(truth.length>0);small.old+=Number(a.status==="WITNESS");small.new+=Number(b.status==="WITNESS");small.oldWork+=a.work;small.newWork+=b.work}
 for(let n of [12,20,32,48]){let F=seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(i=>rnd(2)?i:-i);if(c.every(x=>x<0))c[0]=-c[0];return c});
 let a=K.portfolio(F,n,4,new M.Work(2000000),"gated",true),b=K.portfolio(F,n,4,new M.Work(2000000),"gated","repair");for(let q of [a,b])if(q.status==="WITNESS")ck(M.valid(F,BigInt(q.witness)));large.push({n,old:a.status,new:b.status,oldWork:a.work,newWork:b.work,bypass:b.bypass??null,stats:b.stats??null})}
 for(let n=1;n<=8;n++)for(let t=0;t<40;t++){let F=seq(rnd(n*5)).map(()=>seq(rnd(5)).map(()=> (rnd(2)?1:-1)*(1+rnd(n)))),B=new M.Work(1000000),q=K.repair(F,n,B,64);if(q.status==="WITNESS")ck(M.valid(F,BigInt(q.witness)));checks++}
 return {small,large,checks}
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_section94_weighted_sector_20261202.js'),require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
