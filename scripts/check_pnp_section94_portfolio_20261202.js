// Section94 actual portfolio independent acceptance.
function verifyPortfolio(K,M){
 let seed=941369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ck=(v,m)=>{if(!v)throw Error(m||"portfolio")},seq=n=>Array.from({length:n},(_,i)=>i);
 let checked=0,inhabited=0,witness=0,unknown=0,positiveUnknown=0,negative=0,work=[],large=[];
 for(let n=1;n<=7;n++)for(let t=0;t<12;t++){
  let F=seq(rnd(12)).map(()=>{let I=new Set(),s=1+rnd(Math.min(n,3));while(I.size<s)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),truth=seq(2**n).filter(x=>M.valid(F,BigInt(x)));
  if(truth.length)inhabited++;else negative++;
  let q=K.portfolio(F,n,16,new M.Work(20000000));checked++;
  if(q.status==="WITNESS"){ck(truth.includes(Number(q.witness)));witness++}else{unknown++;if(truth.length)positiveUnknown++}
  ck(q.work<=20000000);work.push(q.work);
 }
 for(let n of [12,20,32,48]){
  let F=seq(Math.round(4.26*n)).map(()=>{let I=new Set();while(I.size<3)I.add(1+rnd(n));let c=[...I].map(i=>rnd(2)?i:-i);if(c.every(x=>x<0))c[0]=-c[0];return c});
  let q=K.portfolio(F,n,4,new M.Work(2000000));if(q.status==="WITNESS")ck(M.valid(F,BigInt(q.witness)));large.push({n,status:q.status,work:q.work,steps:q.steps,completedTrials:q.trials.length,reason:q.reason??null});
 }
 const q=K.portfolio([[1]],1,1,new M.Work(0));ck(q.status==="UNKNOWN"&&q.work===0);
 return {checked,inhabited,negative,witness,unknown,positiveUnknown,maxWork:Math.max(...work),large,zeroCap:q.status}
}
module.exports=verifyPortfolio;
if(require.main===module)console.log(JSON.stringify(verifyPortfolio(require('./check_pnp_section94_weighted_sector_20261202.js'),require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));
