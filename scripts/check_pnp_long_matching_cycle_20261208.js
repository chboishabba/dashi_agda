'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Classical alternating cycle matching; original guarded signed conservation controls.
function cycleFamily(k,seed){
 let rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},perm=Array.from({length:3*k},(_,i)=>i+2);for(let i=perm.length-1;i>0;i--){let j=rnd(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
 const lit=perm.map(v=>rnd(2)?-v:v),P=i=>lit[3*i],Q=i=>lit[3*i+1],S=i=>lit[3*i+2],F=[[1]],n=3*k+1;let plant=1n;
 for(let i=0;i<k;i++)for(let l of [P(i),Q(i),S(i)])if((l>0)===(l===S(i)))plant|=1n<<BigInt(Math.abs(l)-1);
 for(let i=0;i<k;i++)for(let c of [[P(i),Q(i),S(i)],[P(i),Q(i),S((i+k-1)%k)]]){F.push([-1,...c]);for(let j=0;j<3;j++)for(let t=j+1;t<3;t++)F.push([-1,-c[j],-c[t]])}
 F.push([-1,S(0),S(Math.floor(k/3)),S(Math.floor(2*k/3))]);
 return {n,F,plant}
}

function cycleCampaign(K,A,S,E){
 let rows=[],points=0;
 for(let k of [4,8,16,32,64,96,128,192,256])for(let t=0;t<3;t++){
  let {n,F,plant}=cycleFamily(k,129987+100*k+t),Q=K.productiveSource(n,F,0n,new K.Work(100000000)),z=E.exchange(K,n,Q,1000000,{audit:k<=8}),a=A.fibreWalk(K,n,Q,1000000),s=S.signedOneAcquire(n,Q.F,{work:1000000}),b=K.unitGeometrySolve(n,Q.F,1000000,"signed-original"),w=K.unitGeometrySolve(n,Q.F,1000000,"watched");if(!K.valid(F,plant)||Q.defect!==1)throw Error("source");
  if(k===4)for(let y=0n;y<1n<<BigInt(n);y++){points++;if(K.valid(F,y)&&y!==plant)throw Error("unique source")}
  for(let u of [z,a,b,w])if(u.status==="WITNESS"&&BigInt(u.witness)!==plant)throw Error("original unique");
  if(s.status==="WITNESS"&&!F.every(c=>c.some(l=>s.model[Math.abs(l)-1]===Number(l>0))))throw Error("modular");
  rows.push({k,t,n,F,plant:String(plant),exchange:z,fibre:{status:a.status,work:a.work},signed:{status:b.status,work:b.work},watched:{status:w.status,work:w.work},modular:{status:s.status,work:s.work}})
 }return {points,rows}
}
function forcedCycleCampaign(K,E){let rows=[];for(let k of [4,8,16,32,64,96,128,192,256])for(let t=0;t<3;t++){let {n,F,plant}=cycleFamily(k,129987+100*k+t),Q=K.productiveSource(n,F,0n,new K.Work(100000000)),z=E.exchange(K,n,Q,1000000,{sourceOrder:true,audit:true});if(z.status!=="WITNESS"||BigInt(z.witness)!==plant||z.stats.cycles!==1||z.stats.changed!==2*k)throw Error("long cycle");rows.push({k,t,n,result:z})}return {rows}}
module.exports={cycleFamily,cycleCampaign,forcedCycleCampaign};
if(require.main===module)console.log(JSON.stringify((process.argv.includes('--source-order')?((K,A,S,E)=>forcedCycleCampaign(K,E)):cycleCampaign)(...["check_pnp_mixed_source_certificate_20261129.js","check_pnp_conservation_fibre_walk_20261208.js","check_pnp_signed_one_conservation_20261208.js","check_pnp_overlapping_matching_exchange_20261208.js"].map(n=>require('./'+n))),null,2));
