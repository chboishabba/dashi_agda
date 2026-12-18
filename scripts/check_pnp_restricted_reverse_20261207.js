'use strict';
// JMD / DASHI; independent reverse-domain replay against exhaustive finite oracle.
function campaign(K){let seed=1987369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,counts={cases:0,positive:0,negative:0,identical:0},work={fullReverse:0,restrictedReverse:0},negativeWork={fullReverse:0,restrictedReverse:0};
for(let n=1;n<=8;n++)for(let t=0;t<60;t++){let F=Array.from({length:rnd(4*n+1)},()=>Array.from({length:rnd(5)},()=> (rnd(2)?1:-1)*(1+rnd(n)))),x=BigInt(rnd(1<<n)),a=K.exactProductiveAcquire(n,F,100000000,x,"support-projected-restricted"),b=K.exactProductiveAcquire(n,F,100000000,x,"support-projected-restricted-reverse");let exists=false;for(let y=0n;y<(1n<<BigInt(n));y++)if(K.valid(F,y)){exists=true;break}
if(a.status!==b.status||a.witness!==b.witness||!!a.stats.empty!==!!b.stats.empty||exists!==(b.status==="WITNESS"))throw Error("oracle mismatch");counts.cases++;counts.identical++;counts.positive+=Number(exists);counts.negative+=Number(!exists);work.fullReverse+=a.work;work.restrictedReverse+=b.work;if(!exists){negativeWork.fullReverse+=a.work;negativeWork.restrictedReverse+=b.work}}
if(K.exactProductiveAcquire(1,[[1]],0,0n,"support-projected-restricted-reverse").status!=="UNKNOWN")throw Error("budget");return {counts,work,negativeWork}}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'))));
