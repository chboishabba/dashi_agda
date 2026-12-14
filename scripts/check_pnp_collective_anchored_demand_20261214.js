'use strict';
// Johl Brown / DASHI, agent-assisted. Original row-anchored owner demand with mandatory blocker union. Scoped only.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),old=require('./receipts/pnp_collective_owner_escape_20261214.json').results;
function anchored(n,C,P,L,cap=10000000,mode='base'){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},metrics={nodes:0,checks:0,memo:0,deadRows:0,mandatoryPrunes:0,maxRemoved:0,bestDebt:null,jointChecks:0,jointPrunes:0,jointBranches:0,terminalCalls:0,terminalOwnerSets:0,terminalNodes:0,terminalChecks:0,ownerNodes:0,ownerMemo:0,ownerBranches:0,ownerEmpty:0};
 const bit=i=>1n<<BigInt(i),pop=x=>{let k=0;for(;x;x&=x-1n){pay();k++}return k};
 try{
  if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(L)||L<0||P.length!==n/3-1)throw Error("parameters");
  let owner=new Int32Array(n).fill(-1),pm=[],mask=[],block=[],post=Array.from({length:n},()=>[]),S=new Set(P),full=bit(n)-1n,occ=0n;pay(n+C.length+P.length);
  for(let i=0;i<P.length;i++){let a=0n;for(let r of C[P[i]]){pay();if(owner[r]>=0)throw Error("overlap");owner[r]=i;a|=bit(r)}pm[i]=a;occ|=a}
  const H=full^occ;
  for(let j=0;j<C.length;j++){let a=0n,b=0n;for(let r of C[j]){pay();a|=bit(r);if(owner[r]>=0)b|=bit(owner[r]);if(!S.has(j))post[r].push(j)}mask[j]=a;block[j]=b}
  const seen=new Set(),path=[];
  function go(I,R,F,rc){
   pay();metrics.nodes++;metrics.maxRemoved=Math.max(metrics.maxRemoved,rc);let unpaid=F&~I,debt=rc-path.length;metrics.bestDebt=metrics.bestDebt===null?debt:Math.min(metrics.bestDebt,debt);
   if(!unpaid){let chosen=P.filter((_,i)=>!(R&bit(i))).concat(path),rows=new Uint8Array(n);pay(P.length+n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("original gain replay");return {chosen,removed:P.filter((_,i)=>R&bit(i)),added:path.slice()}}
   if(seen.has(I)){metrics.memo++;return null}
   if(mode==="owner2"&&L-rc<=2){
    metrics.terminalCalls++;
    const failed=new Set(),budget=L-rc;
    function own(E,M,ec){
     pay();metrics.ownerNodes++;if(failed.has(E)){metrics.ownerMemo++;return null}
     let choices=null,all=new Set();
     for(let a=M;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,zero=false,opts=new Set();
      for(let j of post[r]){pay();metrics.terminalChecks++;if(mask[j]&I)continue;let x=block[j]&~(R|E);
       if(!x){zero=true;continue}let k=pop(x);if(ec+k<=budget){opts.add(x);all.add(x)}}
      if(!zero){if(!opts.size){metrics.ownerEmpty++;failed.add(E);return null}if(choices===null||opts.size<choices.size)choices=opts}
     }
     if(choices===null){
      metrics.terminalOwnerSets++;
      let added=[],bad=new Set();
      function fill(N){
       pay();metrics.terminalNodes++;if(!N)return added.slice();if(bad.has(N))return null;let best=null;
       for(let a=N;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,opts=[];for(let j of post[r]){pay();metrics.terminalChecks++;if((mask[j]&N)===mask[j])opts.push(j)}if(!opts.length){bad.add(N);return null}if(best===null||opts.length<best.length)best=opts;if(best.length===1)break}
       for(let j of best){pay();added.push(j);let q=fill(N^mask[j]);added.pop();if(q)return q}bad.add(N);return null
      }
      let q=fill(M);if(q){let rr=R|E,chosen=P.filter((_,i)=>!(rr&bit(i))).concat(path,q),rows=new Uint8Array(n);pay(P.length+n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("owner replay");return {chosen,removed:P.filter((_,i)=>rr&bit(i)),added:path.concat(q)}}
      choices=all;
     }
     for(let x of choices){pay();metrics.ownerBranches++;let N=M;for(let a=x;a;a&=a-1n){pay();N|=pm[(a&-a).toString(2).length-1]}let q=own(E|x,N,ec+pop(x));if(q)return q}
     failed.add(E);return null
    }
    let q=own(0n,unpaid,0);if(q)return q;seen.add(I);return null
   }
   if(mode==="terminal"&&L-rc<=1){
    metrics.terminalCalls++;
    // The paid owner boundary is fixed or has one additional owner.
    // Build the actual residual posting bank once, then solve exact
    // disjoint completion on each necessary owner candidate.
    let candidates=0n,required=null;
    for(let a=unpaid;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,extraSet=0n,zero=false;
     for(let j of post[r]){pay();metrics.terminalChecks++;if(mask[j]&I)continue;let x=block[j]&~R;if(!x)zero=true;else if(L>rc&&(x&(x-1n))===0n)extraSet|=x}
     if(!zero){required=required===null?extraSet:required&extraSet;if(!required){seen.add(I);return null}}
     candidates|=extraSet
    }
    if(required!==null)candidates=required;
    function finish(M,E){
     metrics.terminalOwnerSets++;let bank=Array.from({length:n},()=>[]),fail=new Set();pay(n);
     // Only complete columns contained in the remaining free region.
     for(let a=M;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1;
      for(let j of post[r]){pay();metrics.terminalChecks++;if((mask[j]&M)===mask[j])bank[r].push(j)}if(!bank[r].length)return null
     }
     let added=[];
     function fill(M){
      pay();metrics.terminalNodes++;if(!M)return added.slice();if(fail.has(M))return null;
      let opts=null;
      for(let a=M;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,local=[];for(let j of bank[r]){pay();if((mask[j]&M)===mask[j])local.push(j)}if(!local.length){fail.add(M);return null}if(opts===null||local.length<opts.length)opts=local;if(opts.length===1)break}
      for(let j of opts){pay();added.push(j);let q=fill(M^mask[j]);added.pop();if(q)return q}fail.add(M);return null
     }
     let q=fill(M);if(!q)return null;
     let rr=R|E,chosen=P.filter((_,i)=>!(rr&bit(i))).concat(path,q),rows=new Uint8Array(n);pay(P.length+n);
     for(let j of chosen)for(let r of C[j]){pay();rows[r]++}if(chosen.length!==n/3||!rows.every(x=>x===1))throw Error("terminal replay");
     return {chosen,removed:P.filter((_,i)=>rr&bit(i)),added:path.concat(q)}
    }
    if(required===null){let q=finish(unpaid,0n);if(q)return q}
    for(let a=candidates;a;a&=a-1n){pay();let e=a&-a,q=finish(unpaid|pm[e.toString(2).length-1],e);if(q)return q}
    seen.add(I);return null
   }
   // Every unpaid row must have an admissible original posting. Intersect
   // the new blocker requirements for each row; their union is necessary.
   let options=null,mandatory=0n,domains=[];
   for(let a=unpaid;a;a&=a-1n){pay();let r=(a&-a).toString(2).length-1,opts=[],common=null;
    for(let j of post[r]){pay();metrics.checks++;if(mask[j]&I)continue;let extra=block[j]&~R,k=pop(extra);if(rc+k>L)continue;opts.push({j,extra,k});common=common===null?extra:common&extra}
    if(!opts.length){metrics.deadRows++;seen.add(I);return null}
    mandatory|=common;domains.push({r,opts});if(options===null||opts.length<options.length)options=opts;
   }
   if(rc+pop(mandatory)>L){metrics.mandatoryPrunes++;seen.add(I);return null}
   // Joint backward demand over a small source-owned row window. Each
   // transition retains the actual disjoint footprint and union of blockers.
   // For every first posting, require compatible joint payment of the
   // selected window; retain its minimum union as an admissible lower bound.
   if((mode==="joint2"||mode==="joint3")&&domains.length>1&&L-rc<=3&&options.length>1){
    let sorted=domains.slice().sort((a,b)=>a.opts.length-b.opts.length||a.r-b.r);
    let W=sorted.slice(0,Math.min(mode==="joint3"?3:2,sorted.length));
    let viable=[];
    for(let first of W[0].opts){
     pay();let best=Infinity;
     function join(i,J,B){
      pay();metrics.jointChecks++;
      let k=pop(B|mandatory);if(rc+k>L||k>=best)return;
      while(i<W.length&&(J&bit(W[i].r)))i++;
      if(i===W.length){best=k;return}
      for(let q of W[i].opts){pay();if(J&mask[q.j])continue;join(i+1,J|mask[q.j],B|q.extra)}
     }
     join(1,mask[first.j],first.extra);
     if(best<Infinity)viable.push({...first,joint:best});else metrics.jointBranches++;
    }
    if(!viable.length){metrics.jointPrunes++;seen.add(I);return null}
    options=viable;
   }
   options.sort((a,b)=>(a.joint??a.k)-(b.joint??b.k)||a.k-b.k||a.j-b.j);
   for(let {j,extra,k} of options){pay();let G=F;for(let b=extra;b;b&=b-1n){pay();G|=pm[(b&-b).toString(2).length-1]}path.push(j);let z=go(I|mask[j],R|extra,G,rc+k);path.pop();if(z)return z}
   seen.add(I);return null
  }
  let z=go(0n,0n,H,0);return {status:z?"WITNESS":"SCOPED_REFUSED",work,...metrics,...z}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,...metrics};throw e}
}
function campaign(mode='base'){let s=369225,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},T={fixtures:0,subsets:0,queries:0,positive:0,negative:0,caps:0,mandatoryPrunes:0};
 for(let t=0;t<450;t++){let n=3*(2+rnd(4)),P=Array.from({length:n/3-1},(_,i)=>i),C=P.map(i=>[3*i,3*i+1,3*i+2]);for(let i=0;i<3+rnd(10);i++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%4===0)C.push([n-3,n-2,n-1]);
 let best=Infinity;for(let a=0;a<2**C.length;a++){T.subsets++;let Y=C.flatMap((_,j)=>a>>j&1?[j]:[]);if(Y.length===n/3&&new Set(Y.flatMap(j=>C[j])).size===n)best=Math.min(best,P.filter(j=>!Y.includes(j)).length)}
 for(let L=0;L<=P.length;L++){let z=anchored(n,C,P,L,10000000,mode),yes=best<=L;if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("gain oracle");if(anchored(n,C,P,L,z.work-1,mode).status!=="UNKNOWN")throw Error("cap");T.queries++;T.caps++;T.positive+=Number(yes);T.negative+=Number(!yes);T.mandatoryPrunes+=z.mandatoryPrunes}T.fixtures++
 }return T
}
function runActual(n,C,row,cap=25000000){
 let work=0,results=[],T={completed:0,unknown:0,nodes:0,checks:0,memo:0,mandatoryPrunes:0};
 // Round-robin wider owner budgets; use actual retained original states.
 for(let L of [4,6,8,12,63])for(let w of row.records){if(cap-work<1000)return {status:"UNKNOWN",work,T,results};let z=anchored(n,C,w.P,L,Math.min(L<=6?600000:1000000,cap-work));work+=z.work;T.nodes+=z.nodes;T.checks+=z.checks;T.memo+=z.memo;T.mandatoryPrunes+=z.mandatoryPrunes;T.completed+=Number(z.status==="SCOPED_REFUSED");T.unknown+=Number(z.status==="UNKNOWN");results.push({i:w.i,L,...z});if(z.status==="WITNESS")return {status:"WITNESS",work,T,results,chosen:z.chosen,predecessor:w.P}}
 return {status:"UNKNOWN",work,T,results}
}
function run(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...runActual(n,C,old.find(x=>x.seed===o.seed))});return {}});return results}
module.exports={anchored,campaign,runActual,run};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:run()}));
