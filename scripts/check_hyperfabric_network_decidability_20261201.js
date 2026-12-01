#!/usr/bin/env node
// Independent finite network and literal Syracuse differential campaign; not kernel acceptance.
function campaign(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 function reference(next,hit,s){const seen=new Set();for(;;){if(hit[s])return 1;if(seen.has(s))return -1;seen.add(s);s=next[s]}}
 function candidate(next,hit,s,budget){const path=[],seen=new Set();let x=s;for(let k=0;k<=budget;k++){path.push(x);if(hit[x])return {trit:1,path,hitAt:k};if(seen.has(x))break;seen.add(x);if(k<budget)x=next[x]}
  const closed=seen.has(s)&&[...seen].every(y=>seen.has(next[y])&&!hit[y]);
  return {trit:closed?-1:0,path,region:[...seen],closed}}
 function refine(next,hit){
  let keys=hit.map(Number),rounds=0,work=0;
  for(;;){const dict=new Map(),out=keys.map((k,i)=>{work++;const pair=k+":"+keys[next[i]];if(!dict.has(pair))dict.set(pair,dict.size);return dict.get(pair)});
   rounds++;let stable=true;for(let i=0;i<keys.length;i++)for(let j=0;j<keys.length;j++){work++;if((keys[i]===keys[j])!==(out[i]===out[j]))stable=false}
   keys=out;if(stable)break;assert(rounds<=next.length,"rank failed")}
  const qnext=[],qhit=[],representatives=[];
  for(let i=0;i<keys.length;i++){const k=keys[i],d=keys[next[i]];if(representatives[k]===undefined){representatives[k]=i;qnext[k]=d;qhit[k]=hit[i]}else assert(qnext[k]===d&&qhit[k]===hit[i],"unsafe quotient")}
  return {keys,qnext,qhit,representatives,rounds,work};
 }
 const stats={graphs:0,seeds:0,observations:0,positive:0,negative:0,unresolved:0,fullBudget:0,quotientComparisons:0,replayChecks:0,rankRounds:0,partitionWork:0};
 for(let n=1;n<=4;n++)for(let code=0;code<n**n;code++){let c=code;const next=Array.from({length:n},()=>{const x=c%n;c=Math.floor(c/n);return x});
 for(let mask=0;mask<2**n;mask++){const hit=next.map((_,i)=>!!(mask&(1<<i)));stats.graphs++;const q=refine(next,hit);stats.rankRounds+=q.rounds;stats.partitionWork+=q.work;
 for(let s=0;s<n;s++){stats.seeds++;const truth=reference(next,hit,s);assert(reference(q.qnext,q.qhit,q.keys[s])===truth,"quotient decision");stats.quotientComparisons++;
 for(let b=0;b<=n;b++){const out=candidate(next,hit,s,b);stats.observations++;if(out.trit===1)stats.positive++;else if(out.trit===-1)stats.negative++;else stats.unresolved++;
 assert(out.trit===0||out.trit===truth,"unsound result");if(b===n){assert(out.trit===truth,"full finite budget");stats.fullBudget++}
 for(let k=0;k<out.path.length;k++){assert(k===0?out.path[k]===s:next[out.path[k-1]]===out.path[k],"source replay");stats.replayChecks++}
 if(out.trit===-1)assert(out.region.includes(s)&&out.region.every(x=>!hit[x]&&out.region.includes(next[x])),"bad exclusion");
 if(out.trit===1)assert(hit[out.path[out.hitAt]],"bad witness");
 }
 }}
 }
 // Infinite fine growth, exact two-bit quotient, retained full BigInt coordinate.
 let phaseChecks=0;for(let enabled of [false,true])for(let start of [0,1]){let fine=[enabled,start,3n**256n],q=[enabled,start];for(let t=0;t<4096;t++){assert(fine[0]===q[0]&&fine[1]===q[1]&&fine[2]===3n**256n+BigInt(t),"fine replay");assert((fine[0]&&!!fine[1])===(q[0]&&!!q[1]),"target");fine=[fine[0],1-fine[1],fine[2]+1n];q=[q[0],1-q[1]];phaseChecks++}}
 // Literal Collatz finite barriers: independent stepwise and affine prefix replay.
 let collatzStarts=0,collatzEdges=0,maxHorizon=0;
 for(let start=2n;start<=16384n;start++){let x=start,A=0n,p=1n,d=1n,t=0;while(x>=start&&t<2048){if(x%2n===0n){x/=2n}else{x=(3n*x+1n)/2n;A=3n*A+d;p*=3n}d*=2n;t++;assert(d*x===p*start+A,"affine source replay");collatzEdges++}
 assert(x<start,"bounded fixture unresolved");assert((d-p)*start>A,"strict barrier");collatzStarts++;maxHorizon=Math.max(maxHorizon,t)}
 return {...stats,phaseChecks,collatzStarts,collatzEdges,maxHorizon};
}
console.log(JSON.stringify(campaign(),null,2));
