'use strict';
// Johl Brown / DASHI, agent-assisted. Connected original blocker relation; no unrestricted acquisition claim.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');const old=require('./receipts/pnp_complete_optimal_pull_20261214.json').results;
function connected(n,C,P,L,pay){
 const own=new Int32Array(n).fill(-1),S=new Set(P),m=C.length,mask=[],R=[],adj=Array.from({length:P.length},()=>[]),outside=[];pay(n+m+P.length);
 let occupied=0n;for(let i=0;i<P.length;i++)for(let r of C[P[i]]){pay();if(own[r]>=0)throw Error("incumbent overlap");own[r]=i;occupied|=1n<<BigInt(r)}
 const bit=i=>1n<<BigInt(i),pop=v=>{let k=0;for(;v;v&=v-1n){pay();k++}return k};
 for(let j=0;j<m;j++){let a=0n,b=0n;for(let r of C[j]){pay();a|=bit(r);if(own[r]>=0)b|=bit(own[r])}mask[j]=a;R[j]=b;if(!S.has(j)){outside.push(j);for(let v=b;v;v&=v-1n){pay();adj[(v&-v).toString(2).length-1].push(j)}}}
 const neutral=[],seen=new Set();let nodes=0,checks=0,gain=null;
 function visit(root,D,covered,B,nB){
  pay();let key=D.slice().sort((a,b)=>a-b).join(",");if(seen.has(key))return;seen.add(key);nodes++;
  if(D.length>=nB){let removed=P.filter((_,i)=>B&bit(i)),q=P.filter((_,i)=>!(B&bit(i))).concat(D);pay(P.length);if(D.length>nB){gain={chosen:q,removed,added:D.slice()};return}neutral.push({chosen:q,removed,added:D.slice()})}
  if(D.length>=L+1)return;
  let cand=new Set();for(let v=B;v;v&=v-1n){pay();for(let j of adj[(v&-v).toString(2).length-1]){pay();if(j>root)cand.add(j)}}
  for(let j of cand){pay();checks++;if(covered&mask[j])continue;let more=R[j]&~B,k=nB+pop(more);if(k>L)continue;visit(root,D.concat(j),covered|mask[j],B|R[j],k);if(gain)return}
 }
 for(let j of outside){pay();let k=pop(R[j]);if(k<=L)visit(j,[j],mask[j],R[j],k);if(gain)break}
 return {gain,neutral,nodes,checks}
}
function campaign(){let s=369224,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n};let T={fixtures:0,subsets:0,neutral:0,gains:0,negative:0};
 for(let t=0;t<400;t++){let n=3*(2+rnd(3)),P=Array.from({length:n/3-1},(_,i)=>i),C=P.map(i=>[3*i,3*i+1,3*i+2]);for(let i=0;i<2+rnd(9);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}
 let z=connected(n,C,P,3,()=>{}),expected=[],gain=false,own=new Map(P.flatMap(j=>C[j].map(r=>[r,j]))),outside=C.flatMap((_,j)=>P.includes(j)?[]:[j]);
 for(let mask=1;mask<2**outside.length;mask++){T.subsets++;let D=outside.filter((_,i)=>mask>>i&1);if(D.length>4||new Set(D.flatMap(j=>C[j])).size!==3*D.length)continue;let bs=D.map(j=>new Set(C[j].filter(r=>own.has(r)).map(r=>own.get(r)))),B=new Set(bs.flatMap(x=>[...x]));if(B.size>3)continue;
 let reach=new Set([0]);for(let i=0;i<D.length;i++)for(let j=0;j<D.length;j++)if(reach.has(j)&&[...bs[j]].some(v=>bs[i].has(v)))reach.add(i); // iterate to fixed point
 let prev=-1;while(prev!==reach.size){prev=reach.size;for(let i=0;i<D.length;i++)for(let j of [...reach])if([...bs[j]].some(v=>bs[i].has(v)))reach.add(i)}
 if(reach.size!==D.length)continue;if(D.length>B.size)gain=true;if(D.length===B.size)expected.push(D.join(","))
 }
 if(Boolean(z.gain)!==gain)throw Error("gain");if(!gain){let a=z.neutral.map(q=>q.added.slice().sort((a,b)=>a-b).join(",")).sort();if(a.join(";")!==expected.sort().join(";"))throw Error("neutral oracle");T.neutral+=a.length;T.negative++}else T.gains++;T.fixtures++
 }return T
}
function actual(n,C,row,L=3,cap=25000000){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},seen=new Set(),queue=[],T={seeds:0,completed:0,neutral:0,newStates:0,nodes:0,checks:0,changedHoles:0},records=[];
 function admit(P,origin){pay(P.length);let p=P.slice().sort((a,b)=>a-b),key=p.join(",");if(seen.has(key))return false;seen.add(key);queue.push({P:p,origin});return true}
 try{for(let w of row.records)for(let P of w.allOptimal)admit(P,{window:[w.i,w.j]});T.seeds=queue.length;
 for(let i=0;i<queue.length;i++){let {P,origin}=queue[i],before=work,z=connected(n,C,P,L,pay);T.completed++;T.nodes+=z.nodes;T.checks+=z.checks;T.neutral+=z.neutral.length;let newStates=0;for(let a of z.neutral){pay();if(admit(a.chosen,{parent:i,removed:a.removed,added:a.added})){newStates++;T.newStates++;if(new Set(P.flatMap(j=>C[j])).size!==3*P.length)throw Error("packing");if(new Set(a.chosen.flatMap(j=>C[j])).size!==3*P.length)throw Error("neutral replay");let h=new Set(P.flatMap(j=>C[j]));if(a.chosen.some(j=>C[j].some(r=>!h.has(r))))T.changedHoles++}}
 records.push({i,P,origin,newStates,neutral:z.neutral.length,work:work-before,nodes:z.nodes,checks:z.checks});if(z.gain){let a=z.gain.chosen;if(a.length!==n/3||new Set(a.flatMap(j=>C[j])).size!==n)throw Error("gain replay");return {status:"WITNESS",work,T,records,...z.gain,predecessor:P}}
 }return {status:"SCOPED_REFUSED",work,T,records,queue}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,T,records,queued:queue.length,queue};throw e}
}
function run(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...actual(n,C,old.find(r=>r.seed===o.seed))});return {}});return results}
module.exports={connected,campaign,actual,run};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:run()}));
