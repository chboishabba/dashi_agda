'use strict';
// Johl Brown / DASHI, agent-assisted. Same-source signed original cores. Reuses original omittedBranchCore and exteriorCore proof discipline; positive/negative assumption provenance is retained jointly.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results;
function mixedSession(n,C,limit=25000000){
 let work=0,cap=limit,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},bit=i=>1n<<BigInt(i),idx=v=>(v&-v).toString(2).length-1,pop=v=>{let k=0;for(;v;v&=v-1n){pay();k++}return k},m=C.length,full=bit(n)-1n,all=bit(m)-1n,post=Array(n).fill(0n),mask=[],conflict=[],T={nodes:0,branches:0,dead:0,backjumps:0,queries:0,refused:0,unknown:0,positiveOnly:0,negativeOnly:0,mixed:0};
 pay(n+m);for(let j=0;j<m;j++){let a=0n;if(C[j].length!==3||new Set(C[j]).size!==3)throw Error("triple");for(let r of C[j]){pay();if(r<0||r>=n)throw Error("row");a|=bit(r);post[r]|=bit(j)}mask[j]=a}
 for(let j=0;j<m;j++){pay();conflict[j]=C[j].reduce((v,r)=>{pay();return v|post[r]},0n)}
 function bits(v){let a=[];for(;v;v&=v-1n){pay();a.push(idx(v))}return a}
 function toMask(a){let v=0n;for(let j of a){pay();v|=bit(j)}return v}
 function solve(pins,support,allowance=500000){
  let before=work;cap=Math.min(limit,work+allowance);let start={...T},path=pins.slice();function out(status,extra={}){return {status,work:work-before,...Object.fromEntries(Object.keys(T).map(k=>[k,T[k]-start[k]])),...extra}}
  try{
   T.queries++;let B=toMask(support),X=0n,Q=full,A=B;for(let j of pins){pay();if(!(B&bit(j))||(mask[j]&~Q))throw Error("pin");X|=bit(j);Q^=mask[j];A&=~conflict[j]}let root=X,omitted=all&~B;
   function lost(r,X,A){let p=0n,q=0n;for(let v=post[r]&~A;v;v&=v-1n){pay();let j=idx(v),w=conflict[j]&X;if(w)p|=w&-w;else{if(!(omitted&bit(j)))throw Error("missing loss cause");q|=bit(j)}}return {p,q}}
   function go(X,Q,A){
    pay();T.nodes++;if(!Q){pay(path.length);return {chosen:path.slice()}}
    let best=0n,r=-1,sz=Infinity;
    for(let v=Q;v;v&=v-1n){pay();let i=idx(v),d=post[i]&A;if(!d){T.dead++;return lost(i,X,A)}let k=0;for(let w=d;w&&k<sz;w&=w-1n){pay();k++}if(k<sz){best=d;sz=k;r=i}if(k===1)break}
    let {p,q}=lost(r,X,A),opts=[];
    for(let v=best;v;v&=v-1n){pay();let j=idx(v),score=0;for(let t of C[j]){pay();score+=pop(post[t]&A)}opts.push({j,score})}opts.sort((a,b)=>a.score-b.score||a.j-b.j);
    for(let {j} of opts){pay();T.branches++;let a=bit(j);path.push(j);let z=go(X|a,Q^mask[j],A&~conflict[j]);path.pop();if(z.chosen)return z;if((z.p&~(X|a))||(z.q&~omitted))throw Error("child proof scope");if(!(z.p&a)){T.backjumps++;return z}p|=z.p&~a;q|=z.q}
    if((p&~X)||(q&~omitted))throw Error("parent proof scope");return {p,q}
   }
   let z=go(X,Q,A);if(z.chosen){pay(n+z.chosen.length);let rows=new Uint8Array(n),Y=new Set(z.chosen);for(let j of z.chosen)for(let r of C[j]){pay();rows[r]++}if(!rows.every(r=>r===1)||pins.some(j=>!Y.has(j))||z.chosen.some(j=>!(B&bit(j))))throw Error("mixed replay");return out("WITNESS",{chosen:z.chosen})}
   if((z.p&~root)||(z.q&~omitted))throw Error("root proof scope");let plus=bits(z.p),minus=bits(z.q);T.refused++;if(plus.length&&minus.length)T.mixed++;else if(plus.length)T.positiveOnly++;else if(minus.length)T.negativeOnly++;return out("CORE",{plus,minus})
  }catch(e){if(e===stop){T.unknown++;return out("UNKNOWN")}throw e}finally{cap=limit}
 }
 function actions(pins,support,plus,minus,style=0){
  let X=toMask(pins),B=toMask(support),Q=full;for(let j of pins){pay();Q&=~mask[j]}
  let candidates=[];for(let j of plus){pay();let after=X&~bit(j),score=0;for(let v=conflict[j]&B;v;v&=v-1n){pay();let k=idx(v);if(k===j||conflict[k]&after)continue;for(let r of C[k]){pay();score+=Q&bit(r)?5:1}}candidates.push({kind:"release",j,score:score+(style===1?4:0)})}
  for(let j of minus){pay();let score=0;for(let r of C[j]){pay();if(Q&bit(r))score+=5}if(conflict[j]&X)score=0;candidates.push({kind:"admit",j,score:score+(style===2?4:0)})}
  candidates.sort((a,b)=>b.score-a.score||a.j-b.j||a.kind.localeCompare(b.kind));return candidates
 }
 return {solve,actions,pay,stats:()=>({...T,work}),get work(){return work},get left(){return limit-work},stop}
}
function campaign(){let seed=369801,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={fixtures:0,subsets:0,queries:0,witnesses:0,cores:0,mixed:0,positive:0,negative:0,empty:0,verifiedGlobalImplications:0,caps:0};
 for(let t=0;t<400;t++){let n=3*(2+rnd(3)),C=[];for(let i=0;i<4+rnd(10);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let Y=[];for(let a=0;a<2**C.length;a++){T.subsets++;let q=C.flatMap((_,j)=>a>>j&1?[j]:[]);if(q.length*3===n&&new Set(q.flatMap(j=>C[j])).size===n)Y.push(new Set(q))}
  let S=mixedSession(n,C,1e7);for(let k=0;k<4;k++){let support=C.map((_,i)=>i).filter(()=>rnd(3)!==0),pins=[],rows=new Set();if(k)for(let j of support)if(rnd(3)===0&&C[j].every(r=>!rows.has(r))){pins.push(j);C[j].forEach(r=>rows.add(r))}
   let yes=Y.some(y=>pins.every(j=>y.has(j))&&[...y].every(j=>support.includes(j))),z=S.solve(pins,support,1e6);if(z.status==="UNKNOWN"||(z.status==="WITNESS")!==yes)throw Error("mixed oracle");if(z.status==="WITNESS")T.witnesses++;else{T.cores++;if(z.plus.some(j=>!pins.includes(j))||z.minus.some(j=>support.includes(j)))throw Error("scope");for(let y of Y){T.verifiedGlobalImplications++;if(z.plus.every(j=>y.has(j))&&!z.minus.some(j=>y.has(j)))throw Error("false global signed core")}if(z.plus.length&&z.minus.length)T.mixed++;else if(z.plus.length)T.positive++;else if(z.minus.length)T.negative++;else T.empty++}
   let Q=mixedSession(n,C,1e7);if(Q.solve(pins,support,z.work-1).status!=="UNKNOWN")throw Error("cap");T.caps++;T.queries++
  }T.fixtures++
 }return T
}
function acquire(n,C,carriers,limit=25000000){
 let S=mixedSession(n,C,limit),initial=[...new Set(carriers.flat())],indices=[...new Set([0,Math.floor(carriers.length/3),Math.floor(carriers.length*2/3),carriers.length-1])],attempts=[],chosen=null,T={released:0,admitted:0,policyUnknownMoves:0,largestBank:initial.length,smallestPins:Math.max(...carriers.map(p=>p.length))};
 try{for(let i of indices){if(S.left<5000)break;let pins=carriers[i].slice(),bank=new Set(initial),trail=[],start=S.work,record={i,trail,work:0,pins:[],support:[]};attempts.push(record);let allowance=Math.ceil(limit/indices.length);
  try{while(S.left>5000&&S.work-start<allowance){let rem=Math.min(S.left,allowance-(S.work-start));if(rem<1000)break;let z=S.solve(pins,[...bank],Math.min(500000,rem));let h={pins:pins.length,bank:bank.size,...z,actions:[]};trail.push(h);if(z.status==="WITNESS"){chosen=z.chosen;break}
    if(z.status==="CORE"&&!z.plus.length&&!z.minus.length)break;
    let plus=z.status==="CORE"?z.plus:pins,minus=z.status==="CORE"?z.minus:C.map((_,j)=>j).filter(j=>!bank.has(j));if(z.status==="UNKNOWN")T.policyUnknownMoves++;
    let a=S.actions(pins,[...bank],plus,minus,i%3);if(!a.length)break;
    // Bounded collective reopening: use up to four signed core edges,
    // or heuristic widening after UNKNOWN, never label those moves proof.
    let used=0;for(let x of a){S.pay();if(used>=4)break;if(x.kind==="release"){if(!pins.includes(x.j))continue;pins=pins.filter(j=>j!==x.j);T.released++}else{if(bank.has(x.j))continue;bank.add(x.j);T.admitted++}h.actions.push(x);used++}
    T.largestBank=Math.max(T.largestBank,bank.size);T.smallestPins=Math.min(T.smallestPins,pins.length);
    if(!used)break;
   }}finally{record.work=S.work-start;record.pins=pins;record.support=[...bank]}if(chosen)break
 }}catch(e){if(e!==S.stop)throw e}
 return {status:chosen?"WITNESS":"UNKNOWN",...S.stats(),policy:T,attempts,chosen}
}
function actual(){let a=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)a.push({seed:o.seed,...acquire(n,C,ret.find(x=>x.seed===o.seed).closure.queue.map(x=>x.P))});return {}});return a}
module.exports={mixedSession,campaign,acquire,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:actual()}));
