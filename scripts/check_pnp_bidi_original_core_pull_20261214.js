'use strict';
// Johl Brown / DASHI, agent-assisted. Extend original exterior cores with conflict-directed backjumping and source-owned release. Classical exact-cover branching and conflict-directed search.
const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results;
function session(n,C,limit=50000000,cacheLimit=2048){
 let work=0,cap=limit,stop=Symbol(),T={nodes:0,dead:0,branches:0,backjumps:0,cores:0,cacheHits:0,cacheTests:0,cacheStored:0,rootQueries:0,rootRefusals:0,rootUnknown:0,maxRank:0},pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},bit=i=>1n<<BigInt(i),idx=v=>(v&-v).toString(2).length-1,pop=v=>{let k=0;for(;v;v&=v-1n){pay();k++}return k};
 const m=C.length,full=bit(n)-1n,all=bit(m)-1n,post=Array(n).fill(0n),mask=[],collision=[],by=Array.from({length:m},()=>[]),archive=[],keys=new Set();
 pay(n+m);
 for(let j=0;j<m;j++){let a=0n;if(C[j].length!==3||new Set(C[j]).size!==3)throw Error("triple");for(let r of C[j]){pay();if(r<0||r>=n)throw Error("row");post[r]|=bit(j);a|=bit(r)}mask[j]=a}
 for(let j=0;j<m;j++){pay();collision[j]=C[j].reduce((a,r)=>{pay();return a|post[r]},0n)}
 function remember(K,root=false){pay();T.cores++;if(!root&&pop(K)>6)return;if(archive.length>=cacheLimit||keys.has(K))return;keys.add(K);archive.push(K);T.cacheStored++;for(let v=K;v;v&=v-1n){pay();by[idx(v)].push(K)}}
 function cached(X,last){let list=last===null?archive:by[last];for(let K of list){pay();T.cacheTests++;if((K&X)===K){T.cacheHits++;return K}}return null}
 function solve(pins,allowance=1000000,mode="learn"){
  const before=work;cap=Math.min(limit,work+allowance);let start={...T},path=[];
  const result=(status,extra={})=>({status,work:work-before,...Object.fromEntries(Object.keys(T).map(k=>[k,T[k]-start[k]])),...extra});
  try{
   T.rootQueries++;let X=0n,Q=full,A=all;
   for(let j of pins){pay();if(mask[j]&~Q)throw Error("pin overlap");X|=bit(j);Q^=mask[j];A&=~collision[j];path.push(j)}
   let root=X;
   // Actual selected blockers explain unavailable original postings.
   function blockers(r,X,A){let K=0n;for(let v=post[r]&~A;v;v&=v-1n){pay();let b=collision[idx(v)]&X;if(!b)throw Error("unavailable posting without source blocker");K|=b&-b}return K}
   function go(X,Q,A,last){
    pay();T.nodes++;T.maxRank=Math.max(T.maxRank,path.length);
    if(!Q){pay(path.length);return {chosen:path.slice()}}
    if(mode==="learn"){let K=cached(X,last);if(K!==null)return {core:K}}
    let best=0n,r=-1,sz=Infinity;
    for(let v=Q;v;v&=v-1n){pay();let i=idx(v),d=post[i]&A;if(!d){T.dead++;let K=blockers(i,X,A);if(mode==="learn")remember(K);return {core:K}}
     let k=0;for(let w=d;w&&k<sz;w&=w-1n){pay();k++}if(k<sz){best=d;sz=k;r=i}if(sz===1)break
    }
    let K=blockers(r,X,A),opts=[];
    for(let v=best;v;v&=v-1n){pay();let j=idx(v),score=0;for(let r of C[j]){pay();score+=pop(post[r]&A)}opts.push({j,score})}
    opts.sort((a,b)=>a.score-b.score||a.j-b.j);
    for(let {j} of opts){pay();T.branches++;path.push(j);let z=go(X|bit(j),Q^mask[j],A&~collision[j],j);path.pop();if(z.chosen)return z;
     if((z.core&~(X|bit(j)))!==0n)throw Error("child proof scope");
     if(!(z.core&bit(j))){T.backjumps++;return z}K|=z.core&~bit(j)
    }
    if((K&~X)!==0n)throw Error("parent proof scope");if(mode==="learn")remember(K);return {core:K}
   }
   let z=go(X,Q,A,null);
   if(z.chosen){pay(n+z.chosen.length);let rows=new Uint8Array(n),Y=new Set(z.chosen);for(let j of z.chosen)for(let r of C[j]){pay();rows[r]++}if(z.chosen.length*3!==n||!rows.every(x=>x===1)||pins.some(j=>!Y.has(j)))throw Error("original replay");return result("WITNESS",{chosen:z.chosen})}
   if(z.core&~root)throw Error("root proof scope");if(mode==="learn")remember(z.core,true);T.rootRefusals++;
   let core=[];for(let v=z.core;v;v&=v-1n){pay();core.push(idx(v))}return result("CORE",{core})
  }catch(e){if(e===stop){T.rootUnknown++;return result("UNKNOWN")}throw e}finally{cap=limit}
 }
 function release(pins,core,seed,style="geometry"){
  // Every candidate in core is a legal release direction. Geometry
  // measures which release exposes original postings on unpaid rows.
  let X=0n,Q=full;for(let j of pins){pay();X|=bit(j);Q&=~mask[j]}
  let scores=[];for(let j of core){pay();let opened=0,rootSupport=0,unpaid=Q|mask[j],after=X&~bit(j),v=collision[j];
   for(;v;v&=v-1n){pay();let k=idx(v);if(collision[k]&after)continue;if(k===j)continue;opened++;for(let r of C[k]){pay();if(Q&bit(r))rootSupport++}}
   let s=style==="random"?0:5*rootSupport+opened;for(let K of by[j]){pay();if((K&X)===K)s+=2}
   scores.push({j,s,tie:(Math.imul(j+1,2654435761)^seed)>>>0})
  }
  scores.sort((a,b)=>b.s-a.s||a.tie-b.tie);return scores[0].j
 }
 function known(pins){let X=0n;for(let j of pins){pay();X|=bit(j)}let K=cached(X,null);if(K===null)return null;let a=[];for(let v=K;v;v&=v-1n){pay();a.push(idx(v))}return a}
 return {solve,release,known,pay,stats:()=>({...T,work}),get work(){return work},get left(){return limit-work},stop};
}
function campaign(){
 let s=369617,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},T={fixtures:0,subsets:0,queries:0,yes:0,cores:0,empty:0,checkedCoreSubsets:0,capChecks:0,backjumps:0,cacheHits:0};
 for(let t=0;t<350;t++){let n=3*(2+rnd(3)),C=[];for(let i=0;i<4+rnd(10);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
  let H=[];for(let a=0;a<2**C.length;a++){T.subsets++;let Y=C.flatMap((_,j)=>a>>j&1?[j]:[]);if(Y.length===n/3&&new Set(Y.flatMap(j=>C[j])).size===n)H.push(new Set(Y))}
  let J=session(n,C,1e7);for(let k=0;k<4;k++){let pins=[],rows=new Set();if(k)for(let j=0;j<C.length;j++)if(rnd(3)===0&&C[j].every(r=>!rows.has(r))){pins.push(j);for(let r of C[j])rows.add(r)}
   let yes=H.some(Y=>pins.every(j=>Y.has(j))),z=J.solve(pins,1e6);if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("oracle "+JSON.stringify({t,pins,z}));if(z.status==="CORE"){if(z.core.some(j=>!pins.includes(j)))throw Error("pins");for(let Y of H){T.checkedCoreSubsets++;if(z.core.every(j=>Y.has(j)))throw Error("global core false")}T.cores++;T.empty+=Number(!z.core.length)}else T.yes++;T.queries++;T.backjumps+=z.backjumps;T.cacheHits+=z.cacheHits;
   let A=session(n,C,1e7,0),w=A.solve(pins,1e6,"plain"),B=session(n,C,1e7,0);if(B.solve(pins,w.work-1,"plain").status!=="UNKNOWN")throw Error("cap");T.capChecks++
  }T.fixtures++
 }return T
}
function acquire(n,C,carriers,limit=25000000){
 let J=session(n,C,limit),attempts=[],result=null,order=carriers.map((_,i)=>i);
 try{
  for(let i of order){if(J.left<5000)break;let pins=carriers[i].slice(),trail=[],start=J.work,record={i,work:0,trail,remaining:pins};attempts.push(record);
   try{
   while(J.left>5000&&J.work-start<Math.ceil(limit/order.length)){
    let K=J.known(pins),z=K!==null?{status:"CORE",core:K,work:0,known:true}:J.solve(pins,Math.min(350000,J.left),"learn");
    trail.push({pins:pins.length,...z});
    if(z.status==="WITNESS"){result=z.chosen;break}
    if(z.status==="CORE"&&!z.core.length)break;
    if(!pins.length)break;
    let core=z.status==="CORE"?z.core:pins,j=J.release(pins,core,(Math.imul(i+1,369)+trail.length)>>>0,i%3===2?"random":"geometry");pins=pins.filter(x=>x!==j);record.remaining=pins;trail[trail.length-1].released=j;
   }
   }finally{record.work=J.work-start;record.remaining=pins}if(result)break
  }
 }catch(e){if(e!==J.stop)throw e}
 return {status:result?"WITNESS":"UNKNOWN",...J.stats(),attempts,chosen:result}
}
function actual(){let results=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)results.push({seed:o.seed,...acquire(n,C,ret.find(x=>x.seed===o.seed).closure.queue.map(x=>x.P))});return {}});return results}
module.exports={session,campaign,acquire,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:actual()}));
