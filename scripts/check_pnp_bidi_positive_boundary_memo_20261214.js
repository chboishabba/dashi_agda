'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Original positive boundary clause resolution; reuse original mixedSession exact-cover branch order and signed loss transport, separator-component geometry and frontier-resolution proof replay. Classical memoization; no total C1 or native bit clock.
function session(n,C,limit=25000000,opt={}){
 let m=C.length,work=0,cap=limit,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(v,s)=>{if(!v)throw Error(s)},bit=j=>1n<<BigInt(j),idx=v=>v.toString(2).length-1,all=bit(m)-1n,full=bit(n)-1n,post=Array(n).fill(0n),mask=[],conflict=[],proof=[],memo=new Map(),proofIndex=new Map(),boundaryBank=new Map(),rowCache=new Map(),T={queries:0,nodes:0,branches:0,dead:0,backjumps:0,memoHits:0,crossQueryHits:0,learned:0,components:0,componentCalls:0,witnesses:0,cores:0,unknown:0,rootWidth:0,proofReused:0,boundaryChecks:0,boundaryHits:0,boundaryLearned:0,rowChecks:0,rowHits:0,rowCrossQueryHits:0,rowStores:0,rowEvictions:0};
 pay(n+m);for(let j=0;j<m;j++){let a=0n;ck(C[j].length===3&&new Set(C[j]).size===3,"triple");for(let r of C[j]){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");a|=bit(r);post[r]|=bit(j)}mask.push(a)}
 for(let j=0;j<m;j++){pay();conflict[j]=C[j].reduce((v,r)=>{pay();return v|post[r]},0n)}
 function ids(v){let a=[];for(;v;v&=v-1n){pay();a.push(idx(v&-v))}return a}
 function toMask(a){let v=0n;for(let j of a){pay();ck(Number.isInteger(j)&&j>=0&&j<m&&!(v&bit(j)),"original ID");v|=bit(j)}return v}
 function pop(v){let a=0;for(;v;v&=v-1n){pay();a++}return a}
 function rememberBoundary(z,depth){
  if(!opt.global||depth>(opt.learnDepth??4))return;
  pay(1);if(boundaryBank.has(z.id))boundaryBank.delete(z.id);else T.boundaryLearned++;
  boundaryBank.set(z.id,{id:z.id,e:z.e,query:T.queries});
  if(boundaryBank.size>(opt.boundaryLimit??1024))boundaryBank.delete(boundaryBank.keys().next().value);
 }
 function rememberRow(q,z,depth){
  if(!opt.rowMemo)return;
  pay(1);let key=String(q),list=rowCache.get(key)??[];
  // A positive demand from a residual touches only its unpaid rows.
  // Store the proof, not the previous bank or selected history.
  for(let d of list){pay(1+Math.ceil(m/32));if((d.e&~z.e)===0n)return}
  let keep=[];for(let d of list){pay(1+Math.ceil(m/32));if((z.e&~d.e)!==0n)keep.push(d)}
  keep.push({id:z.id,e:z.e,query:T.queries});
  if(keep.length>(opt.rowWidth??3))keep.shift();
  if(rowCache.has(key))rowCache.delete(key);rowCache.set(key,keep);T.rowStores++;
  if(rowCache.size>(opt.rowLimit??100000)){rowCache.delete(rowCache.keys().next().value);T.rowEvictions++}
 }
 function learn(q,a,e,r,children,depth){
  pay(1+children.length);ck(!(e&a),"boundary invariant");let id=proof.length,key=String(e);
  if(opt.compact&&proofIndex.has(key)){id=proofIndex.get(key);T.proofReused++}else{proof.push({id,row:r,children,e:key});T.learned++;if(opt.compact)proofIndex.set(key,id)}
  let z={id,e};rememberBoundary(z,depth);rememberRow(q,z,depth);
  if(opt.memo!==false){let k=q+":"+a;if(memo.size<(opt.cacheLimit??100000))memo.set(k,{id,e,query:T.queries})}return z;
 }
 function solve(pins,bank,allowance=500000){
  let start=work,base={...T};cap=Math.min(limit,work+allowance);
  function out(status,e={}){return {status,work:work-start,...Object.fromEntries(Object.keys(T).map(k=>[k,T[k]-base[k]])),...e}}
  try{
   T.queries++;let B=toMask(bank),X=0n,Q=full,A=B;for(let j of pins){pay();ck(B&bit(j)&&!(mask[j]&~Q),"pin");X|=bit(j);Q^=mask[j];A&=~conflict[j]}
   function split(q,a){
    let left=q,parts=[];while(left){let rows=left&-left,queue=rows,cols=0n;left&=~rows;
     while(queue){let h=queue&-queue;queue^=h;pay();let fresh=post[idx(h)]&a&~cols;cols|=fresh;for(let f=fresh;f;f&=f-1n){pay();let rs=mask[idx(f&-f)]&left;left&=~rs;rows|=rs;queue|=rs}}
     parts.push({q:rows,a:cols});
    }return parts;
   }
   function go(q,a,depth){
    pay();T.nodes++;if(!q)return {chosen:[]};
    let key=q+":"+a,old=opt.memo===false?null:memo.get(key);
    if(old){T.memoHits++;if(old.query!==T.queries)T.crossQueryHits++;return old}
    if(opt.rowMemo){pay(1);let list=rowCache.get(String(q));if(list)for(let d of list){pay(1+Math.ceil(m/32));T.rowChecks++;if(!(d.e&a)){T.rowHits++;if(d.query!==T.queries)T.rowCrossQueryHits++;return d}}}
    let best=0n,r=-1,sz=Infinity;
    for(let v=q;v;v&=v-1n){pay();let i=idx(v&-v),d=post[i]&a;if(!d){T.dead++;return learn(q,a,post[i],i,[],depth)}let k=0;for(let w=d;w&&k<sz;w&=w-1n){pay();k++}if(k<sz){best=d;sz=k;r=i}if(k===1)break}
    if(opt.split&&sz>1&&(depth===0||depth%8===0)){
     let parts=split(q,a);if(parts.length>1){T.components+=parts.length;let chosen=[];parts.sort((a,b)=>pop(a.q)-pop(b.q));for(let p of parts){T.componentCalls++;let z=go(p.q,p.a,depth+1);if(z.e!==undefined){
       if(z.e&a)throw Error("component exterior");return z
      }chosen.push(...z.chosen)}return {chosen}}
    }
    let E=post[r]&~a,children=[],opts=[];
    for(let v=best;v;v&=v-1n){pay();let j=idx(v&-v),score=0;for(let t of C[j]){pay();score+=pop(post[t]&a)}opts.push({j,score})}opts.sort((a,b)=>a.score-b.score||a.j-b.j);
    for(let {j} of opts){pay();T.branches++;let z=go(q^mask[j],a&~conflict[j],depth+1);if(z.chosen)return {chosen:[j,...z.chosen]};
     ck(!(z.e&bit(j)),"chosen edge not in residual demand");
     if(!(z.e&a)){T.backjumps++;if(opt.backjumpMemo)rememberRow(q,z,depth);return z}
     children.push({j,ref:z.id});E|=z.e&~conflict[j]
    }
    return learn(q,a,E,r,children,depth)
   }
   let z=null;
   if(opt.global){
    pay(boundaryBank.size);let candidates=[...boundaryBank.values()].reverse(),available=A|X;
    for(let d of candidates){pay(1+Math.ceil(m/32));T.boundaryChecks++;if(!(d.e&available)){T.boundaryHits++;z=d;break}}
   }
   if(!z)z=go(Q,A,0);
   if(z.e!==undefined)rememberBoundary(z,0);
   if(z.chosen){let Y=pins.concat(z.chosen),a=Array(n).fill(0);pay(n+Y.length);for(let j of Y)for(let r of C[j]){pay();a[r]++}ck(a.every(v=>v===1)&&Y.every(j=>B&bit(j)),"witness");T.witnesses++;return out("WITNESS",{chosen:Y})}
   let plus=0n,minus=0n;for(let j of ids(z.e)){pay();let h=conflict[j]&X;ck(!(X&bit(j)),"root demand outside pins");if(h)plus|=h&-h;else{ck(!(B&bit(j)),"root loss");minus|=bit(j)}}
   let p=ids(plus),q=ids(minus),exterior=ids(z.e);T.cores++;T.rootWidth+=exterior.length;return out("CORE",{plus:p,minus:q,exterior,proofId:z.id})
  }catch(e){if(e===stop){T.unknown++;return out("UNKNOWN")}throw e}finally{cap=limit}
 }
 function verify(){
  let checked=[],p=Array.from({length:n},()=>new Set());for(let j=0;j<m;j++)for(let r of C[j])p[r].add(j);
  for(let a of proof){if(a.id!==checked.length||!p[a.row])return false;let E=new Set(p[a.row]),used=new Set();
   for(let b of a.children){let c=checked[b.ref];if(!c||!E.has(b.j)||!p[a.row].has(b.j)||used.has(b.j)||c.has(b.j))return false;used.add(b.j);E.delete(b.j);for(let j of c)if(!C[j].some(r=>C[b.j].includes(r)))E.add(j)}
   let v=BigInt(a.e),actual=new Set();if(v<0n||(v&~all))return false;for(let j=0;j<m;j++)if(v&bit(j))actual.add(j);if(actual.size!==E.size||[...E].some(j=>!actual.has(j)))return false;checked.push(actual);
  }return true
 }
 return {solve,verify,proof,stats:()=>({...T,work,memo:memo.size,boundaryBank:boundaryBank.size,rowCache:rowCache.size}),get work(){return work},get left(){return limit-work}}
}

function campaign(K){
 let seed=369822,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,subsets:0,witness:0,core:0,proofs:0,globalChecks:0,memoHits:0,crossQueryHits:0,components:0,cap:0},ck=(v,s)=>{if(!v)throw Error(s)};
 for(let t=0;t<300;t++){let n=3*(2+rnd(3)),C=[];for(let j=0;j<6+rnd(9);j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);let m=C.length,Y=[],all=C.map((_,j)=>j);
  for(let x=0;x<2**m;x++){T.subsets++;let y=[],a=Array(n).fill(0);for(let j=0;j<m;j++)if(x>>j&1){y.push(j);for(let r of C[j])a[r]++}if(a.every(v=>v===1))Y.push(y)}
  let ses=K.session(n,C,1e7,{split:true,compact:true,global:true,rowMemo:true,backjumpMemo:true,memo:false});
  for(let i=0;i<5;i++){let B=all.filter(()=>rnd(4)!==0),P=[],rs=new Set();for(let j of B)if(rnd(6)===0&&C[j].every(r=>!rs.has(r))){P.push(j);C[j].forEach(r=>rs.add(r))}let ys=Y.filter(y=>P.every(j=>y.includes(j))&&y.every(j=>B.includes(j))),z=ses.solve(P,B,1e6);T.queries++;ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===!!ys.length,"oracle");
   if(z.status==="CORE"){T.core++;ck(z.plus.every(j=>P.includes(j))&&z.minus.every(j=>!B.includes(j)),"scope");for(let y of Y){ck(z.exterior.some(j=>y.includes(j))&&(!z.plus.every(j=>y.includes(j))||z.minus.some(j=>y.includes(j))),"global boundary");T.globalChecks++}}else T.witness++;
   if(i===0){let q=K.session(n,C,1e7,{split:true,compact:true,global:true,rowMemo:true,backjumpMemo:true,memo:false});ck(q.solve(P,B,z.work-1).status==="UNKNOWN","cap");T.cap++}
  }ck(ses.verify(),"independent boundary proof");T.proofs+=ses.proof.length;for(let k of ["memoHits","crossQueryHits","components"])T[k]+=ses.stats()[k];T.sources++;
 }return T;
}
const S=require('./check_pnp_bidi_signed_original_core_20261214.js');
function verifyCore(n,C,pins,bank,z,proof){
 if(z.status!=="CORE"||!Number.isInteger(z.proofId)||!proof[z.proofId])return false;
 const m=C.length,P=new Set(pins),B=new Set(bank),p=new Set(z.plus),q=new Set(z.minus),E=new Set(z.exterior);
 if(p.size!==z.plus.length||q.size!==z.minus.length||E.size!==z.exterior.length||[...p].some(j=>!P.has(j))||[...q].some(j=>B.has(j)||!Number.isInteger(j)||j<0||j>=m))return false;
 let e=0n;for(let j of E){if(!Number.isInteger(j)||j<0||j>=m)return false;e|=1n<<BigInt(j);if(!q.has(j)&&![...p].some(h=>h!==j&&C[h].some(r=>C[j].includes(r))))return false}
 return e===BigInt(proof[z.proofId].e)
}

function exportRoots(proof,results){
 let used=new Set(),stack=results.filter(z=>z.status==="CORE").map(z=>z.proofId);
 while(stack.length){let i=stack.pop();if(used.has(i))continue;used.add(i);for(let b of proof[i].children)stack.push(b.ref)}
 let order=[...used].sort((a,b)=>a-b),remap=new Map(order.map((j,i)=>[j,i]));
 return {nodes:order.map((j,i)=>{let a=proof[j];return {id:i,row:a.row,children:a.children.map(b=>({j:b.j,ref:remap.get(b.ref)})),e:a.e}}),roots:results.filter(z=>z.status==="CORE").map(z=>({index:z.index,plus:z.plus,minus:z.minus,exterior:z.exterior,proofId:remap.get(z.proofId)}))}
}

function verifyExport(n,C,pack,states){
 const post=Array.from({length:n},()=>new Set()),D=[],m=C.length;for(let j=0;j<m;j++)for(let r of C[j])post[r].add(j);
 for(let a of pack.nodes){if(a.id!==D.length||!post[a.row])return false;let E=new Set(post[a.row]),used=new Set();
  for(let b of a.children){let d=D[b.ref];if(!d||!post[a.row].has(b.j)||!E.has(b.j)||used.has(b.j)||d.has(b.j))return false;used.add(b.j);E.delete(b.j);for(let j of d)if(!C[j].some(r=>C[b.j].includes(r)))E.add(j)}
  let e=0n;for(let j of E)e|=1n<<BigInt(j);if(e!==BigInt(a.e))return false;D.push(E)
 }
 return pack.roots.every(z=>{let st=states.find(a=>a.index===z.index);return st&&verifyCore(n,C,st.pins,st.bank,{...z,status:"CORE"},pack.nodes)})
}
function compactRoots(pack){
 return {format:"row-branch-positive-v1",nodes:pack.nodes.map(a=>[a.row,...a.children.flatMap(b=>[b.j,b.ref])]),roots:pack.roots};
}

function verifyCompact(n,C,pack,states){
 if(pack.format!=="row-branch-positive-v1")return false;
 const post=Array.from({length:n},()=>new Set()),D=[],m=C.length;for(let j=0;j<m;j++)for(let r of C[j])post[r].add(j);
 for(let a of pack.nodes){if(!Array.isArray(a)||a.length%2!==1||!post[a[0]])return false;let E=new Set(post[a[0]]),used=new Set();
  for(let i=1;i<a.length;i+=2){let j=a[i],ref=a[i+1],d=D[ref];if(!d||!post[a[0]].has(j)||!E.has(j)||used.has(j)||d.has(j))return false;used.add(j);E.delete(j);for(let h of d)if(!C[h].some(r=>C[j].includes(r)))E.add(h)}
  D.push(E)
 }
 return pack.roots.every(z=>{let st=states.find(a=>a.index===z.index),E=D[z.proofId];if(!st||!E||E.size!==z.exterior.length||z.exterior.some(j=>!E.has(j)))return false;let P=new Set(st.pins),B=new Set(st.bank);return z.plus.every(j=>P.has(j))&&z.minus.every(j=>!B.has(j)&&Number.isInteger(j)&&j>=0&&j<m)&&z.exterior.every(j=>z.minus.includes(j)||z.plus.some(h=>h!==j&&C[h].some(r=>C[j].includes(r))))})
}
function actualReplay(sources,ret,prior,K,limit=25000000,queryCap=500000,modes=["row","row_global"]){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"fingerprint");let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),initial=[...new Set(carriers.flat())],states=[],index=0;
  for(let a of prior.find(x=>x.seed===seed).attempts){let P=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.push({index,pins:P.slice(),bank:[...B]});for(let x of h.actions){if(x.kind==="release")P=P.filter(j=>j!==x.j);else B.add(x.j)}index++}}
  let arms=[];
  for(let mode of modes){
   let ses=mode==="original"?S.mixedSession(n,C,limit):K.session(n,C,limit,{memo:mode!=="positive"&&!mode.startsWith("row"),split:mode==="split",compact:mode==="compact"||mode==="global"||mode.startsWith("row"),global:mode==="global"||mode==="row_global",rowMemo:mode.startsWith("row"),backjumpMemo:mode.startsWith("row")}),T={mode,queries:0,core:0,witness:0,unknown:0,details:[]};
   for(let st of states){let z=ses.solve(st.pins,st.bank,Math.min(queryCap,ses.left));T.queries++;T[z.status.toLowerCase()]++;
    if(z.status==="CORE"){ck(z.plus.every(j=>st.pins.includes(j))&&z.minus.every(j=>!st.bank.includes(j)),"scope");if(z.exterior)ck(verifyCore(n,C,st.pins,st.bank,z,ses.proof),"independent signed boundary transport")}
    if(z.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&st.pins.every(j=>z.chosen.includes(j))&&z.chosen.every(j=>st.bank.includes(j)),"original witness")}
    T.details.push({index:st.index,...z})
   }if(mode!=="original"){ck(ses.verify(),"actual named boundary proof");T.proofVerified=true;T.proofRecords=ses.proof.length;if(mode.startsWith("row")){let pack=exportRoots(ses.proof,T.details);ck(verifyExport(n,C,pack,states),"independent exported root proof");T.rootProof=compactRoots(pack);ck(verifyCompact(n,C,T.rootProof,states),"compact independent replay");T.rootProofRecords=pack.nodes.length}}
   T.stats=ses.stats();arms.push(T)
  }results.push({seed,fingerprint:hash,arms})
 }return results
}
function actual(){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,{session})}
module.exports={session,campaign,actualReplay,actual,verifyCore,exportRoots,verifyExport,compactRoots,verifyCompact};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({session})));
