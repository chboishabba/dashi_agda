'use strict';
// Johl Brown / DASHI, agent-assisted. Shared original forward retention/backward target rows; exact scoped source search.
const G={exports:require('./check_pnp_bidi_partition_synthesis_20261214.js')},ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results;
function bridge(n,C,P,L,cap=10000000,mode="bidi",seed=369){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},T={nodes:0,rows:0,updates:0,locks:0,forced:0,dead:0,memo:0,backwardBranches:0,forwardBranches:0,bypass:0};
 const bit=i=>1n<<BigInt(i),idx=v=>(v&-v).toString(2).length-1,pop=x=>{let k=0;for(;x;x&=x-1n){pay();k++}return k},rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k};
 try{
  if(n%3||P.length!==n/3-1||!Number.isInteger(L)||L<0)throw Error("parameters");
  let owner=new Int32Array(n).fill(-1),pm=[],mask=[],block=[],post=Array(n).fill(0n),ob=Array(P.length).fill(0n),collision=[],pIndex=new Map(P.map((j,i)=>[j,i])),classes=[0n,0n,0n,0n],outside=0n,full=bit(n)-1n,occ=0n;pay(n+C.length+P.length);
  for(let i=0;i<P.length;i++){let m=0n;for(let r of C[P[i]]){pay();if(owner[r]>=0)throw Error("incumbent overlap");owner[r]=i;m|=bit(r)}pm[i]=m;occ|=m}
  for(let j=0;j<C.length;j++){let a=0n,b=0n;if(C[j].length!==3||new Set(C[j]).size!==3)throw Error("triple");for(let r of C[j]){pay();if(r<0||r>=n)throw Error("row");a|=bit(r);if(owner[r]>=0)b|=bit(owner[r]);post[r]|=bit(j)}mask[j]=a;block[j]=b;if(!pIndex.has(j)){outside|=bit(j);classes[pop(b)]|=bit(j);for(let v=b;v;v&=v-1n){pay();ob[idx(v)]|=bit(j)}}}
  for(let j=0;j<C.length;j++){pay();let m=0n;for(let r of C[j]){pay();m|=post[r]}collision[j]=m}
  const H=full^occ,allOwners=bit(P.length)-1n,seen=new Set(),path=[];
  function update(K,E){for(let v=E;v;v&=v-1n){pay(4);T.updates++;let a=ob[idx(v)];K=[(K[0]&~a)|(K[1]&a),(K[1]&~a)|(K[2]&a),(K[2]&~a)|(K[3]&a),K[3]&~a]}return K}
  function replay(chosen){pay(n+chosen.length);let r=new Uint8Array(n),s=new Set(chosen);for(let j of chosen)for(let x of C[j]){pay();r[x]++}if(chosen.length!==n/3||!r.every(x=>x===1)||P.filter(j=>!s.has(j)).length>L)throw Error("bridge original replay");return {chosen,removed:P.filter(j=>!s.has(j)),added:chosen.filter(j=>!pIndex.has(j))}}
  function go(I,R,F,rc,K,A,kept){
   pay();T.nodes++;let prefix=path.length;
   function restore(z){path.length=prefix;return z}
   while(true){
    let Q=F&~I;if(!Q){T.bypass++;let chosen=path.slice();for(let v=allOwners&~(R|kept);v;v&=v-1n){pay();chosen.push(P[idx(v)])}return restore(replay(chosen))}
    let b=L-rc,eligible=K[0];for(let d=1;d<=Math.min(b,3);d++){pay();eligible|=K[d]}eligible&=A;
    let best=0n,sz=Infinity,bestIsForward=false,mandatory=0n,forced=0n,touched=0n;
    if(mode==="bidi"||mode==="global"){
     for(let v=Q;v;v&=v-1n){pay();let dom=post[idx(v)]&eligible;for(let p=dom;p;p&=p-1n){pay();touched|=block[idx(p)]}}
     touched&=~(R|kept);
     for(let v=touched;v;v&=v-1n){pay();let i=idx(v),lock=false;for(let r of C[P[i]]){pay();if(!(post[r]&eligible)){lock=true;break}}if(lock){forced|=bit(P[i]);T.locks++}}
    }
    if(forced){for(let v=forced;v;v&=v-1n){pay();let j=idx(v),i=pIndex.get(j);if(mask[j]&I)throw Error("retained lock conflict");I|=mask[j];kept|=bit(i);A&=~collision[j];path.push(j);T.forced++}continue}
    let rows=mode==="global"||mode==="direct"?full&~I:Q;
    for(let v=rows;v;v&=v-1n){pay();T.rows++;let r=idx(v),d=post[r]&eligible,i=owner[r],forward=i>=0&&!(R&bit(i))&&!(kept&bit(i));
     if(forward)d|=bit(P[i]);if(!d){T.dead++;return restore(null)}
     if(!forward){let j=idx(d);for(let a=block[j]&~R;a;a&=a-1n){pay();let e=a&-a;if((d&~ob[idx(e)])===0n)mandatory|=e}}
     let k=0;for(let a=d;a&&k<sz;a&=a-1n){pay();k++}if(k<sz){best=d;sz=k;bestIsForward=forward}
    }
    let k=pop(mandatory);if(rc+k>L){T.dead++;return restore(null)}
    if(k){R|=mandatory;rc+=k;K=update(K,mandatory);for(let v=mandatory;v;v&=v-1n){pay();F|=pm[idx(v)]}continue}
    const key=I.toString()+":"+R.toString()+":"+kept.toString();if(seen.has(key)){T.memo++;return restore(null)}
    let opts=[];for(let v=best;v;v&=v-1n){pay();let j=idx(v),i=pIndex.get(j),extra=i===undefined?block[j]&~R:0n,k=pop(extra);opts.push({j,i,extra,k,tie:mode==="direct"?rnd(1000000):j})}
    opts.sort((a,b)=>mode==="direct"?a.tie-b.tie:a.k-b.k||a.tie-b.tie);
    if(bestIsForward)T.forwardBranches++;else T.backwardBranches++;
    for(let {j,i,extra,k} of opts){pay();let M=F;for(let v=extra;v;v&=v-1n){pay();M|=pm[idx(v)]}path.push(j);let z=go(I|mask[j],R|extra,M,rc+k,update(K,extra),A&~collision[j],i===undefined?kept:kept|bit(i));path.pop();if(z)return restore(z)}
    seen.add(key);return restore(null)
   }
  }
  let z=go(0n,0n,H,0,classes,outside,0n);return {status:z?"WITNESS":"SCOPED_REFUSED",work,...T,...z}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,...T};throw e}
}
function campaign(){let s=369225,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n},T={fixtures:0,subsets:0,queries:0,caps:0,positive:0,negative:0,locks:0,forwardBranches:0};
 for(let t=0;t<450;t++){let n=3*(2+rnd(4)),P=Array.from({length:n/3-1},(_,i)=>i),C=P.map(i=>[3*i,3*i+1,3*i+2]);for(let i=0;i<3+rnd(10);i++){let a=new Set();while(a.size<3)a.add(rnd(n));let c=[...a].sort((a,b)=>a-b);if(!C.some(x=>x.join()===c.join()))C.push(c)}if(t%4===0)C.push([n-3,n-2,n-1]);
 let best=Infinity;for(let a=0;a<2**C.length;a++){T.subsets++;let Y=C.flatMap((_,j)=>a>>j&1?[j]:[]);if(Y.length===n/3&&new Set(Y.flatMap(j=>C[j])).size===n)best=Math.min(best,P.filter(j=>!Y.includes(j)).length)}
 for(let L=0;L<=P.length;L++)for(let mode of ["bidi","global","direct","backward"]){let z=bridge(n,C,P,L,1e7,mode),yes=best<=L;if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("oracle "+JSON.stringify({t,L,mode,z,best}));if(bridge(n,C,P,L,z.work-1,mode).status!=="UNKNOWN")throw Error("cap");T.queries++;T.caps++;T.positive+=Number(yes);T.negative+=Number(!yes);T.locks+=z.locks;T.forwardBranches+=z.forwardBranches}T.fixtures++
 }return T}
function actual(){let results=[];G.exports.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370){let q=ret.find(x=>x.seed===o.seed).closure.queue;for(let L of [8,10])for(let i=0;i<q.length;i++){let row={seed:o.seed,i,L,modes:{}};for(let m of ["bidi","global","backward"])row.modes[m]=bridge(n,C,q[i].P,L,1000000,m);results.push(row)}}return {}});return results}
module.exports={bridge,campaign,actual};if(require.main===module)console.log(JSON.stringify({tests:campaign(),results:actual()}));
