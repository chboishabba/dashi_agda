'use strict';
// Exact original released-row demand closure on a fixed rank-(n/3-1) packing. Scoped radius only.
function gain(n,C,P,L,cap=2000000,mandatory=false){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},nodes=0,checks=0,pruned=0;const bit=i=>1n<<BigInt(i),pop=x=>{let n=0;for(;x;x&=x-1n){pay();n++}return n};
 try{let owner=new Int32Array(n).fill(-1),inP=new Set(P),mask=[],blocks=[],post=Array.from({length:n},()=>[]),holes=[],occupied=0n;pay(n+C.length+P.length);
 for(let i=0;i<P.length;i++)for(let r of C[P[i]]){pay();if(owner[r]>=0)throw Error("incumbent");owner[r]=i;occupied|=bit(r)}
 for(let r=0;r<n;r++){pay();if(owner[r]<0)holes.push(r)}if(holes.length!==3)throw Error("rank");
 for(let j=0;j<C.length;j++){let a=0n,b=0n;for(let r of C[j]){pay();a|=bit(r);if(owner[r]>=0)b|=bit(owner[r]);if(!inP.has(j))post[r].push(j)}mask[j]=a;blocks[j]=b}
 // Search from an actual uncovered row. Every released block introduces its other unpaid rows.
 let H=holes.reduce((a,r)=>a|bit(r),0n),released=P.map(j=>mask[j]),seen=new Set();
 function visit(D,B,covered,need,k){
  pay();nodes++;if(!need){let chosen=P.filter((_,i)=>!(B&bit(i))).concat(D);pay(P.length);if(chosen.length!==n/3||new Set(chosen.flatMap(j=>C[j])).size!==n)throw Error("replay");return chosen}
  if(D.length>=L+1){pruned++;return null}
  let key=B.toString(16)+":"+covered.toString(16);pay();if(seen.has(key))return null;seen.add(key);
  let best=null,must=0n;for(let v=need;v;v&=v-1n){pay();let row=(v&-v).toString(2).length-1,opts=[];for(let j of post[row]){pay();checks++;if(covered&mask[j])continue;let extra=blocks[j]&~B,k2=k+pop(extra);if(k2>L)continue;opts.push({j,extra,k2})}if(!opts.length){pruned++;return null}if(mandatory){let common=opts[0].extra;for(let q of opts){pay();common&=q.extra}must|=common;if(k+pop(must)>L){pruned++;return null}}if(!best||opts.length<best.length)best=opts;if(!mandatory&&best.length===1)break}
  for(let {j,extra,k2} of best){let rows=0n;for(let v=extra;v;v&=v-1n){pay();rows|=released[(v&-v).toString(2).length-1]}let c=covered|mask[j],z=visit(D.concat(j),B|extra,c,(need|rows)&~c,k2);if(z)return z}return null
 }
 let chosen=visit([],0n,0n,H,0);return {status:chosen?"WITNESS":"SCOPED_REFUSED",chosen,work,nodes,checks,pruned}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,nodes,checks,pruned};throw e}
}
module.exports={gain};
