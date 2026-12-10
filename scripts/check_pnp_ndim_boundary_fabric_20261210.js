// §150: arbitrary-dimensional original boundary contraction.
// Exact weighted frontier on original incidence; no general SAT guarantee.
// Classical frontier/bucket DP; reuse §146 exact component target principle.
"use strict";
const ck=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i);
function fold(rows,cols,J,cap=1000000){
 let work=0,peak=1,merges=0,edges=0,states=0,settled=0;
 const pay=(n=1)=>{if(work+n>cap)throw "budget";work+=n};
 const out=(status,extra={})=>({status,work,peak,merges,edges,states,settled,...extra});
 try{
  ck(Number.isInteger(rows)&&rows>=0&&new Set(J).size===J.length&&J.every(j=>j>=0&&j<rows),"row scope");
  const all=(1n<<BigInt(rows))-1n,owner=J.map(()=>[]),M=[],sing=new Map(),rest=[];
  for(let v=0;v<cols.length;v++){
   pay();const u=cols[v];ck(u>0n&&!(u&~all),"original support");
   let i=J.findIndex(j=>{pay();return !!(u&bit(j))});
   if(i<0)M.push(v);else owner[i].push(v)
  }
  // Only singleton suffix supports with NO nonsingleton suffix neighbour
  // may be consumed independently. Others stay on the original receiver.
  let multi=0n;
  for(const v of M){pay();const u=cols[v];if(u&(u-1n))multi|=u}
  for(const v of M){pay();const u=cols[v];if(!(u&(u-1n))&&!(u&multi)){
   const old=sing.get(u);if(old)old.n++;else sing.set(u,{v,n:1})
  }else rest.push(v)}
  let suffix=0n;for(const v of rest){pay();suffix|=cols[v]}
  const live=Array(J.length+1).fill(0n);live[J.length]=suffix;
  for(let i=J.length-1;i>=0;i--){pay();let u=live[i+1]|bit(J[i]);for(const v of owner[i]){pay();u|=cols[v]}live[i]=u}
  // Singletons may be on rows with no Q incidence; settle them at ingress.
  function close(mask,ret,z){
   let {count,w}=z;
   for(let t=ret;t;){pay();const b=t&-t;t^=b;
    if(mask&b)continue;const g=sing.get(b);if(!g)return null;
    pay();count*=BigInt(g.n);w|=bit(g.v);settled++;
   }
   return {count,w}
  }
  const first=close(0n,all&~live[0],{count:1n,w:0n});
  if(!first)return out("EMPTY",{count:"0"});
  let D=new Map([[0n,first]]);
  for(let i=0;i<J.length;i++){
   const next=new Map(),ret=live[i]&~live[i+1],j=bit(J[i]);
   for(const [mask,z] of D){
    pay();states++;const opts=mask&j?[-1]:owner[i];
    for(const v of opts){
     pay();const u=v<0?0n:cols[v];if(mask&u)continue;
     edges++;const covered=mask|u,k=covered&live[i+1],a=close(covered,ret,{count:z.count,w:z.w|(v<0?0n:bit(v))});
     if(!a)continue;const old=next.get(k);
     if(old){pay();old.count+=a.count;merges++}else next.set(k,a)
    }
   }
   D=next;peak=Math.max(peak,D.size);
  }
  // Residual generic exact enumeration with paid recursion; independent
  // full-original witness replay. No empty authority on budget refusal.
  let total=0n,witness=0n;
  function residual(i,covered,w){
   pay();if(i===rest.length)return covered===suffix?{count:1n,w}:{count:0n,w:0n};
   const v=rest[i],u=cols[v];let z=residual(i+1,covered,w);
   if(!(covered&u)){let b=residual(i+1,covered|u,w|bit(v));if(!z.count)z.w=b.w;z.count+=b.count}
   return z
  }
  for(const [mask,z] of D){pay();const a=residual(0,mask,z.w);if(a.count){if(!total)witness=a.w;total+=z.count*a.count}}
  if(total){let seen=0n;for(let v=0;v<cols.length;v++){pay();if(witness&bit(v)){ck(!(seen&cols[v]),"original overlap");seen|=cols[v]}}ck(seen===all,"original coverage")}
  return out(total?"WITNESS":"EMPTY",{count:String(total),witness:String(witness)})
 }catch(e){if(e==="budget")return out("UNKNOWN");throw e}
}
function brute(rows,cols){
 let count=0n,all=(1n<<BigInt(rows))-1n;
 function visit(i,mask){if(i===cols.length){if(mask===all)count++;return}visit(i+1,mask);if(!(mask&cols[i]))visit(i+1,mask|cols[i])}
 visit(0,0n);return count
}
// Original exact-cover incidence realizes a chain of XOR gates. Each
// original gate row chooses (incoming, bit, outgoing). Internal edge
// row is covered exactly once iff adjacent outgoing/incoming agree.
function parity(n,p,mark=0,duplicates=1){
 const cols=[],J=Array.from({length:n},(_,i)=>i);
 const edge=i=>bit(n+i),tag=i=>bit(2*n-1+i);
 for(let i=0;i<n;i++)for(let u=0;u<2;u++)for(let x=0;x<2;x++){
  const v=u^x;if(i===0&&u!==0||i===n-1&&v!==p)continue;
  let mask=bit(i);if(i>0&&!u)mask|=edge(i-1);if(i<n-1&&v)mask|=edge(i);
  if(i<mark&&x)mask|=tag(i);
  cols.push(mask)
 }
 for(let i=0;i<mark;i++)for(let j=0;j<duplicates;j++)cols.push(tag(i));
 return {rows:2*n-1+mark,cols,J}
}
// F3 charge / circulation-style compatibility, realized as original
// integer one-cover rows, not modular relaxation. For edge i there are
// THREE rows: departure owns {v}, arrival owns complement of {u}.
// They partition the edge precisely when u=v. Each stage owns one
// original gate row; x is the independent trit, v=(u+x) mod 3.
function ternary(n,p,mark=0,duplicates=1){
 const cols=[],J=Array.from({length:n},(_,i)=>i),base=n+3*(n-1);
 const edge=(i,c)=>bit(n+3*i+c),tag=i=>bit(base+i);
 for(let i=0;i<n;i++)for(let u=0;u<3;u++)for(let x=0;x<3;x++){
  const v=(u+x)%3;if(i===0&&u!==0||i===n-1&&v!==p)continue;
  let mask=bit(i);
  if(i>0)for(let c=0;c<3;c++)if(c!==u)mask|=edge(i-1,c);
  if(i<n-1)mask|=edge(i,v);
  if(i<mark&&x!==0)mask|=tag(i);
  cols.push(mask)
 }
 for(let i=0;i<mark;i++)for(let j=0;j<duplicates;j++)cols.push(tag(i));
 return {rows:base+mark,cols,J}
}
function ternaryCampaign(){
 let rows=[],weighted=[],brutes=0,marginals=0;
 for(let n of [1,2,3,6,9,27,81,243])for(let p=0;p<3;p++){
  for(let d of [1,2]){
   const a=ternary(n,p,n,d),z=fold(a.rows,a.cols,a.J,20000000);
   const expected=d===1?3n**BigInt(n-1):(4n**BigInt(n)+(p===0?2n:-1n))/3n;
   ck(z.status==="WITNESS"&&BigInt(z.count)===expected,"F3 original count");
   ck(z.peak<=3,"F3 frontier width");
   if(n<=3){ck(brute(a.rows,a.cols)===expected,"F3 independent original subsets");brutes++}
   (d===1?rows:weighted).push({n,p,...z})
  }
 }
 for(let n=1;n<=6;n++)for(let mask=0;mask<(1<<n)-1;mask++){
  let P=[new Map(),new Map(),new Map()];
  for(let a=0;a<3**n;a++){
   let x=a,k=0,p=0;for(let j=0;j<n;j++){let t=x%3;x=Math.floor(x/3);p=(p+t)%3;if(mask>>j&1)k+=t*3**j}
   let M=P[p];M.set(k,(M.get(k)||0)+1)
  }
  ck(P.every(M=>M.size===P[0].size&&[...M].every(([k,v])=>P[0].get(k)===v)),"F3 proper marginal");marginals++
 }
 return {rows,weighted,brutes,marginals}
}
function campaign(){
 let seed=150,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let checks=0,positive=0,empty=0,refused=0;
 for(let t=0;t<600;t++){
  const rows=1+rnd(7),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1)));
  const J=Array.from({length:rows},(_,i)=>i).filter(()=>rnd(2));
  for(let i=J.length-1;i>0;i--){const j=rnd(i+1);[J[i],J[j]]=[J[j],J[i]]}
  const e=brute(rows,cols),z=fold(rows,cols,J);
  ck(z.status!=="UNKNOWN"&&BigInt(z.count)===e,"random original exact count");checks++;if(e)positive++;else empty++;
  const tiny=fold(rows,cols,J,rnd(12));if(tiny.status==="UNKNOWN")refused++;else ck(BigInt(tiny.count)===e,"budget result")
 }
 let rows=[],marginals=0;
 for(let n of [3,6,9,12,27,81,243]){
  for(let p of [0,1]){
   const a=parity(n,p,n,1),z=fold(a.rows,a.cols,a.J,20000000);
   ck(z.status==="WITNESS"&&BigInt(z.count)===1n<<BigInt(n-1),"parity count");
   ck(z.peak<=2,"frontier parity width");
   rows.push({n,p,...z})
  }
 }
 // With two parallel suffix singleton IDs, each zero marked bit carries
 // multiplicity 2, each one carries multiplicity 1. The original count is
 // (3^n + (-1)^p)/2, not product of independent parity marginals.
 let weighted=[];
 for(let n of [3,6,9,27,81])for(let p of [0,1]){
  const a=parity(n,p,n,2),z=fold(a.rows,a.cols,a.J,20000000);
  ck(z.status==="WITNESS"&&BigInt(z.count)===(3n**BigInt(n)+(p?-1n:1n))/2n,"weighted parity");
  weighted.push({n,p,...z})
 }
 // Exhaust every proper marginal on small parity cubes; equality of
 // marginal counts cannot authorize merging the global orientation.
 for(let n=1;n<=9;n++)for(let mask=0;mask<(1<<n)-1;mask++){
  let E=new Map(),O=new Map();
  for(let x=0;x<1<<n;x++){let p=0;for(let j=0;j<n;j++)p^=x>>j&1;let M=p?O:E,k=x&mask;M.set(k,(M.get(k)||0)+1)}
  ck(E.size===O.size&&[...E].every(([k,v])=>O.get(k)===v),"proper marginal");marginals++
 }
 return {checks,positive,empty,refused,marginals,rows,weighted}
}

// §151: whole original carrier, discovered ownership, no planted J.
// Retire at last future incidence. A positive result includes original
// column IDs and exact multiplicity (or Boolean existence in first mode).
function liveFold(rows,cols,cap=1000000,options={}){
 const W=1+Math.ceil((rows+cols.length)/32),limit=options.maxStates??4096;
 let work=0,peak=1,states=0,edges=0,merges=0,retired=0,groups=[],discovery=0;
 const pay=(n=1)=>{if(work+n>cap)throw "budget";work+=n};
 const result=(status,extra={})=>({status,work,peak,states,edges,merges,retired,groups:groups.length,discovery,...extra});
 try{
  ck(Number.isSafeInteger(rows)&&rows>=0&&Number.isSafeInteger(limit)&&limit>=1,"live admission");
  pay(W*(rows+cols.length+1));
  const all=(1n<<BigInt(rows))-1n,post=Array.from({length:rows},()=>[]),ids=new Map(),rsets=[];
  for(let j=0;j<rows;j++)ids.set(bit(j),j);
  let union=0n;
  for(let v=0;v<cols.length;v++){
   const u=cols[v];pay(W);ck(u>0n&&!(u&~all),"source support");
   let rr=[];for(let t=u;t;){pay(W);let b=t&-t;t^=b;let j=ids.get(b);post[j].push(v);rr.push(j)}
   rsets.push(rr);union|=u;
  }
  if(union!==all)return result("EMPTY",{count:"0"});
  const owned=new Uint8Array(cols.length),degree=post.map(x=>x.length);
  let future=all,touched=0n,left=cols.length;
  const candidates=j=>{let vs=[];for(const v of post[j]){pay();if(!owned[v])vs.push(v)}return vs};
  function assess(j,vs){
   let changes=new Map(),add=0n;
   for(const v of vs){pay(W);add|=cols[v];for(const r of rsets[v]){pay();changes.set(r,(changes.get(r)??0)+1)}}
   let f=future;for(const [r,d] of changes){pay(W);if(degree[r]===d)f&=~bit(r)}
   let cross=(touched|add)&f,z=0;for(let p=cross;p;){pay(W);p&=p-1n;z++}
   return {j,vs,changes,add,f,z}
  }
  let cursor=0;
  while(left){
   let best=null;
   if(options.order==="greedy"){
    for(let j=0;j<rows;j++){pay();if(!degree[j])continue;const t=assess(j,candidates(j));
     if(!best||t.z<best.z||t.z===best.z&&t.vs.length>best.vs.length)best=t}
   }else{
    while(cursor<rows&&!degree[cursor]){pay();cursor++}
    ck(cursor<rows,"ownership");best=assess(cursor,candidates(cursor));cursor++;
   }
   ck(best?.vs.length,"owner group");const before=future;
   for(const v of best.vs){pay();ck(!owned[v],"duplicate ownership");owned[v]=1;left--}
   for(const [j,d] of best.changes){pay();degree[j]-=d}
   future=best.f;touched|=best.add;
   groups.push({j:best.j,vs:best.vs,ret:before&~future,keep:future});
  }
  discovery=work;let D=new Map([[0n,{count:1n,w:0n}]]);
  for(const g of groups){
   const next=new Map(),p=bit(g.j);
   for(const [mask,z] of D){pay(W);states++;
    for(const v of (mask&p?[-1]:g.vs)){
     pay(W);let u=v<0?0n:cols[v];if(mask&u)continue;
     let covered=mask|u;if(g.ret&~covered)continue;
     edges++;let key=covered&g.keep,old=next.get(key);
     if(old){pay(W+Math.ceil((old.count.toString(2).length+z.count.toString(2).length)/32));if(!options.first)old.count+=z.count;merges++}
     else {if(next.size>=limit)throw "states";pay(W);next.set(key,{count:z.count,w:z.w|(v<0?0n:bit(v))})}
    }
   }
   for(let t=g.ret;t;){pay(W);t&=t-1n;retired++}
   D=next;peak=Math.max(peak,D.size);if(!D.size)return result("EMPTY",{count:"0"})
  }
  const z=D.get(0n);ck(D.size===1&&z&&retired===rows,"terminal frontier");
  let seen=0n;for(let v=0;v<cols.length;v++){pay(W);if(z.w&bit(v)){ck(!(seen&cols[v]),"original overlap");seen|=cols[v]}}
  ck(seen===all,"original coverage");
  return result("WITNESS",{count:String(z.count),witness:String(z.w)})
 }catch(e){if(e==="budget"||e==="states")return result("UNKNOWN",{reason:e});throw e}
}
// A ladder of d interacting channels. Each stage has d gate rows.
// A gate passes its trit x and its outgoing charge to the next channel;
// the next channel's update depends on both and on its own old charge.
// All interfaces are THREE original integer incidence rows.
function coupled(n,d,target,weight=1){
 const gate=n*d,cols=[],J=Array.from({length:gate},(_,i)=>i);let rows=gate;
 const links=new Map();
 function link(i,j,type){const key=i+":"+j+":"+type;if(!links.has(key)){links.set(key,rows);rows+=3}return links.get(key)}
 // Stable original ordering: allocate all interface IDs before columns.
 for(let i=0;i<n;i++)for(let j=0;j<d;j++){
  if(i<n-1)link(i,j,"time");
  if(j<d-1){link(i,j,"x");link(i,j,"charge")}
 }
 function send(mask,i,j,t,v){return mask|bit(link(i,j,t)+v)}
 function recv(mask,i,j,t,v){for(let c=0;c<3;c++)if(c!==v)mask|=bit(link(i,j,t)+c);return mask}
 for(let i=0;i<n;i++)for(let j=0;j<d;j++)for(let u=0;u<3;u++)for(let x=0;x<3;x++)for(let y=0;y<(j?3:1);y++){
  let v=j?(u+x*y+Number(u===x))%3:(u+x)%3;
  if(i===0&&u!==0||i===n-1&&target[j]!==v)continue;
  let mask=bit(i*d+j);
  if(i>0)mask=recv(mask,i-1,j,"time",u);
  if(i<n-1)mask=send(mask,i,j,"time",v);
  if(j>0){mask=recv(mask,i,j-1,"x",x);mask=recv(mask,i,j-1,"charge",y)}
  if(j<d-1){mask=send(mask,i,j,"x",x);mask=send(mask,i,j,"charge",v)}
  for(let k=0;k<(j===0&&x===0?weight:1);k++)cols.push(mask)
 }
 return {rows,cols,J}
}
function coupledOracle(n,d,weight=1){
 let D=new Map([[Array(d).fill(0).join(""),1n]]);
 for(let i=0;i<n;i++){let E=new Map();for(const [key,count] of D)for(let x=0;x<3;x++){
  const u=key.split("").map(Number),v=[];for(let j=0;j<d;j++)v[j]=j?(u[j]+x*v[j-1]+Number(u[j]===x))%3:(u[j]+x)%3;
  let k=v.join("");E.set(k,(E.get(k)??0n)+count*BigInt(x===0?weight:1))
 }D=E}return D
}
function liveCampaign(){
 let seed=151,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},checks=0,refused=0;
 for(let t=0;t<500;t++){
  const rows=1+rnd(8),cols=Array.from({length:1+rnd(11)},()=>BigInt(1+rnd((1<<rows)-1))),e=brute(rows,cols);
  for(const order of ["natural","greedy"]){let z=liveFold(rows,cols,1000000,{order});ck(z.status!=="UNKNOWN"&&BigInt(z.count)===e,"live count");checks++;
   z=liveFold(rows,cols,rnd(30),{order});if(z.status==="UNKNOWN")refused++;else ck(BigInt(z.count)===e,"live budget")
  }
 }
 let tests=[],coupledChecks=0;
 for(let d of [1,2,3])for(let n of [3,6,9,27])for(let weight of [1,2]){
  const D=coupledOracle(n,d,weight);let target=[...D.keys()].sort()[0].split("").map(Number);
  const a=coupled(n,d,target,weight),z=liveFold(a.rows,a.cols,30000000,{order:"natural",maxStates:8192});
  ck(z.status==="WITNESS"&&BigInt(z.count)===D.get(target.join("")),"coupled exact count");coupledChecks++;
  let neg=null;for(let i=0;i<3**d;i++){let k=i.toString(3).padStart(d,"0");if(!D.has(k)){neg=k;break}}
  if(neg){const a=coupled(n,d,neg.split("").map(Number),weight),z=liveFold(a.rows,a.cols,30000000);ck(z.status==="EMPTY","coupled empty");coupledChecks++}
  tests.push({n,d,weight,target,rows:a.rows,columns:a.cols.length,...z})
 }
 return {checks,refused,coupledChecks,tests}
}
// Exact reachable-state partition by ALL future finite terminal tests.
// Refinement never merges old classes, and stabilizes at the deterministic
// continuation equivalence for this fixed stream model. No claim about
// arbitrary SAT machines, which need not use this state representation.
function continuationPartition(d){
 const start="0".repeat(d),states=[start],index=new Map([[start,0]]),edges=[];
 for(const key of states){let row=[];const u=key.split("").map(Number);
  for(let x=0;x<3;x++){let v=[];for(let j=0;j<d;j++)v.push(j?(u[j]+x*v[j-1]+Number(u[j]===x))%3:(u[j]+x)%3);
   let k=v.join("");if(!index.has(k)){index.set(k,states.length);states.push(k)}row.push(index.get(k))}
  edges.push(row)
 }
 let cls=states.map((_,i)=>Number(i===0)),sizes=[new Set(cls).size];
 for(;;){const keys=new Map(),next=edges.map((es,i)=>{let k=[cls[i],...es.map(j=>cls[j])].join(":");if(!keys.has(k))keys.set(k,keys.size);return keys.get(k)});
  sizes.push(keys.size);if(keys.size===sizes.at(-2))break;cls=next
 }
 return {d,ambient:3**d,reachable:states.length,classes:sizes.at(-1),maxDistinguishingLength:sizes.length-2,sizes}
}
function continuationCampaign(){
 const expected=[3,8,20,46,96,192,370,686,1267,7043,35238],dims=[1,2,3,4,5,6,7,8,9,12,15],rows=dims.map(continuationPartition);
 for(let i=0;i<rows.length;i++)ck(rows[i].reachable===expected[i]&&rows[i].classes===expected[i],"exact continuation partition");
 return rows
}
module.exports={fold,parity,ternary,campaign,ternaryCampaign,liveFold,coupled,coupledOracle,liveCampaign,continuationPartition,continuationCampaign};
if(require.main===module)console.log(JSON.stringify({binary:campaign(),ternary:ternaryCampaign(),live:liveCampaign(),continuation:continuationCampaign()},null,2));
