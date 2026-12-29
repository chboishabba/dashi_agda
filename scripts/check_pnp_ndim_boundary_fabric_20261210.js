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

// Original frontier relation as a reduced zero-suppressed decision diagram.
// Each node (r,lo,hi) represents a family of paid-row sets. Equal diagram
// roots are exact equal families in this fixed original row order. This is
// a consumer-relative symbolic representation, not a global isomorphism
// claim or a universally small representation.
function symbolicPayment(rows,cols,groups,rsets,pay,options={}){
 const W=1+Math.ceil((rows+cols.length)/32),all=(1n<<BigInt(rows))-1n;
 const limit=options.diagramNodes??32768;ck(Number.isSafeInteger(limit)&&limit>=2,"diagram node cap");
 let nodes=[null,null],unique=new Map(),memo=new Map(),hits=0,transitions=0,peakRoots=0;
 const order=options.diagramOrder??"reverse-retire",ordinal=[],rank=Array(rows);
 ck(["natural","retire","reverse-retire"].includes(order),"diagram row order");
 if(order==="natural"){for(let r=0;r<rows;r++){pay();ordinal.push(r)}}else{
  for(const g of groups)for(let t=g.ret;t;){pay(W);let b=t&-t;t^=b;ordinal.push(b.toString(2).length-1)}
  if(order==="reverse-retire"){pay(ordinal.length);ordinal.reverse()}
 }
 ck(ordinal.length===rows,"diagram retirement order");for(let i=0;i<rows;i++){pay();rank[ordinal[i]]=i}
 const v=i=>i<2?rows:nodes[i][0];
 function make(r,a,b){pay();if(b===0)return a;ck(v(a)>r&&v(b)>r,"diagram order");let k=r+":"+a+":"+b,old=unique.get(k);
  if(old!==undefined){hits++;return old}if(nodes.length>=limit)throw "states";let i=nodes.length;nodes.push([r,a,b]);unique.set(k,i);return i}
 function cached(k,fn){pay();if(memo.has(k)){hits++;return memo.get(k)}let z=fn();if(memo.size<4*limit){pay();memo.set(k,z)}return z}
 function join(a,b){pay();if(!a||a===b)return b;if(!b)return a;if(a>b)[a,b]=[b,a];
  return cached("u:"+a+":"+b,()=>{let r=v(a),s=v(b);
   if(r<s){let [,x,y]=nodes[a];return make(r,join(x,b),y)}
   if(s<r){let [,x,y]=nodes[b];return make(s,join(a,x),y)}
   ck(r<rows,"diagram terminal union");return make(r,join(nodes[a][1],nodes[b][1]),join(nodes[a][2],nodes[b][2]))})
 }
 // Add one original payment if and only if absent (disjoint union).
 function add(a,r){pay();if(!a)return 0;return cached("a:"+a+":"+r,()=>{let s=v(a);if(s>r)return make(r,0,a);let [,x,y]=nodes[a];if(s===r)return make(r,0,x);return make(s,add(x,r),add(y,r))})}
 // Retire a private row only if it is paid; forget its bit afterwards.
 function retire(a,r){pay();if(!a)return 0;return cached("r:"+a+":"+r,()=>{let s=v(a);if(s>r)return 0;let [,x,y]=nodes[a];if(s===r)return y;return make(s,retire(x,r),retire(y,r))})}
 function member(a,mask){while(a>=2){pay(W);let [r,x,y]=nodes[a],b=1n<<BigInt(ordinal[r]);if(mask&b){mask^=b;a=y}else a=x}pay(W);return a===1&&mask===0n}
 const context=options.symbolicContext??null;
 let D=null,E=null,IB=all,EB=0n,B=BigInt(options.symbolicProfile?.boundary??0),target=options.symbolicProfile?.target??-1;
 if(context){
  target=context.target??-1;
  if(context.interior){D=new Set(context.interior);pay(context.interior.length)}else{
   D=new Set();for(let j=0;j<Math.ceil(groups.length/2);j++)for(let i of groups[j].vs){pay();D.add(i)}
  }
  E=new Set();pay(D.size+cols.length);
  ck(D.size>0&&D.size<cols.length&&(target===-1||D.has(target)),"symbolic context partition");
  let inside=0n,outside=0n;for(let i=0;i<cols.length;i++){pay(W);if(D.has(i))inside|=cols[i];else{E.add(i);outside|=cols[i]}}
  ck([...D].every(i=>Number.isInteger(i)&&i>=0&&i<cols.length),"symbolic context ids");
  B=inside&outside;IB=inside&~B;EB=outside&~B;
 }else IB=all&~B;
 ck(!(B&~all)&&Number.isInteger(target)&&target>=-1&&target<cols.length,"symbolic boundary admission");
 function intersect(a,b){pay();if(!a||!b)return 0;if(a===b)return a;if(a>b)[a,b]=[b,a];
  return cached("i:"+a+":"+b,()=>{let r=v(a),s=v(b);if(r<s)return intersect(nodes[a][1],b);if(s<r)return intersect(a,nodes[b][1]);return make(r,intersect(nodes[a][1],nodes[b][1]),intersect(nodes[a][2],nodes[b][2]))})
 }
 // Complement the actual boundary payment, not the Boolean truth of the
 // entire family. Toggle exactly the original shared row coordinates.
 function toggle(a,r){pay();if(!a)return 0;return cached("t:"+a+":"+r,()=>{let s=v(a);if(s>r)return make(r,0,a);let [,x,y]=nodes[a];if(s===r)return make(r,y,x);return make(s,toggle(x,r),toggle(y,r))})}
 function sample(a){ck(a!==0,"sample empty family");let b=0n;while(a>=2){pay(W);let [r,x,y]=nodes[a];if(x)a=x;else{b|=1n<<BigInt(ordinal[r]);a=y}}ck(a===1,"sample terminal");return b}
 function run(pin,side=null,privateRows=IB){
  const retireRows=groups.map(g=>{let a=[];for(let t=g.ret&privateRows;t;){pay(W);let b=t&-t;t^=b;a.push(rank[b.toString(2).length-1])}return a});
  let root=1,stages=[root],pinned=false;
  for(let j=0;j<groups.length;j++){
   let g=groups[j],vs=side?g.vs.filter(i=>{pay();return side.has(i)}):g.vs,required=pin>=0&&vs.includes(pin);pay(1+vs.length);if(required)pinned=true;
   let next=required?0:root;
   for(let i of required?[pin]:vs){pay();let z=root;for(let r of rsets[i]){pay();z=add(z,rank[r]);if(!z)break}next=join(next,z);transitions++}
   for(let r of retireRows[j]){pay();next=retire(next,r);if(!next)break}
   root=next;stages.push(root);peakRoots=Math.max(peakRoots,nodes.length);
   if(!root)break
  }
  if(pin>=0&&root)ck(pinned,"symbolic pin owner");return {root,stages,pin,side,privateRows}
 }
 function reopen(run,mask){
  const requested=mask;ck(!(mask&~B)&&member(run.root,mask),"symbolic requested signature");
  let w=0n;
  for(let j=groups.length-1;j>=0;j--){
   let g=groups[j],c=mask|(g.ret&run.privateRows),vs=run.side?g.vs.filter(i=>{pay();return run.side.has(i)}):g.vs,required=run.pin>=0&&vs.includes(run.pin);pay(W+vs.length);
   let hit=false;for(let i of required?[run.pin]:[-1,...vs]){pay(W);let u=i<0?0n:cols[i];if((u&c)!==u)continue;
    if(member(run.stages[j],c^u)){mask=c^u;if(i>=0)w|=1n<<BigInt(i);hit=true;break}}
   ck(hit,"symbolic traceback")
  }ck(mask===0n,"symbolic origin");let seen=0n;
  for(let i=0;i<cols.length;i++){pay(W);if(w>>BigInt(i)&1n){ck((!run.side||run.side.has(i))&&!(seen&cols[i]),"symbolic original overlap");seen|=cols[i]}}
  ck(seen===(run.privateRows|requested)&&(run.pin<0||!!(w>>BigInt(run.pin)&1n)),"symbolic original replay");return {witness:String(w),paid:String(seen&B)}
 }
 let parent=run(-1,D),child=target>=0?run(target,D):null;
 let stat=()=>({diagramNodes:nodes.length,diagramHits:hits,diagramMemo:memo.size,diagramTransitions:transitions,diagramPeak:peakRoots,diagramOrder:order});
 if(context){
  let ext=run(-1,E,EB),compatible=ext.root;
  for(let t=B;t;){pay(W);let b=t&-t;t^=b;compatible=toggle(compatible,rank[b.toString(2).length-1])}
  let P=intersect(parent.root,compatible),Q=child?intersect(child.root,compatible):0;
  let answer=null,childAnswer=null;
  function complete(run,root){if(!root)return null;let b=sample(root),a=reopen(run,b),e=reopen(ext,B^b),w=BigInt(a.witness)|BigInt(e.witness),seen=0n;
   for(let i=0;i<cols.length;i++){pay(W);if(w>>BigInt(i)&1n){ck(!(seen&cols[i]),"context global overlap");seen|=cols[i]}}ck(seen===all,"context global replay");return {witness:String(w),boundary:String(b)}}
  if(context.first){if(!P)return {status:"EMPTY",...stat()};return {status:"WITNESS",...complete(parent,P),...stat()}}
  if(context.witness){answer=complete(parent,P);if(child)childAnswer=complete(child,Q)}
  return {status:"SYMBOLIC_CONTEXT",productive:!!child&&P===Q,inhabited:!!P,childInhabited:!!Q,unconditional:!!child&&parent.root===child.root,answer,childAnswer,...stat()}
 }
 if(options.symbolicProfile){
  let query=options.symbolicProfile.query,answer=null,childAnswer=null;
  if(query!==undefined){let b=BigInt(query);if(member(parent.root,b))answer=reopen(parent,b);if(child&&member(child.root,b))childAnswer=reopen(child,b)}
  // Count distinct payment masks, not original sections. This diagnostic
  // is optional and charged; no count needed for productive comparison.
  let sizes=null;if(options.symbolicProfile.count){let count=[0n,1n];for(let i=2;i<nodes.length;i++){let [,a,b]=nodes[i];pay(W+Math.ceil((count[a].toString(2).length+count[b].toString(2).length)/32));count.push(count[a]+count[b])}sizes=[String(count[parent.root]),child?String(count[child.root]):null]}
  return {status:"SYMBOLIC_PROFILE",productive:child!==null&&parent.root===child.root,inhabited:!!parent.root,childInhabited:!!child?.root,answer,childAnswer,sizes,...stat()}
 }
 if(!parent.root)return {status:"EMPTY",...stat()};
 ck(parent.root===1,"symbolic closed terminal");return {status:"WITNESS",...reopen(parent,0n),...stat()}
}

function liveFold(rows,cols,cap=1000000,options={}){
 const W=1+Math.ceil((rows+cols.length)/32),limit=options.maxStates??4096;
 let work=0,peak=1,states=0,edges=0,merges=0,retired=0,groups=[],discovery=0;
 const pay=(n=1)=>{if(work+n>cap)throw "budget";if(options.externalPay)options.externalPay(n);work+=n};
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
  // A row whose remaining columns are all singleton supports can be
  // retired immediately. Retain each original alternative and skip arc.
  // Discover from actual incidence, never from synthetic tag labels.
  const eager=options.order==="retire",multi=Array(rows).fill(0),ready=[];
  let head=0,eagerGroups=0;
  if(eager){for(const rs of rsets){pay();if(rs.length>1)for(const j of rs){pay();multi[j]++}}
   for(let j=0;j<rows;j++){pay();if(degree[j]&&!multi[j])ready.push(j)}}
  let cursor=0;
  while(left){
   let best=null;
   if(eager){while(head<ready.length){pay();let j=ready[head++];if(degree[j]&&!multi[j]){best=assess(j,candidates(j));eagerGroups++;break}}}
   if(!best&&options.order==="greedy"){
    for(let j=0;j<rows;j++){pay();if(!degree[j])continue;const t=assess(j,candidates(j));
     if(!best||t.z<best.z||t.z===best.z&&t.vs.length>best.vs.length)best=t}
   }else if(!best){
    while(cursor<rows&&!degree[cursor]){pay();cursor++}
    ck(cursor<rows,"ownership");best=assess(cursor,candidates(cursor));cursor++;
   }
   ck(best?.vs.length,"owner group");const before=future;
   for(const v of best.vs){pay();ck(!owned[v],"duplicate ownership");owned[v]=1;left--;
    if(eager&&rsets[v].length>1)for(const j of rsets[v]){pay();if(--multi[j]===0)ready.push(j)}}

   for(const [j,d] of best.changes){pay();degree[j]-=d}
   future=best.f;touched|=best.add;
   groups.push({j:best.j,vs:best.vs,ret:before&~future,keep:future});
  }
  discovery=work;
  if(options.symbolic||options.symbolicProfile||options.symbolicContext){let config=options.symbolicContext?.first&&!options.symbolicContext.interior&&groups.length<2?{...options,symbolicContext:null,symbolic:true}:options;let z=symbolicPayment(rows,cols,groups,rsets,pay,config);let {status,...extra}=z;return result(status,extra)}

  // Regional boundary-image inclusion. Keep the original boundary payment
  // alive even after its final owner is processed. A single representative
  // for each (payment mask, desired-mode bit) is sufficient for this consumer.
  // Other history-dependent consumers still use the complete archive.
  if(options.profile){
   const B=BigInt(options.profile.boundary),target=options.profile.target;
   ck(!(B&~all)&&Number.isInteger(target)&&target>=0&&target<cols.length,"regional profile admission");
   let D=new Map([[0n,0n]]);
   for(const g of groups){
    let next=new Map(),p=bit(g.j);
    for(const [k,w] of D){pay(W);states++;let m=k>>1n,flag=k&1n;
     const choices=m&p?[-1]:(p&B?[-1,...g.vs]:g.vs);pay(choices.length);
     for(const v of choices){pay(W);let u=v<0?0n:cols[v];if(m&u)continue;
      let c=m|u;if(g.ret&~B&~c)continue;
      let key=((c&(g.keep|B))<<1n)|(v===target?1n:flag);edges++;
      if(!next.has(key)){if(next.size>=limit)throw "states";pay(W);next.set(key,w|(v<0?0n:bit(v)))}else merges++
     }
    }
    D=next;peak=Math.max(peak,D.size);if(!D.size)break
   }
   let parent=new Map(),child=new Map();
   for(const [k,w] of D){pay(W);let paid=k>>1n;ck(!(paid&~B),"regional terminal boundary");
    let seen=0n;for(let v=0;v<cols.length;v++){pay(W);if(w&bit(v)){ck(!(seen&cols[v]),"regional replay overlap");seen|=cols[v]}}
    ck(seen===(all&~B|paid)&&(!(k&1n)||!!(w&bit(target))),"regional original replay");
    if(!parent.has(paid))parent.set(paid,w);if(k&1n)child.set(paid,w)
   }
   let missing=[];for(const k of parent.keys()){pay(W);if(!child.has(k))missing.push(String(k))}
   return result("PROFILE",{productive:!missing.length,parent:[...parent].map(([k,w])=>[String(k),String(w)]),child:[...child].map(([k,w])=>[String(k),String(w)]),missing})
  }

  // Endpoint-directed existence: pull one continuation only when the
  // consumer asks for one witness. Full history/count mode never takes
  // this route. Memoize only completely explored empty suffix keys.
  if(options.demand&&options.first&&!options.history){
   const dead=groups.map(()=>new Set());let remembered=0;
   function frame(i,mask,w){pay(W);states++;peak=Math.max(peak,i+1);
    const g=groups[i];return {i,mask,w,at:0,vs:g?(mask&bit(g.j)?[-1]:g.vs):[]}}
   const stack=[frame(0,0n,0n)];
   while(stack.length){pay(W);const f=stack[stack.length-1];
    if(f.i===groups.length){let seen=0n;for(let v=0;v<cols.length;v++){pay(W);if(f.w&bit(v)){ck(!(seen&cols[v]),"demand overlap");seen|=cols[v]}}
     ck(seen===all,"demand original coverage");return result("WITNESS",{count:"1",witness:String(f.w),eagerGroups,demand:true,remembered})}
    const g=groups[f.i];
    if(f.at===f.vs.length){pay(W);if(!dead[f.i].has(f.mask)){if(remembered>=limit)throw "states";dead[f.i].add(f.mask);remembered++}stack.pop();continue}
    const v=f.vs[f.at++],u=v<0?0n:cols[v];pay(W);
    if(f.mask&u)continue;const c=f.mask|u;if(g.ret&~c)continue;
    const key=c&g.keep;if(f.i+1<groups.length&&dead[f.i+1].has(key)){merges++;continue}
    edges++;stack.push(frame(f.i+1,key,f.w|(v<0?0n:bit(v))))
   }
   return result("EMPTY",{count:"0",demand:true,remembered})
  }
  let D=new Map([[0n,{count:1n,w:0n,id:0}]]);
  const history=options.history?{version:1,rows,columns:cols.length,groups:[],layers:[],count:null}:null;
  if(history)pay(W);
  for(const g of groups){
   const next=new Map(),p=bit(g.j),arcs=history?[]:null;
   if(history){pay(W+g.vs.length);history.groups.push({j:g.j,vs:g.vs.slice(),ret:String(g.ret),keep:String(g.keep)})}
   for(const [mask,z] of D){pay(W);states++;
    for(const v of (mask&p?[-1]:g.vs)){
     pay(W);let u=v<0?0n:cols[v];if(mask&u)continue;
     let covered=mask|u;if(g.ret&~covered)continue;
     edges++;let key=covered&g.keep,old=next.get(key);
     if(old){pay(W+Math.ceil((old.count.toString(2).length+z.count.toString(2).length)/32));if(!options.first||history)old.count+=z.count;merges++}
     else {if(next.size>=limit)throw "states";pay(W);next.set(key,{count:z.count,w:z.w|(v<0?0n:bit(v)),id:next.size})}
     if(history){pay(W+3);arcs.push([z.id,v,next.get(key).id])}
    }
   }
   for(let t=g.ret;t;){pay(W);t&=t-1n;retired++}
   if(history){pay(W*(D.size+next.size+1));history.layers.push({from:[...D.keys()].map(String),to:[...next.keys()].map(String),arcs})}
   D=next;peak=Math.max(peak,D.size);if(!D.size)return result("EMPTY",{count:"0"})
  }
  const z=D.get(0n);ck(D.size===1&&z&&retired===rows,"terminal frontier");
  let seen=0n;for(let v=0;v<cols.length;v++){pay(W);if(z.w&bit(v)){ck(!(seen&cols[v]),"original overlap");seen|=cols[v]}}
  ck(seen===all,"original coverage");
  if(history){history.count=String(z.count);const audit=auditHistory(rows,cols,history,pay);ck(audit.count===z.count,"history count");}
  return result("WITNESS",{count:String(z.count),witness:String(z.w),eagerGroups,...(history?{history}: {})})
 }catch(e){if(e==="budget"||e==="states")return result("UNKNOWN",{reason:e});throw e}
}
// A ladder of d interacting channels. Each stage has d gate rows.
// A gate passes its trit x and its outgoing charge to the next channel;
// the next channel's update depends on both and on its own old charge.
// All interfaces are THREE original integer incidence rows.
function coupled(n,d,target,weight=1){
 const gate=n*d,cols=[],labels=[],J=Array.from({length:gate},(_,i)=>i);let rows=gate;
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
  for(let k=0;k<(j===0&&x===0?weight:1);k++){cols.push(mask);labels.push({stage:i,channel:j,incoming:u,input:x,previous:y,outgoing:v,copy:k})}
 }
 return {rows,cols,J,labels}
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

// Replay independently from the original incidence and declared owner order.
function auditHistory(rows,cols,H,pay=()=>{}){
 const W=1+Math.ceil((rows+cols.length)/32),all=(1n<<BigInt(rows))-1n;
 ck(H.version===1&&H.rows===rows&&H.columns===cols.length&&H.groups.length===H.layers.length,"history scope");
 const remaining=new Set(cols.map((_,i)=>i)),post=Array.from({length:rows},()=>[]),degree=Array(rows).fill(0),rs=[];
 for(let v=0;v<cols.length;v++){const u=cols[v];pay(W);ck(u>0n&&!(u&~all),"history support");let rr=[];for(let b=u;b;){pay(W);let l=b&-b;b^=l;let j=l.toString(2).length-1;rr.push(j);degree[j]++;post[j].push(v)}rs.push(rr)}
 ck(degree.every(x=>x>0),"history uncovered");
 let future=all,keys=[0n],adj=[];
 for(let i=0;i<H.groups.length;i++){
  const g=H.groups[i],L=H.layers[i];ck(Number.isInteger(g.j)&&g.j>=0&&g.j<rows,"owner row");
  const j=bit(g.j),expected=post[g.j].filter(v=>{pay();return remaining.has(v)});
  ck(expected.length>0&&expected.length===g.vs.length&&expected.every((v,k)=>v===g.vs[k]),"owner completeness");
  let before=future;
  for(const v of expected){pay();remaining.delete(v);for(const r of rs[v]){pay(W);if(--degree[r]===0)future&=~bit(r)}}
  const ret=before&~future;
  ck(String(ret)===g.ret&&String(future)===g.keep,"retirement");
  ck(L.from.length===keys.length&&keys.every((v,k)=>String(v)===L.from[k]),"layer source");
  let next=[],ids=new Map(),arcs=[],out=keys.map(()=>[]);
  for(let a=0;a<keys.length;a++)for(const v of (keys[a]&j?[-1]:expected)){
   pay(W);const u=v<0?0n:cols[v],c=keys[a]|u;if(keys[a]&u||ret&~c)continue;
   const k=c&future;if(!ids.has(k)){ids.set(k,next.length);next.push(k)}
   const b=ids.get(k);arcs.push([a,v,b]);out[a].push([v,b])
  }
  pay(W*(arcs.length+next.length+1));
  ck(next.length===L.to.length&&next.every((v,k)=>String(v)===L.to[k]),"layer target");
  ck(arcs.length===L.arcs.length&&arcs.every((e,k)=>e.every((v,j)=>v===L.arcs[k][j])),"arc completeness");
  adj.push(out);keys=next
 }
 ck(!remaining.size&&future===0n&&keys.length===1&&keys[0]===0n,"terminal scope");
 const suffix=Array(adj.length+1);suffix[adj.length]=[1n];
 for(let i=adj.length-1;i>=0;i--)suffix[i]=adj[i].map(out=>{let n=0n;for(const [,b] of out){const c=suffix[i+1][b];pay(W+Math.ceil((n.toString(2).length+c.toString(2).length)/32));n+=c}return n});
 ck(String(suffix[0][0])===H.count,"history total");
 return {adj,suffix,count:suffix[0][0]}
}
function reopenHistory(rows,cols,H,index,pay=()=>{},checked=null){
 const A=checked??auditHistory(rows,cols,H,pay),W=1+Math.ceil((rows+cols.length)/32);
 let k=BigInt(index),a=0,w=0n,covered=0n,events=[];
 ck(k>=0n&&k<A.count,"history rank");
 for(let i=0;i<A.adj.length;i++){
  let chosen=null;
  for(const [v,b] of A.adj[i][a]){pay(W+Math.ceil(k.toString(2).length/32));let n=A.suffix[i+1][b];if(k<n){chosen=[v,b];break}k-=n}
  ck(chosen,"history unrank");const [v,b]=chosen,g=H.groups[i],u=v<0?0n:cols[v];
  ck(!(covered&u),"history overlap");covered|=u;if(v>=0)w|=bit(v);
  pay(5*W);events.push({stage:i,owner:g.j,column:v<0?null:v,added:String(u),retired:g.ret,liveCovered:H.layers[i].to[b],remaining:String(BigInt(g.keep)&~covered)});
  a=b
 }
 ck(k===0n&&covered===(1n<<BigInt(rows))-1n,"history original replay");
 return {witness:String(w),events}
}
function rankHistory(rows,cols,H,witness,pay=()=>{},checked=null){
 const A=checked??auditHistory(rows,cols,H,pay);let w=BigInt(witness),a=0,k=0n,seen=0n;
 for(let i=0;i<A.adj.length;i++){
  let v=-1;for(const j of H.groups[i].vs){pay();if(w&bit(j)){ck(v===-1,"multiple owner choices");v=j}}
  let found=false;for(const [j,b] of A.adj[i][a]){pay();if(j===v){ck(A.suffix[i+1][b]>0n,"dead history");a=b;found=true;break}k+=A.suffix[i+1][b]}
  ck(found,"missing history");if(v>=0)seen|=bit(v)
 }
 ck(seen===w&&k<A.count,"history rank carrier");return k
}
function historyCampaign(){
 let seed=152,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},checks=0,paths=0,tamper=0,refusals=0;
 for(let t=0;t<240;t++){
  const rows=1+rnd(7),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1)));
  const z=liveFold(rows,cols,2000000,{history:true,order:t%2?"greedy":"natural"});
  const e=brute(rows,cols);ck(z.status!=="UNKNOWN"&&BigInt(z.count)===e,"history truth");checks++;
  const tiny=liveFold(rows,cols,rnd(50),{history:true});if(tiny.status==="UNKNOWN"){ck(!tiny.history,"partial archive");refusals++}
  if(!e)continue;const H=z.history,A=auditHistory(rows,cols,H),seen=new Set();
  for(let i=0n;i<e;i++){const p=reopenHistory(rows,cols,H,i,()=>{},A);ck(!seen.has(p.witness)&&rankHistory(rows,cols,H,p.witness,()=>{},A)===i,"history roundtrip");seen.add(p.witness);paths++}
  for(let w=0n;w<1n<<BigInt(cols.length);w++){let c=0n,ok=true;for(let v=0;v<cols.length;v++)if(w&bit(v)){if(c&cols[v])ok=false;c|=cols[v]}ck(seen.has(String(w))===(ok&&c===(1n<<BigInt(rows))-1n),"history exact language")}
  for(const edit of [h=>h.count=String(e+1n),h=>h.layers[0].arcs.pop(),h=>h.groups[0].ret="999999",h=>h.groups[0].vs.pop()]){
   const h=JSON.parse(JSON.stringify(H));edit(h);let bad=false;try{auditHistory(rows,cols,h)}catch{bad=true}ck(bad,"tamper accepted");tamper++
  }
 }
 let scales=[];
 for(let n of [9,27,81,243]){
  const a=ternary(n,0,0,1),z=liveFold(a.rows,a.cols,30000000,{history:true}),base=liveFold(a.rows,a.cols,30000000);
  ck(z.status==="WITNESS"&&BigInt(z.count)===3n**BigInt(n-1),"large history "+n+" "+JSON.stringify({status:z.status,work:z.work,reason:z.reason}));
  const A=auditHistory(a.rows,a.cols,z.history),ranks=[0n,A.count/2n,A.count-1n];
  for(const k of ranks){let p=reopenHistory(a.rows,a.cols,z.history,k,()=>{},A);ck(rankHistory(a.rows,a.cols,z.history,p.witness,()=>{},A)===k,"large reopen")}
  scales.push({n,count:z.count,work:z.work,base:base.work,nodes:z.history.layers.reduce((n,L)=>n+L.from.length,1),arcs:z.history.layers.reduce((n,L)=>n+L.arcs.length,0),bytes:JSON.stringify(z.history).length})
 }
 const tag=ternary(27,0,27,1),blocked=liveFold(tag.rows,tag.cols,3000000,{history:true,maxStates:4096});ck(blocked.status==="UNKNOWN"&&!blocked.history,"tag order refusal");
 return {checks,paths,tamper,refusals,scales,tagRefusal:{status:blocked.status,reason:blocked.reason,work:blocked.work}}
}

// Optional path-sensitive consumer: actual first-channel source label
// x=0 is neutral, x=1 positive, x=2 negative in balanced F3. A skipped
// group is not a zero. A sign is not inferred from arbitrary CNF IDs.
function signedHistory(rows,cols,H,labels,pay=()=>{}){
 const A=auditHistory(rows,cols,H,pay),W=1+Math.ceil((rows+cols.length)/32);
 ck(labels.length===cols.length,"label scope");
 // Keep entire histogram (number of zeros, parity of negative trits).
 let hist=[new Map([["0:0",1n]])];
 for(let i=0;i<A.adj.length;i++){
  let next=H.layers[i].to.map(()=>new Map());
  for(let a=0;a<A.adj[i].length;a++)for(const [v,b] of A.adj[i][a]){
   const l=v<0?null:labels[v],trit=l&&l.channel===0?l.input:null;
   for(const [key,count] of hist[a]){
    let [z,p]=key.split(":").map(Number);if(trit===0)z++;if(trit===2)p^=1;
    let k=z+":"+p,old=next[b].get(k)??0n;pay(W+Math.ceil((old.toString(2).length+count.toString(2).length)/32));next[b].set(k,old+count)
   }
  }hist=next
 }
 ck(hist[0]&&[...hist[0].values()].reduce((a,b)=>a+b,0n)===A.count,"signed population");
 return hist[0]
}
function signedCampaign(){
 let checks=0,roundtrips=0,collision=null,rows=[];
 for(let d of [1,2,3])for(let n of [3,4,6,9]){
  const O=coupledOracle(n,d,2),p=[...O.keys()].sort()[0].split("").map(Number),a=coupled(n,d,p,2);
  const z=liveFold(a.rows,a.cols,30000000,{history:true,maxStates:8192});ck(z.status==="WITNESS","coupled archive");
  const H=z.history,A=auditHistory(a.rows,a.cols,H),hist=signedHistory(a.rows,a.cols,H,a.labels),expected=new Map();
  for(let q=0;q<3**n;q++){
   let t=q,u=Array(d).fill(0),w=1n,zeros=0,neg=0;
   for(let i=0;i<n;i++){let x=t%3;t=Math.floor(t/3);if(x===0){zeros++;w*=2n}if(x===2)neg^=1;let v=[];for(let j=0;j<d;j++)v.push(j?(u[j]+x*v[j-1]+Number(u[j]===x))%3:(u[j]+x)%3);u=v}
   if(u.join("")!==p.join(""))continue;let key=zeros+":"+neg;expected.set(key,(expected.get(key)??0n)+w)
  }
  ck(hist.size===expected.size&&[...hist].every(([k,v])=>expected.get(k)===v),"signed histogram");checks++;
  for(let i of [0n,A.count/2n,A.count-1n]){let w=reopenHistory(a.rows,a.cols,H,i,()=>{},A);ck(rankHistory(a.rows,a.cols,H,w.witness,()=>{},A)===i,"coupled rank");roundtrips++}
  if(!collision&&d===2&&n===3){let seen=new Map();for(let i=0n;i<A.count;i++){let w=reopenHistory(a.rows,a.cols,H,i,()=>{},A);let inputs=w.events.filter(e=>e.column!==null&&a.labels[e.column].channel===0).map(e=>a.labels[e.column].input);let z=inputs.filter(x=>x===0).length,sign=inputs.filter(x=>x===2).length%2;let key=z+":"+sign;seen.set(key,{rank:String(i),inputs,sign,zeros:z})}if(seen.size>1)collision=[...seen.values()]}
  rows.push({d,n,count:z.count,work:z.work,arcs:H.layers.reduce((s,l)=>s+l.arcs.length,0),hist:Object.fromEntries([...hist].map(([k,v])=>[k,String(v)]))})
 }
 // Literal same-endpoint paths with different sign AND zero count.
 const a=coupled(2,2,[0,1]),z=liveFold(a.rows,a.cols,1000000,{history:true});
 ck(z.status==="WITNESS","diamond archive");const H=z.history,A=auditHistory(a.rows,a.cols,H),diamond=[];
 for(let i=0n;i<A.count;i++){let p=reopenHistory(a.rows,a.cols,H,i,()=>{},A),word=p.events.filter(e=>e.column!==null&&a.labels[e.column].channel===0).map(e=>a.labels[e.column].input);
  if(word.join("")==="00"||word.join("")==="12")diamond.push({rank:String(i),word,zero:word.filter(x=>x===0).length,negative:word.filter(x=>x===2).length%2,witness:p.witness})
 }
 ck(diamond.length===2&&diamond[0].zero!==diamond[1].zero&&diamond[0].negative!==diamond[1].negative,"joint history non-descent");
 return {checks,roundtrips,collision,diamond,rows}
}


// Blaze source-point analogue. Coordinate is (complete path rank,
// completed owner events), NOT the coverage valuation or a microclock.
// Refuse points outside the admitted history. Prefix rank interval
// names exactly the complete histories sharing these ordered events.
function historyPoint(rows,cols,H,index,steps,pay=()=>{},checked=null){
 const A=checked??auditHistory(rows,cols,H,pay),W=1+Math.ceil((rows+cols.length)/32);
 ck(Number.isSafeInteger(steps)&&steps>=0&&steps<=A.adj.length,"source point extent");
 let k=BigInt(index),base=0n,a=0,w=0n,covered=0n,choices=[];
 ck(k>=0n&&k<A.count,"source point rank");
 for(let i=0;i<steps;i++){
  let found=false;
  for(const [v,b] of A.adj[i][a]){
   const n=A.suffix[i+1][b];pay(W+Math.ceil((k.toString(2).length+n.toString(2).length)/32));
   if(k>=n){k-=n;base+=n;continue}
   const u=v<0?0n:cols[v];ck(!(covered&u),"point overlap");covered|=u;if(v>=0)w|=bit(v);
   choices.push(v);a=b;found=true;break
  }
  ck(found,"point path");
 }
 const keep=steps?BigInt(H.groups[steps-1].keep):(1n<<BigInt(rows))-1n;
 const live=steps?BigInt(H.layers[steps-1].to[a]):0n;
 ck((covered&keep)===live,"point valuation");
 return {event:steps,status:steps===A.adj.length?"complete":"prefix",choices,selected:String(w),covered:String(covered),liveCovered:String(live),remaining:String(keep&~covered),rankLo:String(base),rankHi:String(base+A.suffix[steps][a])}
}
// Independently reopen by the actual prefix labels instead of rank.
function replayHistoryPrefix(rows,cols,H,choices,pay=()=>{},checked=null){
 const A=checked??auditHistory(rows,cols,H,pay),W=1+Math.ceil((rows+cols.length)/32);
 ck(Array.isArray(choices)&&choices.length<=A.adj.length,"prefix extent");
 let a=0,lo=0n,w=0n,c=0n;
 for(let i=0;i<choices.length;i++){
  let found=false;for(const [v,b] of A.adj[i][a]){
   pay(W);if(v!==choices[i]){lo+=A.suffix[i+1][b];continue}
   ck(A.suffix[i+1][b]>0n,"dead prefix");if(v>=0){ck(!(c&cols[v]),"prefix overlap");c|=cols[v];w|=bit(v)}a=b;found=true;break
  }ck(found,"prefix choice")
 }
 const i=choices.length,keep=i?BigInt(H.groups[i-1].keep):(1n<<BigInt(rows))-1n;
 return {event:i,status:i===A.adj.length?"complete":"prefix",choices:choices.slice(),selected:String(w),covered:String(c),liveCovered:String(c&keep),remaining:String(keep&~c),rankLo:String(lo),rankHi:String(lo+A.suffix[i][a])}
}
function sourcePointCampaign(){
 let seed=153,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},random=0,points=0,refused=0,scales=[];
 for(let t=0;t<400;t++){
  const rows=1+rnd(7),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1))),e=brute(rows,cols);
  const z=liveFold(rows,cols,2000000,{history:true,order:"retire"});ck(z.status!=="UNKNOWN"&&BigInt(z.count)===e,"retire truth");random++;
  if(!e)continue;const H=z.history,A=auditHistory(rows,cols,H);
  for(let k=0n;k<e;k++){let p=reopenHistory(rows,cols,H,k,()=>{},A);
   for(let i=0;i<=H.groups.length;i++){
    const q=historyPoint(rows,cols,H,k,i,()=>{},A),r=replayHistoryPrefix(rows,cols,H,q.choices,()=>{},A);
    ck(JSON.stringify(q)===JSON.stringify(r)&&k>=BigInt(q.rankLo)&&k<BigInt(q.rankHi),"point replay");
    ck(q.choices.every((v,j)=>v===(p.events[j].column??-1)),"point original path");points++;
   }
  }
  for(const f of [()=>historyPoint(rows,cols,H,e,0,()=>{},A),()=>historyPoint(rows,cols,H,0,H.groups.length+1,()=>{},A),()=>replayHistoryPrefix(rows,cols,H,[cols.length],()=>{},A)]){
   let bad=false;try{f()}catch{bad=true}ck(bad,"point refusal");refused++
  }
 }
 for(let n of [9,27,81,243])for(let weight of [1,2]){
  const a=ternary(n,0,n,weight),z=liveFold(a.rows,a.cols,30000000,{history:true,order:"retire"});
  let expected=weight===1?3n**BigInt(n-1):(4n**BigInt(n)+2n)/3n;
  ck(z.status==="WITNESS"&&BigInt(z.count)===expected,"tagged retire "+n+" "+weight+" "+z.status+" "+z.reason);
  const A=auditHistory(a.rows,a.cols,z.history);
  for(let rank of [0n,A.count/2n,A.count-1n])for(let i of [0,Math.floor(z.groups/2),z.groups]){
   const q=historyPoint(a.rows,a.cols,z.history,rank,i,()=>{},A),r=replayHistoryPrefix(a.rows,a.cols,z.history,q.choices,()=>{},A);
   ck(JSON.stringify(q)===JSON.stringify(r),"large point");points++
  }
  scales.push({n,weight,count:z.count,work:z.work,peak:z.peak,groups:z.groups,eager:z.eagerGroups,arcs:z.history.layers.reduce((n,L)=>n+L.arcs.length,0),bytes:JSON.stringify(z.history).length})
 }
 return {random,points,refused,scales}
}

function historySession(rows,cols,H,rank,cap,saved=null){
 let work=0;const W=1+Math.ceil((rows+cols.length)/32),pay=n=>{if(work+n>cap)throw "budget";work+=n};
 let A,archive,source,current;
 try{pay(W*(cols.length+1));A=auditHistory(rows,cols,H,pay);
  pay(W*(H.layers.reduce((n,L)=>n+L.arcs.length+L.from.length+L.to.length,0)+cols.length+1));
  archive=JSON.parse(JSON.stringify(H));source=cols.slice();
  rank=BigInt(rank);
  if(saved){checkHistoryScope(rows,source,archive,saved,pay);ck(saved.rank===String(rank),"restart rank");
   current=historyPoint(rows,source,archive,rank,saved.point.event,pay,A);
   const replay=replayHistoryPrefix(rows,source,archive,saved.point.choices,pay,A);
   ck(JSON.stringify(current)===JSON.stringify(replay)&&JSON.stringify(current)===JSON.stringify(saved.point),"restart source observation")
  }else current=historyPoint(rows,source,archive,rank,0,pay,A)
 }catch(e){if(e==="budget")return {status:"UNKNOWN",work};throw e}
 const order=archive.groups.map(g=>g.j),copy=x=>JSON.parse(JSON.stringify(x));
 function readPoint(i,budget){
  let cost=0;const charge=n=>{if(cost+n>budget)throw "budget";cost+=n};
  try{let p=historyPoint(rows,source,archive,rank,i,charge,A),q=replayHistoryPrefix(rows,source,archive,p.choices,charge,A);
   ck(JSON.stringify(p)===JSON.stringify(q),"source point replay");return {status:"VERIFIED",point:p,work:cost}
  }catch(e){if(e==="budget")return {status:"UNKNOWN",work:cost};throw e}
 }
 return {status:"VERIFIED",work,sourcePoint:readPoint,
  resume(steps,budget){ck(Number.isSafeInteger(steps)&&steps>=0,"resume extent");let got=readPoint(Math.min(current.event+steps,A.adj.length),budget);if(got.status==="VERIFIED")current=copy(got.point);return got},
  checkpoint(){return {version:1,rows,source:source.map(String),order:order.slice(),rank:String(rank),point:copy(current)}}
 }
}
function checkHistoryScope(rows,cols,H,C,pay){
 const W=1+Math.ceil((rows+cols.length)/32);
 ck(C.version===1&&C.rows===rows&&Array.isArray(C.source)&&C.source.length===cols.length&&Array.isArray(C.order)&&C.order.length===H.groups.length,"checkpoint source");
 for(let i=0;i<cols.length;i++){pay(W);ck(C.source[i]===String(cols[i]),"checkpoint source identity")}
 for(let i=0;i<C.order.length;i++){pay();ck(C.order[i]===H.groups[i].j,"checkpoint owner order")}
}
function verifyHistoryCheckpoint(rows,cols,H,C,cap){
 let work=0,W=1+Math.ceil((rows+cols.length)/32);
 const pay=n=>{if(work+n>cap)throw "budget";work+=n};
 try{
  checkHistoryScope(rows,cols,H,C,pay);
  const A=auditHistory(rows,cols,H,pay);
  const p=historyPoint(rows,cols,H,C.rank,C.point.event,pay,A),q=replayHistoryPrefix(rows,cols,H,C.point.choices,pay,A);
  ck(JSON.stringify(p)===JSON.stringify(q)&&JSON.stringify(p)===JSON.stringify(C.point),"checkpoint observation");
  return {status:"VERIFIED",work,point:p}
 }catch(e){if(e==="budget")return {status:"UNKNOWN",work};throw e}
}
function checkpointCampaign(){
 let checks=0,refused=0,tamper=0,restarts=0,rows=[];
 for(let n of [3,9,27,81])for(let weight of [1,2]){
  let a=ternary(n,0,n,weight),z=liveFold(a.rows,a.cols,30000000,{history:true,order:"retire"}),H=z.history;
  for(let rank of [0n,BigInt(z.count)/2n,BigInt(z.count)-1n]){
   let S=historySession(a.rows,a.cols,H,rank,30000000);ck(S.status==="VERIFIED","session open");
   let before=S.checkpoint(),tiny=S.resume(1,0);ck(tiny.status==="UNKNOWN"&&JSON.stringify(S.checkpoint())===JSON.stringify(before),"atomic refusal");refused++;
   let prefix=S.resume(1,10000000),saved=S.checkpoint();ck(prefix.status==="VERIFIED","prefix");
   let end=S.resume(z.groups,10000000);ck(end.status==="VERIFIED"&&end.point.status==="complete","terminal");
   let restart=historySession(a.rows,a.cols,H,rank,30000000,JSON.parse(JSON.stringify(saved)));
   ck(restart.status==="VERIFIED"&&JSON.stringify(restart.checkpoint())===JSON.stringify(saved),"restart prefix");
   let resumed=restart.resume(z.groups,10000000);ck(JSON.stringify(resumed.point)===JSON.stringify(end.point),"restart terminal");restarts++;
   let old=S.sourcePoint(1,10000000);ck(JSON.stringify(old.point)===JSON.stringify(prefix.point),"historical point");
   let repeat=S.resume(1,10000000);ck(JSON.stringify(repeat.point)===JSON.stringify(end.point),"terminal replay");
   repeat.point.remaining="999";ck(JSON.stringify(S.checkpoint().point)===JSON.stringify(end.point),"private state");
   for(let C of [before,saved,S.checkpoint()]){let v=verifyHistoryCheckpoint(a.rows,a.cols,H,C,30000000);ck(v.status==="VERIFIED","checkpoint verify");checks++}
   for(let edit of [c=>c.point.remaining="999",c=>c.source[0]="0",c=>c.point.choices[0]=a.cols.length,c=>c.point.event=z.groups+1,c=>c.order[0]=-1]){
    let C=JSON.parse(JSON.stringify(saved));edit(C);let bad=false;try{verifyHistoryCheckpoint(a.rows,a.cols,H,C,30000000)}catch{bad=true}ck(bad,"checkpoint tamper");tamper++
   }
   rows.push({n,weight,rank:String(rank),open:S.work,prefix:prefix.work,terminal:end.work,old:old.work})
  }
 }
 return {checks,refused,tamper,restarts,rows}
}

// §154: exact endpoint demand pull from the normalized original CNF.
// Every positive row requires one chosen column; every pair exclusion
// must be present AND justified by a row. No relaxation or planted labels.
// The caller retains original clauses and fixed/free coordinates.
function pullExactOne(n,H,cap){
 let work=0,pairs=0;const W=1+Math.ceil(n/32),pay=(x=1)=>{if(x>cap-work)throw "budget";work+=x};
 const stop=(status,extra={})=>({status,work,pairs,...extra});
 try{
  const rows=[],seen=new Set(),neg=new Map(),unowned=new Set(),stride=n+1;
  // String pair IDs avoid unsafe products at large source grades.
  const pair=(u,v)=>u<v?u+":"+v:v+":"+u;
  pay(n+1);
  for(const c of H){
   pay(1+c.length);ck(c.length&&c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n),"pull literal");
   if(c.every(l=>l>0)){
    if(c.length<2||new Set(c).size!==c.length)return stop("REFUSED",{reason:"positive shape"});
    const v=c.slice().sort((x,y)=>{pay();return x-y}),key=v.join(",");
    if(!seen.has(key)){seen.add(key);rows.push(v)}
   }else if(c.length===2&&c[0]<0&&c[1]<0&&c[0]!==c[1]){
    const id=pair(-c[0],-c[1]);if(!neg.has(id)){neg.set(id,true);unowned.add(id)}
   }else return stop("REFUSED",{reason:"mixed source"})
  }
  // Bidirectional containment: every required exclusion is present,
  // and every actual exclusion has a positive row owner.
  for(const c of rows)for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){
   pay();pairs++;let id=pair(c[i],c[j]);if(!neg.has(id))return stop("REFUSED",{reason:"missing exclusion"});unowned.delete(id)
  }
  if(unowned.size)return stop("REFUSED",{reason:"extra exclusion"});
  if(!rows.length)return stop("REFUSED",{reason:"empty demand"});
  const incidence=new Map(),RW=1+Math.ceil(rows.length/32);
  for(let j=0;j<rows.length;j++){pay(RW);let bit=1n<<BigInt(j);for(const v of rows[j]){pay(RW);incidence.set(v,(incidence.get(v)??0n)|bit)}}
  let ids=[...incidence.keys()].sort((u,v)=>{pay();return u-v}),cols=ids.map(v=>incidence.get(v));
  pay(W+ids.length);
  return stop("ADMITTED",{rows,ids,cols})
 }catch(e){if(e==="budget")return stop("UNKNOWN",{reason:"budget"});throw e}
}
function pullCampaign(){
 let seed=154,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},checks=0,refusals=0,semantic=0,positive=0,empty=0;
 function clauses(rows){let H=[];for(let c of rows){H.push(c.slice());for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)H.push([-c[i],-c[j]])}return H}
 for(let t=0;t<400;t++){
  const n=2+rnd(8),rows=Array.from({length:1+rnd(8)},()=>{let a=[];for(let v=1;v<=n;v++)if(rnd(2))a.push(v);return a.length>=2?a:[1,2]});
  let H=clauses(rows),P=pullExactOne(n,H,100000);ck(P.status==="ADMITTED","pull admitted");
  const z=liveFold(P.rows.length,P.cols,1000000,{history:true,order:"retire"}),e=brute(P.rows.length,P.cols);
  ck(z.status!=="UNKNOWN"&&BigInt(z.count)===e,"pull fold count");checks++;if(e)positive++;else empty++;
  for(let x=0;x<1<<n;x++){let ok=H.every(c=>c.some(l=>!!(x>>(Math.abs(l)-1)&1)===(l>0))),cover=P.rows.every(c=>c.reduce((a,v)=>a+(x>>(v-1)&1),0)===1);ck(ok===cover,"source equivalence");semantic++}
  const tiny=pullExactOne(n,H,rnd(20));if(tiny.status==="UNKNOWN")refusals++;
  // Remove every occurrence of one required exclusion, not just a duplicate.
  const edge=H.find(c=>c[0]<0),bad=H.filter(c=>!(c.length===2&&c.includes(edge[0])&&c.includes(edge[1])));
  ck(pullExactOne(n,bad,100000).status==="REFUSED","missing pair");
  ck(pullExactOne(n,H.concat([[1,-2]]),100000).status==="REFUSED","mixed pair");
 }
 // Explicit extra pair linking independent original positive rows.
 ck(pullExactOne(4,[[1,2],[3,4],[-1,-2],[-3,-4],[-1,-3]],1000).status==="REFUSED","extra pair");
 return {checks,positive,empty,semantic,refusals,malformed:801}
}
function demandCampaign(){
 let seed=1542,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},checks=0,refusals=0;
 for(let t=0;t<500;t++){
  const rows=1+rnd(8),cols=Array.from({length:1+rnd(11)},()=>BigInt(1+rnd((1<<rows)-1))),e=brute(rows,cols);
  const z=liveFold(rows,cols,1000000,{first:true,demand:true,order:"retire"});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===!!e,"demand truth");checks++;
  const tiny=liveFold(rows,cols,rnd(30),{first:true,demand:true,order:"retire"});if(tiny.status==="UNKNOWN")refusals++;else ck((tiny.status==="WITNESS")===!!e,"tiny truth")
 }
 return {checks,refusals}
}
function historyCredit(rows,cols,H,cap,saved=null,validate=null){
 const W=1+Math.ceil((rows+cols.length)/32),n=cols.length;
 let work=0;const budget=Symbol();
 function charge(k=1){if(!Number.isSafeInteger(k)||k<0)throw Error("credit charge");if(k>cap-work)throw budget;work+=k}
 const add=(a,b)=>{const c=a+b;if(!Number.isSafeInteger(c)||c<0)throw RangeError("credit overflow");return c};
 let A,source,owners,stage,zero,one,hard,scores,windows=0;
 function rebuild(i,Z,O,B,next,pay){
  const vs=owners[i],out=A.adj[i],result=[];let base=0,forced=-1,conflict=false;
  for(const v of vs){pay();base=add(base,Z[v]);if(B[v]===1){if(forced>=0)conflict=true;forced=v}}
  for(const arcs of out){
   pay();let best=null;
   if(!conflict)for(const [v,b] of arcs){
    pay(W);if(forced>=0&&v!==forced||v>=0&&B[v]===0||next[b]===null)continue;
    const local=v<0?base:add(base-Z[v],O[v]),loss=add(local,next[b].loss);
    if(best===null||loss<best.loss)best={loss,v,b}
   }
   result.push(best)
  }
  return result
 }
 function replay(S,Z,O,B,pay){
  if(S[0][0]===null)return {status:"EMPTY"};
  let a=0,w=0n,covered=0n,chosen=[];
  for(let i=0;i<owners.length;i++){pay(W);const z=S[i][a];ck(z!==null,"credit continuation");if(z.v>=0){const v=z.v,u=source[v];ck(!(covered&u),"credit overlap");covered|=u;w|=bit(v);chosen.push(v)}a=z.b}
  ck(covered===(1n<<BigInt(rows))-1n,"credit coverage");
  let loss=0;
  for(let v=0;v<n;v++){pay(W);const b=Number((w>>BigInt(v))&1n);ck(B[v]<0||B[v]===b,"credit hard replay");loss=add(loss,b?O[v]:Z[v])}
  ck(loss===S[0][0].loss,"credit loss replay");const result={status:"WITNESS",witness:String(w),chosen,loss};if(validate)result.originalWitness=validate(result,pay);return result
 }
 try{
  if(!Number.isSafeInteger(cap)||cap<0)throw RangeError("credit cap");
  A=auditHistory(rows,cols,H,charge);charge(W*(n+H.groups.length+1));
  source=cols.slice();owners=H.groups.map(g=>g.vs.slice());stage=Array(n).fill(-1);
  for(let i=0;i<owners.length;i++)for(const v of owners[i]){charge();ck(stage[v]===-1,"credit duplicate owner");stage[v]=i}
  ck(stage.every(i=>i>=0),"credit missing owner");
  zero=Array(n).fill(0);one=Array(n).fill(0);hard=Array(n).fill(-1);
  if(saved){
   checkHistoryScope(rows,source,H,saved,charge);
   ck(Array.isArray(saved.zero)&&Array.isArray(saved.one)&&Array.isArray(saved.hard)&&saved.zero.length===n&&saved.one.length===n&&saved.hard.length===n&&Number.isSafeInteger(saved.windows)&&saved.windows>=0,"credit checkpoint shape");
   for(let i=0;i<n;i++){charge();ck(Number.isSafeInteger(saved.zero[i])&&saved.zero[i]>=0&&Number.isSafeInteger(saved.one[i])&&saved.one[i]>=0&&[-1,0,1].includes(saved.hard[i]),"credit checkpoint entry")}
   zero=saved.zero.slice();one=saved.one.slice();hard=saved.hard.slice();windows=saved.windows
  }
  scores=Array(owners.length+1);scores[owners.length]=[{loss:0,v:-1,b:0}];
  for(let i=owners.length-1;i>=0;i--)scores[i]=rebuild(i,zero,one,hard,scores[i+1],charge);
  if(replay(scores,zero,one,hard,charge).status==="EMPTY")return {status:"EMPTY",work}
 }catch(e){if(e===budget)return {status:"UNKNOWN",work};throw e}
 const openWork=work,order=H.groups.map(g=>g.j);
 // The original archive and per-column loss factors are authoritative.
 // Cached suffix minima are only an observer; no suboptimal arc is deleted.
 function update(delta,allowance,commit){
  let used=0,recomputed=0,dirty=new Set(),Z,O,B,S;
  const stop=Symbol(),pay=(k=1)=>{if(!Number.isSafeInteger(k)||k<0)throw Error("credit charge");if(k>allowance-used)throw stop;used+=k};
  try{
   if(!Number.isSafeInteger(allowance)||allowance<0||!Array.isArray(delta))throw RangeError("credit update");
   pay(3*n+owners.length+1);Z=zero.slice();O=one.slice();B=hard.slice();S=scores.slice();
   for(const e of delta){
    pay(W);const v=e.column,z=e.zero??0,o=e.one??0;
    ck(Number.isSafeInteger(v)&&v>=0&&v<n&&Number.isSafeInteger(z)&&z>=0&&Number.isSafeInteger(o)&&o>=0&&(e.pin===undefined||e.pin===0||e.pin===1),"credit evidence");
    if(e.pin!==undefined&&B[v]>=0&&B[v]!==e.pin)return {status:"EMPTY",work:used,recomputed,committed:false};
    Z[v]=add(Z[v],z);O[v]=add(O[v],o);if(e.pin!==undefined)B[v]=e.pin;
    if(z||o||e.pin!==undefined)dirty.add(stage[v])
   }
   // Recompute only dirty stages and their changed upstream minima.
   // Same loss vector means predecessors cannot distinguish the update,
   // even if local optimal choices or nonoptimal losses changed.
   let changed=false;
   for(let i=owners.length-1;i>=0;i--){
    pay();if(!dirty.has(i)&&!changed)continue;
    const next=rebuild(i,Z,O,B,S[i+1],pay),old=scores[i];recomputed++;
    changed=false;for(let j=0;j<next.length;j++){pay();if((next[j]?.loss??null)!==(old[j]?.loss??null))changed=true}
    S[i]=next
   }
   const result=replay(S,Z,O,B,pay);
   if(commit&&result.status==="WITNESS"){const nextWindows=add(windows,1);zero=Z;one=O;hard=B;scores=S;windows=nextWindows}
   return {...result,work:used,recomputed,committed:!!commit&&result.status==="WITNESS"}
  }catch(e){if(e===stop)return {status:"UNKNOWN",work:used,recomputed,committed:false};throw e}
 }
 return {status:"VERIFIED",work:openWork,rows:A.adj.reduce((s,l)=>s+l.length,0),arcs:A.adj.reduce((s,l)=>s+l.reduce((t,a)=>t+a.length,0),0),
  observe(delta,allowance){return update(delta,allowance,true)},
  candidate(delta,allowance){return update(delta,allowance,false)},
  checkpoint(){return {version:1,rows,source:source.map(String),order:order.slice(),zero:zero.slice(),one:one.slice(),hard:hard.slice(),windows}}
 }
}
function creditCampaign(L){
 let seed=3692026,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const S={sources:0,inhabited:0,assignments:0,windows:0,lossChecks:0,emptyProbes:0,commits:0,atomicCaps:0,restores:0,sourceRefusals:0,recomputed:0,stageScans:0};
 for(let trial=0;trial<300;trial++){
  let rows=1+rnd(7),cols=Array.from({length:1+rnd(10)},()=>BigInt(1+rnd((1<<rows)-1))),n=cols.length,solutions=[];
  for(let x=0;x<1<<n;x++){let seen=0n,ok=true;for(let i=0;i<n;i++)if(x>>i&1){if(seen&cols[i]){ok=false;break}seen|=cols[i]}if(ok&&seen===(1n<<BigInt(rows))-1n)solutions.push(x);S.assignments++}
  S.sources++;let a=L.liveFold(rows,cols,2000000,{history:true,order:"retire"});
  if(!solutions.length){if(a.status!=="EMPTY")throw Error("archive negative");continue}
  if(a.status!=="WITNESS"||BigInt(a.count)!==BigInt(solutions.length))throw Error("archive truth");
  S.inhabited++;let q=L.historyCredit(rows,cols,a.history,2000000);
  if(q.status!=="VERIFIED")throw Error("credit open");
  for(let i=0;i<6;i++){
   let before=q.checkpoint(),delta=Array.from({length:1+rnd(3)},()=>{let e={column:rnd(n),zero:rnd(4),one:rnd(4)};if(rnd(4)===0)e.pin=rnd(2);return e});
   let Z=before.zero.slice(),O=before.one.slice(),B=before.hard.slice(),conflict=false;
   for(const e of delta){Z[e.column]+=e.zero;O[e.column]+=e.one;if(e.pin!==undefined){if(B[e.column]>=0&&B[e.column]!==e.pin)conflict=true;B[e.column]=e.pin}}
   let allowed=conflict?[]:solutions.filter(x=>B.every((b,j)=>b<0||b===(x>>j&1))),loss=x=>Z.reduce((s,z,j)=>s+((x>>j&1)?O[j]:z),0);
   let best=allowed.length?Math.min(...allowed.map(loss)):null,pr=q.candidate(delta,2000000);
   if(pr.status!==(best===null?"EMPTY":"WITNESS")||best!==null&&(pr.loss!==best||!allowed.includes(Number(pr.witness))||loss(Number(pr.witness))!==best))throw Error("candidate truth");
   if(JSON.stringify(q.checkpoint())!==JSON.stringify(before))throw Error("candidate mutated");
   S.windows++;S.lossChecks+=allowed.length;S.emptyProbes+=best===null;
   const tiny=q.observe(delta,0);if(tiny.status!=="UNKNOWN"||JSON.stringify(q.checkpoint())!==JSON.stringify(before))throw Error("atomic cap");S.atomicCaps++;
   const got=q.observe(delta,2000000);
   if(got.status!==pr.status||got.loss!==pr.loss||got.witness!==pr.witness)throw Error("committed truth");
   if(best===null){if(got.committed||JSON.stringify(q.checkpoint())!==JSON.stringify(before))throw Error("empty publication")}
   else{if(!got.committed)throw Error("commit");S.commits++;S.recomputed+=got.recomputed;S.stageScans+=a.groups}
   let saved=q.checkpoint(),rr=L.historyCredit(rows,cols,a.history,2000000,JSON.parse(JSON.stringify(saved)));
   if(rr.status!=="VERIFIED"||JSON.stringify(rr.checkpoint())!==JSON.stringify(saved))throw Error("restore");
   let current=q.candidate([],2000000),restored=rr.candidate([],2000000);if(current.witness!==restored.witness||current.loss!==restored.loss)throw Error("restore optimum");S.restores++;
  }
  let bad=q.checkpoint();bad.source[0]="0";let reject=false;try{L.historyCredit(rows,cols,a.history,2000000,bad)}catch(e){reject=true}if(!reject)throw Error("source mismatch");S.sourceRefusals++;
 }
 let cols=[1n,1n],a=L.liveFold(1,cols,100000,{history:true}),q=L.historyCredit(1,cols,a.history,100000);
 const first=q.observe([{column:0,zero:1}],100000),second=q.observe([{column:0,one:3}],100000);
 if(first.witness!=="1"||second.witness!=="2"||second.loss!==1)throw Error("winner reversal");
 const initialRows=q.rows,initialArcs=q.arcs;let repeatedWork=0;
 for(let j=0;j<4096;j++){let z=q.observe([{column:0,one:1}],100000);if(z.witness!=="2"||z.loss!==1||q.rows!==initialRows||q.arcs!==initialArcs)throw Error("persistent inventory");repeatedWork+=z.work}
 if(q.checkpoint().one[0]!==4099)throw Error("lost credit");
 const n=96,C=Array.from({length:2*n},(_,i)=>1n<<BigInt(i>>1)),large=L.liveFold(n,C,20000000,{history:true,order:"retire"}),P=L.historyCredit(n,C,large.history,20000000);
 if(P.status!=="VERIFIED"||BigInt(large.count)!==1n<<96n)throw Error("large independent archive");let local=P.observe([{column:2*48,one:1}],1000000);if(local.status!=="WITNESS"||local.loss!==0||local.recomputed!==1||local.chosen.includes(96)||!local.chosen.includes(97))throw Error("direct owner propagation");
 return {stats:S,reversal:[first.witness,second.witness],repeat:{windows:4096,rows:initialRows,arcs:initialArcs,work:repeatedWork},large:{count:large.count,rows:P.rows,arcs:P.arcs,recomputed:local.recomputed,work:local.work}}
}
module.exports={creditCampaign,historyCredit,fold,parity,ternary,campaign,ternaryCampaign,liveFold,coupled,coupledOracle,liveCampaign,continuationPartition,continuationCampaign,auditHistory,reopenHistory,rankHistory,historyCampaign,signedHistory,signedCampaign,historyPoint,replayHistoryPrefix,sourcePointCampaign,historySession,verifyHistoryCheckpoint,checkpointCampaign,pullExactOne,pullCampaign,demandCampaign};
if(require.main===module)console.log(JSON.stringify({binary:campaign(),ternary:ternaryCampaign(),live:liveCampaign(),continuation:continuationCampaign(),history:historyCampaign(),signed:signedCampaign(),sourcePoints:sourcePointCampaign(),checkpoints:checkpointCampaign(),pull:pullCampaign()},null,2));
