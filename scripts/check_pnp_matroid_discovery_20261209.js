'use strict';
// §144: Choi–Korhonen–Oum arXiv:2605.14428v2, sections 3–4.
// Standard-form and entry-graph reductions; bounded reference discovery.
// NOT the donor's FPT rank-width/refinement implementation.
function rank(rows,p,pay=()=>{}){
 const a=rows.map(r=>{pay(1+r.length);return r.slice()});let k=0;
 for(let j=0;j<(a[0]?.length??0)&&k<a.length;j++){
  let i=k;while(i<a.length&&!a[i][j]){pay();i++}pay();
  if(i===a.length)continue;
  [a[k],a[i]]=[a[i],a[k]];const inv=a[k][j];
  for(let c=j;c<a[k].length;c++){pay();a[k][c]=a[k][c]*inv%p}
  for(let h=k+1;h<a.length;h++){pay();const f=a[h][j];if(f)for(let c=j;c<a[h].length;c++){pay();a[h][c]=(a[h][c]+p*p-f*a[k][c])%p}}
  k++;
 }return k
}

function standard(ids,rowList,pay=()=>{}){
 const n=ids.length,piv=new Map(),basis=[],other=[],deps=[];
 function add(dst,src,f){for(const [i,v] of src){pay();const q=((dst.get(i)??0)+f*v)%3;if(q)dst.set(i,q);else dst.delete(i)}}
 for(let j=0;j<n;j++){
  pay();const z=new Map(),p=new Map();for(const i of rowList[ids[j]]){pay();z.set(i,1)}
  while(z.size){
   let i=Infinity;for(const q of z.keys()){pay();if(q<i)i=q}
   const f=z.get(i),old=piv.get(i);
   if(old){add(z,old.z,3-f);add(p,old.p,f)}
   else{
    // z=a_j-A_B p; normalize pivot and retain its exact basis provenance.
    const zz=new Map(),pp=new Map();add(zz,z,f);add(pp,p,3-f);pp.set(j,f);
    piv.set(i,{z:zz,p:pp});basis.push(j);break
   }
  }
  if(!z.size){other.push(j);deps.push(p)}
 }
 const D=basis.map(j=>deps.map(p=>{pay();return p.get(j)??0}));
 return {ids:ids.slice(),basis,other,D,piv}
}

function components(s,pay=()=>{}){
 const n=s.ids.length,parent=Array.from({length:n},(_,j)=>j);pay(n);
 function root(j){while(parent[j]!==j){pay();parent[j]=parent[parent[j]];j=parent[j]}pay();return j}
 for(let i=0;i<s.basis.length;i++)for(let j=0;j<s.other.length;j++){pay();if(s.D[i][j]){const a=root(s.basis[i]),b=root(s.other[j]);if(a!==b)parent[b]=a}}
 const groups=new Map(),index=new Map();for(let j=0;j<n;j++){pay();const r=root(j);if(!groups.has(r))groups.set(r,{ids:[],basis:[],other:[],bi:[],oi:[]});const g=groups.get(r);index.set(j,{g,local:g.ids.length});g.ids.push(s.ids[j])}
 s.basis.forEach((v,i)=>{pay();const {g,local}=index.get(v);g.basis.push(local);g.bi.push(i)});
 s.other.forEach((v,j)=>{pay();const {g,local}=index.get(v);g.other.push(local);g.oi.push(j)});
 return [...groups.values()].map(g=>({ids:g.ids,basis:g.basis,other:g.other,D:g.bi.map(i=>g.oi.map(j=>{pay();return s.D[i][j]}))}))
}

function cutWidth(s,I,pay=()=>{}){
 const {basis,other,D}=s;
 const b=[[],[]],o=[[],[]];
 basis.forEach((j,i)=>{pay();b[Number((I>>BigInt(j))&1n)].push(i)});
 other.forEach((j,i)=>{pay();o[Number((I>>BigInt(j))&1n)].push(i)});
 const block=(r,c)=>r.map(i=>c.map(j=>{pay();return D[i][j]}));
 return rank(block(b[0],o[1]),3,pay)+rank(block(b[1],o[0]),3,pay)
}

function entryGraph(s,pay=()=>{}){
 const n=s.ids.length,vertices=s.ids.map((_,i)=>({column:i,color:0})),edges=[],aux=new Map();
 function leaf(i,c){const key=i+":"+c;if(!aux.has(key)){pay();aux.set(key,vertices.length);vertices.push({column:i,color:c});edges.push([i,vertices.length-1])}return aux.get(key)}
 for(let i=0;i<s.basis.length;i++)for(let j=0;j<s.other.length;j++){pay();const c=s.D[i][j];if(c)edges.push([leaf(s.basis[i],c),leaf(s.other[j],c)])}
 return {vertices,edges,n}
}

function projectEntryTree(s,g,tree,pay=()=>{}){
 const seen=new Set();
 function walk(t){pay();if(Number.isSafeInteger(t)){if(t<0||t>=g.vertices.length||seen.has(t))throw Error("entry tree leaf");seen.add(t);return t<g.n?s.ids[t]:null}
 if(!Array.isArray(t)||t.length!==2)throw Error("entry tree node");
 const a=walk(t[0]),b=walk(t[1]);return a===null?b:b===null?a:[a,b]}
 const z=walk(tree);if(seen.size!==g.vertices.length)throw Error("entry tree incomplete");return z
}

function discover(ids,rowList,k,pay=()=>{},maxExact=12,retain=false){
 if(!ids.length)return {status:"UNKNOWN"};
 const s=standard(ids,rowList,pay),parts=components(s,pay);
 let cuts=0,states=0,exactUsed=false;
 function solve(s){
  const n=s.ids.length,all=(1n<<BigInt(n))-1n,cache=new Map(),memo=new Map(),ids=s.ids;
  function width(x){pay();let y=all^x;if(y<x)x=y;if(!cache.has(x)){cache.set(x,cutWidth(s,x,pay));cuts++}return cache.get(x)}
  function leaf(x){let j=0;while(x>1n){pay();x>>=1n;j++}return ids[j]}
  function exact(x){pay();if(memo.has(x))return memo.get(x);
   let z=null;if(width(x)<=k){if(!(x&(x-1n)))z=leaf(x);else{const first=x&-x;for(let l=(x-1n)&x;l;l=(l-1n)&x){pay();if(!(l&first))continue;const a=exact(l);if(a===null)continue;const b=exact(x^l);if(b!==null){z=[a,b];break}}}}
   memo.set(x,z);states++;return z
  }
  let p=ids.map((v,j)=>({mask:1n<<BigInt(j),tree:v,size:1}));pay(n);
  if(p.some(x=>width(x.mask)>k))return {status:"WIDTH_GT",reason:"singleton"};
  while(p.length>1){
   let best=null;for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++){
    pay();const a=p[i],b=p[j],m=a.mask|b.mask,d=width(m),size=a.size+b.size;
    if(d<=k&&(!best||d<best.d||d===best.d&&size<best.size))best={i,j,m,d,size}
   }
   if(!best)break;
   const {i,j,m,size}=best,a=p[i],b=p[j];pay(p.length);p.splice(j,1);p.splice(i,1,{mask:m,tree:[a.tree,b.tree],size})
  }
  if(p.length===1)return {status:"TREE",tree:p[0].tree};
  if(n>maxExact)return {status:"UNKNOWN"};
  exactUsed=true;const tree=exact(all);return tree===null?{status:"WIDTH_GT",reason:"complete subset recurrence"}:{status:"TREE",tree}
 }
 const trees=[];for(const part of parts){pay();const z=solve(part);if(z.status!=="TREE")return {...z,cuts,states,components:parts.length};trees.push(z.tree)}
 function combine(l,r){pay();if(r-l===1)return trees[l];const m=(l+r)>>1;return [combine(l,m),combine(m,r)]}
 return {status:"TREE",tree:combine(0,trees.length),method:(parts.length>1?"components+":"")+(exactUsed?"subset recurrence":"coalescence"),cuts,states,components:parts.length,...(retain?{projection:{s,parts}}:{})}
}

// §146: target projection through the same standardization, not a new
// independent component solve. Return null for non-Boolean/disjoint labels.
function projectComponents(plan,rows,rowList,pay=()=>{}){
 const {s,parts}=plan,z=new Map(),coeff=new Map(),owner=new Map();
 function add(dst,src,f){for(const [i,v] of src){pay();let t=((dst.get(i)??0)+f*v)%3;if(t)dst.set(i,t);else dst.delete(i)}}
 for(const r of rows){pay();z.set(r,1)}
 while(z.size){
  let i=Infinity;for(const j of z.keys()){pay();if(j<i)i=j}
  const old=s.piv.get(i);if(!old)return null;
  const f=z.get(i);add(z,old.z,3-f);add(coeff,old.p,f)
 }
 const labels=parts.map(()=>new Map());
 for(let i=0;i<parts.length;i++)for(const v of parts[i].ids){pay();owner.set(v,i)}
 for(const [j,f] of coeff){pay();const v=s.ids[j],i=owner.get(v);if(i===undefined)throw Error("projection owner");
  for(const r of rowList[v]){pay();const a=labels[i],t=((a.get(r)??0)+f)%3;if(t)a.set(r,t);else a.delete(r)}
 }
 const target=new Set(rows),seen=new Set(),out=[];
 for(let i=0;i<parts.length;i++){
  let rr=[];for(const [r,f] of labels[i]){pay();if(f!==1||!target.has(r)||seen.has(r))return null;seen.add(r);rr.push(r)}
  out.push({ids:parts[i].ids,rows:rr})
 }
 return seen.size===target.size?out:null
}

function projectionTest(){
 let seed=146,tests=0,positive=0,negative=0,rejected=0,sharedRows=0,cacheCases=0;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function count(cols,mask,t){
  let n=0;for(let x=mask;;x=(x-1)&mask){let seen=0,ok=true;for(let i=0;i<cols.length;i++)if(x&(1<<i)){
   if(seen&cols[i]){ok=false;break}seen|=cols[i]}
   if(ok&&seen===t)n++;if(!x)break
  }return n
 }
 for(let trial=0;trial<180;trial++){
  const m=2+rnd(6),n=2+rnd(7),ids=Array.from({length:n},(_,i)=>i+1),cols=ids.map(()=>1+rnd((1<<m)-1)),rowList={};
  for(let i=0;i<n;i++)rowList[ids[i]]=Array.from({length:m},(_,j)=>j).filter(j=>cols[i]&(1<<j));
  const s=standard(ids,rowList),parts=components(s),plan={s,parts},memo=new Map();
  for(let q=0;q<40;q++){
   const mask=rnd(1<<n),target=rnd(1<<m),rows=Array.from({length:m},(_,j)=>j).filter(j=>target&(1<<j));
   const result=projectComponents(plan,rows,rowList),expected=count(cols,mask,target);
   let observed=0;
   if(result){observed=1;for(const p of result){
    const t=p.rows.reduce((a,j)=>a|(1<<j),0),a=p.ids.reduce((a,v)=>a|(1<<(v-1)),0)&mask;
    const eligible=cols.reduce((acc,c,i)=>acc|((a&(1<<i))&&!(c&~t)?1<<i:0),0);
    const key=eligible+":"+t,v=count(cols,eligible,t);
    if(memo.has(key)){if(memo.get(key)!==v)throw Error("projection cache");cacheCases++}else memo.set(key,v);
    observed*=v
   }}else rejected++;
   if(observed!==expected)throw Error("component exact factor count "+JSON.stringify({cols,mask,target,observed,expected}));
   if(expected)positive++;else negative++;tests++;
  }
  for(let i=0;i<parts.length;i++)for(let j=i+1;j<parts.length;j++){
   const a=parts[i].ids.reduce((a,v)=>a|cols[v-1],0),b=parts[j].ids.reduce((a,v)=>a|cols[v-1],0);
   if(a&b)sharedRows++;
  }
 }
 // A direct-sum of two singleton columns that share an original row:
 // t=(0,1,1) is outside their span. Three independent columns
 // sharing a row can instead cancel that row in F3 despite integer overlap.
 const ids=[1,2],rowList={1:[0,1],2:[0,2]},s=standard(ids,rowList),parts=components(s);
 if(projectComponents({s,parts},[1,2],rowList)!==null)throw Error("overlapping components false acceptance");
 const id3=[1,2,3],r3={1:[0,1],2:[0,2],3:[0,3]},s3=standard(id3,r3),p3=components(s3);
 if(p3.length!==3||projectComponents({s:s3,parts:p3},[1,2,3],r3)!==null)throw Error("F3 triple overlap false acceptance");
 return {tests,positive,negative,rejected,sharedRows,cacheCases}
}

function selfTest(){
 let seed=143,nChecks=0,graphs=0,trees=0,neg=0,minor=0;const ck=(b,m)=>{if(!b)throw Error(m)};
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 // Independent column-elimination oracle, not the standard-form reducer.
 function oracle(cols){const piv=new Map();for(let x of cols){x=x.slice();for(let j=0;j<x.length;j++){if(!x[j])continue;const old=piv.get(j);if(!old){const f=x[j];piv.set(j,x.map(c=>c*f%3));break}const f=x[j];x=x.map((c,i)=>(c+9-f*old[i])%3)}}return piv.size}
 for(let t=0;t<100;t++){
  const n=2+rnd(7),m=1+rnd(8),ids=Array.from({length:n},(_,j)=>j+10),rows={},cols=ids.map(()=>Array.from({length:m},()=>rnd(7)<3?1:0));
  ids.forEach((v,j)=>rows[v]=cols[j].flatMap((c,i)=>c?[i]:[]));const s=standard(ids,rows),g=entryGraph(s),all=(1<<n)-1;
  const d=x=>oracle(cols.filter((_,j)=>x&(1<<j)))+oracle(cols.filter((_,j)=>!(x&(1<<j))))-oracle(cols);
  for(let x=0;x<=all;x++){ck(cutWidth(s,BigInt(x))===d(x),"cut equality");nChecks++;
   const L=g.vertices.flatMap((v,i)=>x&(1<<v.column)?[i]:[]),R=g.vertices.flatMap((v,i)=>x&(1<<v.column)?[]:[i]),edges=new Set(g.edges.flatMap(([a,b])=>[a+":"+b,b+":"+a]));
   const r=rank(L.map(i=>R.map(j=>Number(edges.has(i+":"+j)))),2);ck(r<=2*(3**d(x)-1),"aligned entry rank bound");graphs++;
   const keep=all^1,sub=ids.slice(1),ss=standard(sub,rows);ck(cutWidth(ss,BigInt((x&keep)>>1))<=d(x),"deletion monotonicity");minor++;
  }
  for(let k=0;k<=3;k++){const z=discover(ids,rows,k,()=>{},12);
   function exhaustive(x){if(d(x)>k)return false;if(!(x&(x-1)))return true;const b=x&-x;for(let y=(x-1)&x;y;y=(y-1)&x)if((y&b)&&exhaustive(y)&&exhaustive(x^y))return true;return false}
   const possible=exhaustive(all);ck((z.status==="TREE")===possible,"exact width discovery");
   if(possible){let used=0;function visit(t){let x;if(Number.isInteger(t)){const i=ids.indexOf(t);ck(i>=0&&!(used&(1<<i)),"leaf");used|=1<<i;x=1<<i}else{x=visit(t[0])|visit(t[1])}ck(d(x)<=k,"tree width");return x}ck(visit(z.tree)===all&&used===all,"tree coverage");trees++}else{ck(z.status==="WIDTH_GT","negative status");neg++}
  }
  const leaves=g.vertices.map((_,i)=>i),combine=a=>a.length===1?a[0]:[combine(a.slice(0,a.length>>1)),combine(a.slice(a.length>>1))];
  const p=projectEntryTree(s,g,combine(leaves)),flat=t=>Array.isArray(t)?flat(t[0]).concat(flat(t[1])):[t];ck(flat(p).join()===ids.join(),"entry projection");
 }
 return {cutEqualities:nChecks,entryBounds:graphs,minorChecks:minor,verifiedTrees:trees,verifiedWidthRefusals:neg,entryProjections:100}
}

function productiveRankReduction(ids,rowList,cut,cap=1000000,terminalOnly=false){
 if(!Number.isSafeInteger(cap)||cap<0)throw RangeError("cap");
 const stop=Symbol(),active=new Set(ids),target=new Set(),chosen=new Set(),steps=[],source=new Map(),posting=new Map(),degree=new Map(),queue=[];
 let left=cap,updates=0,degreeReads=0;
 const pay=(k=1)=>{if(!Number.isSafeInteger(k)||k<0)throw Error("charge");if(k>left)throw stop;left-=k};
 const out=(status,more={})=>({status,work:cap-left,steps,chosen:[...chosen],active:[...active],remainingRows:[...target],ledger:{updates,degreeReads},...more});
 if(active.size!==ids.length||ids.some(v=>!Number.isSafeInteger(v))||[...cut].some(v=>!active.has(v)))throw Error("columns");
 try{
  pay(1+ids.length);
  for(const v of ids){
   let q=rowList[v];
   if(!Array.isArray(q)||q.some(j=>!Number.isSafeInteger(j)||j<0)||new Set(q).size!==q.length)throw Error("rows");
   source.set(v,q.slice().sort((a,b)=>a-b));pay(q.length);
   for(const j of q){pay(2);target.add(j);if(!posting.has(j))posting.set(j,new Set());posting.get(j).add(v)}
  }
  for(const j of target){pay();let d=posting.get(j).size;degree.set(j,d);if(d<=1)queue.push(j)}
  const width=()=>{let vs=[...active];if(vs.length<2)return 0;const rows={};for(const v of vs){rows[v]=source.get(v).filter(j=>target.has(j));pay(1+source.get(v).length)}let S=standard(vs,rows,pay),I=vs.reduce((m,v,i)=>cut.has(v)?m|1n<<BigInt(i):m,0n);return cutWidth(S,I,pay)};
  let rankBefore=null;
  const beforeStep=()=>{if(terminalOnly==="plain"||terminalOnly==="phase"||terminalOnly==="pivot")return null;if(!terminalOnly)return width();if(rankBefore===null)rankBefore=width();return null};
  const afterStep=b=>{if(terminalOnly)return null;let a=width();if(a>b)throw Error("minor monotonicity");return a};
  // Each surviving original row has an exact current posting and degree.
  // Decrement once per removed column incidence; retain reversible deltas.
  function drop(v,deltas,removed){
   if(!active.delete(v))return;
   removed.push(v);pay();
   for(const j of source.get(v)){
    if(!target.has(j))continue;
    pay(2);const p=posting.get(j);
    if(!p.delete(v))throw Error("posting ledger");
    const before=degree.get(j),after=before-1;
    if(after!==p.size)throw Error("degree ledger");
    degree.set(j,after);deltas.push([j,v,before,after]);updates++;
    if(after<=1)queue.push(j);
   }
  }
  function post(kind,v,representative,before,retired,removed,deltas){
   let after=afterStep(before);
   steps.push({kind,column:v,representative,before,after,rankDrop:terminalOnly?null:before-after,
     retiredRows:retired,removedColumns:removed,degreeDeltas:deltas});
  }
  while(true){
   // Queue entries may be stale; the authoritative degree and posting
   // are checked before selecting a compulsory original column.
   let forced=null;
   while(queue.length){
    const j=queue.pop();pay();if(!target.has(j))continue;
    const d=degree.get(j);degreeReads++;
    if(d===0)return out("EMPTY",{reason:"uncovered original row"});
    if(d===1){forced=posting.get(j).values().next().value;break}
   }
   if(forced!==null){
    const before=beforeStep(),retired=source.get(forced).slice(),removed=[],deltas=[];
    for(const j of retired){pay();if(!target.delete(j))throw Error("forced overlap")}
    // The union of postings of the retired rows is exactly the set
    // of original columns incompatible with the forced selection.
    const conflicts=new Set();
    for(const j of retired)for(const u of posting.get(j)){pay();conflicts.add(u)}
    for(const u of conflicts)drop(u,deltas,removed);
    chosen.add(forced);
    post("forced",forced,null,before,retired,removed,deltas);
    continue
   }
   // No forced rows. In one charged sweep collapse all identical active
   // supports; each representative remains in original insertion order.
   const seen=new Map(),duplicates=[],empties=[];
   for(const v of active){
    const q=source.get(v);pay(1+q.length);
    const key=q.filter(j=>target.has(j)).join(",");
    if(!key)empties.push(v);
    else if(seen.has(key))duplicates.push([v,seen.get(key)]);
    else seen.set(key,v);
   }
   if((terminalOnly==="phase"||terminalOnly==="pivot")&&!duplicates.length&&!empties.length){
    // Degree-two rows impose x_u = 1 - x_v on the ORIGINAL binary
    // cover. A connected bipartite component therefore has precisely
    // two phase assignments. In "pivot" mode, an original higher-degree
    // row entirely supported inside the component can compel one phase
    // when its two side-counts are (1, k!=1).
    const color=new Map();let chosenPhase=null,phaseKind=null;
    for(const seed of active){
     if(color.has(seed))continue;
     const todo=[seed],component=[seed];color.set(seed,0);
     let closed=true,bipartite=true;
     for(let h=0;h<todo.length;h++){
      const v=todo[h];pay(1+source.get(v).length);
      for(const j of source.get(v)){
       if(!target.has(j)||degree.get(j)!==2){closed=false;continue}
       for(const u of posting.get(j)){
        pay();if(u===v)continue;
        if(!color.has(u)){color.set(u,1-color.get(v));todo.push(u);component.push(u)}
        else if(color.get(u)===color.get(v))bipartite=false;
       }
      }
     }
     if(!bipartite||component.length<3)continue;
     let phase=null;
     if(closed&&terminalOnly==="phase")phase=0;
     if(!closed&&terminalOnly==="pivot"){
      const members=new Set(component),scanned=new Set();
      for(const v of component){
       for(const j of source.get(v)){
        pay();if(!target.has(j)||degree.get(j)<3||scanned.has(j))continue;
        scanned.add(j);let a=0,b=0,contained=true;
        for(const u of posting.get(j)){
         pay();if(!members.has(u)){contained=false;break}
         if(color.get(u)===0)a++;else b++;
        }
        if(contained&&((a===1)!==(b===1))){
         phase=a===1?0:1;break
        }
       }
       if(phase!==null)break
      }
     }
     if(phase===null)continue;
     const selection=component.filter(v=>color.get(v)===phase),
           seenRows=new Set();
     let disjoint=true;
     for(const v of selection)for(const j of source.get(v)){
      pay();if(!target.has(j)||seenRows.has(j))disjoint=false;
      seenRows.add(j)
     }
     // If the compelled phase conflicts on a different nonlinear row,
     // no complete source witness can exist; do NOT publish an empty
     // proof from the phase test. Leave this to the original receiver.
     if(!disjoint)continue;
     chosenPhase=selection;phaseKind=closed?"phase":"phase-pivot";break
    }
    if(chosenPhase){
     for(const v of chosenPhase){
      if(!active.has(v))throw Error("phase overlap");
      const support=source.get(v),retired=support.slice(),removed=[],deltas=[];
      for(const j of retired){pay();if(!target.delete(j))throw Error("phase row overlap")}
      const conflicts=new Set();
      for(const j of retired)for(const u of posting.get(j)){pay();conflicts.add(u)}
      for(const u of conflicts)drop(u,deltas,removed);
      chosen.add(v);
      post(phaseKind,v,null,null,retired,removed,deltas)
     }
     continue
    }
   }
   if(!duplicates.length&&!empties.length)break;
   // Empty columns can never contribute to a positive exact cover.
   for(const v of empties){
    const before=beforeStep(),removed=[],deltas=[];
    drop(v,deltas,removed);post("empty-column",v,null,before,[],removed,deltas);
   }
   for(const [v,u] of duplicates){
    if(!active.has(v))continue;
    const before=beforeStep(),removed=[],deltas=[];
    drop(v,deltas,removed);post("duplicate",v,u,before,[],removed,deltas);
   }
  }
  if(terminalOnly&&terminalOnly!=="plain"&&terminalOnly!=="phase"&&terminalOnly!=="pivot"&&rankBefore!==null){
   let rankAfter=width();if(rankAfter>rankBefore)throw Error("minor monotonicity");
   return out(target.size?"RESIDUAL":"WITNESS",{rankBefore,rankAfter,totalRankDrop:rankBefore-rankAfter})
  }
  return out(target.size?"RESIDUAL":"WITNESS");
 }catch(e){if(e===stop)return out("UNKNOWN",{reason:"budget"});throw e}
}

function reverseProductiveLedger(ids,rowList,result){
 // Independent restoration check: inverse degree transitions and column
 // removals reconstruct the initial unconditioned source postings.
 if(result.status==="UNKNOWN")return {status:"UNKNOWN"};
 const active=new Set(result.active),target=new Set(result.remainingRows),
  postings=new Map(),degree=new Map();
 const source=new Map(ids.map(v=>[v,new Set(rowList[v])]));
 for(const j of new Set(ids.flatMap(v=>rowList[v])))postings.set(j,new Set());
 for(const v of active)for(const j of source.get(v))if(target.has(j))postings.get(j).add(v);
 for(const j of target)degree.set(j,postings.get(j).size);
 let checks=0;
 for(const step of result.steps.slice().reverse()){
  for(const j of step.retiredRows){if(target.has(j))throw Error("retirement inverse");target.add(j)}
  for(const v of step.removedColumns){if(active.has(v))throw Error("column inverse");active.add(v)}
  for(const [j,v,before,after] of step.degreeDeltas.slice().reverse()){
   if(degree.get(j)!==after)throw Error("degree inverse postcondition");
   degree.set(j,before);postings.get(j).add(v);checks++;
  }
  // Rows retired during this event have been restored, but did not
  // receive degree deltas. Rebuild their exact postings from active.
  for(const j of step.retiredRows){const p=postings.get(j);p.clear();for(const v of active)if(source.get(v).has(j))p.add(v);degree.set(j,p.size)}
 }
 const want=new Set(ids.flatMap(v=>rowList[v]));
 if(active.size!==ids.length||target.size!==want.size||[...want].some(j=>!target.has(j)||degree.get(j)!==postings.get(j).size))throw Error("original source inverse");
 return {status:"PASS",reversed:result.steps.length,degreeDeltas:checks}
}
function productiveRankCampaign(){
 let seed=3691213;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let stats={cases:0,assignments:0,inhabited:0,forced:0,duplicate:0,strictDrops:0,completed:0,refusals:0,none:0,reverseAudits:0,reverseDeltas:0};
 function truth(ids,rows,want){let count=0,witness=null,n=ids.length;for(let mask=0;mask<2**n;mask++){
  let cover=new Set(),ok=true;for(let i=0;i<n;i++)if(mask>>i&1){for(let j of rows[ids[i]]){if(cover.has(j)){ok=false;break}cover.add(j)}if(!ok)break}
  if(ok&&cover.size===want.size&&[...want].every(j=>cover.has(j))){count++;witness ??=ids.filter((_,i)=>mask>>i&1)}
 }return {count,witness}}
 for(let t=0;t<1200;t++){
  const n=2+rnd(7),m=1+rnd(7),ids=Array.from({length:n},(_,i)=>i+1),rows={};
  for(let i of ids)rows[i]=Array.from({length:m},(_,j)=>j).filter(()=>rnd(5)<2);
  if(t%3===0&&n>2)rows[ids[n-1]]=rows[ids[0]].slice();
  const want=new Set(ids.flatMap(i=>rows[i])),cut=new Set(ids.filter(()=>rnd(2))),z=productiveRankReduction(ids,rows,cut,1000000);
  if(z.status==="UNKNOWN")throw Error("campaign budget");
  const ref=truth(ids,rows,want),residual=truth(z.active,rows,new Set(z.remainingRows));
  if(Boolean(ref.count)!==Boolean(residual.count)||z.status==="WITNESS"&&!ref.count)throw Error("productive source preservation");
  if(residual.witness){let x=[...z.chosen,...residual.witness],cover=new Set();for(let i of x)for(let j of rows[i]){if(cover.has(j))throw Error("reopening overlap");cover.add(j)}
   if(cover.size!==want.size||[...want].some(j=>!cover.has(j)))throw Error("original reopening")}
  if(z.steps.some(e=>e.after>e.before))throw Error("rank");
  const inverse=reverseProductiveLedger(ids,rows,z);if(inverse.status!=="PASS")throw Error("reversed source");stats.reverseAudits++;stats.reverseDeltas+=inverse.degreeDeltas;
  for(let cap of [0,1,2,5,20]){let q=productiveRankReduction(ids,rows,cut,cap);if(q.work>cap)throw Error("cap");if(q.status==="UNKNOWN")stats.refusals++}
  stats.cases++;stats.assignments+=2**n;stats.inhabited+=!!ref.count;stats.forced+=z.steps.filter(x=>x.kind==="forced").length;stats.duplicate+=z.steps.filter(x=>x.kind==="duplicate").length;stats.strictDrops+=z.steps.filter(x=>x.rankDrop>0).length;stats.completed+=z.status==="WITNESS";stats.none+=!z.steps.length;
 }
 const ids=[1,2,3,4],rows={1:[0,1],2:[0,1],3:[1,2],4:[2]},z=productiveRankReduction(ids,rows,new Set([1,3]),1000000);
 if(z.steps[0].kind!=="duplicate"||z.steps[0].rankDrop!==1||z.status!=="WITNESS")throw Error("strict rank drop control");
 return stats
}


function phaseProductiveCampaign(){
 let seed=137369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const results={random:0,truthAssignments:0,inhabited:0,phaseChosen:0,phaseCases:0,oddRefused:0,evenSolved:0,reverseAudits:0,chargedRefusals:0};
 function count(ids,rowList,target){let sat=false;for(let bits=0;bits<2**ids.length;bits++){
  let seen=new Set(),valid=true;
  for(let i=0;i<ids.length;i++)if(bits>>i&1)for(let j of rowList[ids[i]]){if(seen.has(j)){valid=false;break}seen.add(j)}
  if(valid&&seen.size===target.size&&[...target].every(j=>seen.has(j)))sat=true;
  results.truthAssignments++;
 }return sat}
 function check(ids,rows,cap,expect=null){
  const target=new Set(ids.flatMap(v=>rows[v])),base=count(ids,rows,target),cut=new Set(ids.filter(v=>v%2));
  const out=productiveRankReduction(ids,rows,cut,cap,"phase");
  if(out.status==="UNKNOWN"){results.chargedRefusals++;if(out.work>cap)throw Error("phase cap");return}
  if(out.status==="WITNESS"&&!base)throw Error("phase wrong witness");
  if(out.status==="EMPTY"&&base)throw Error("phase false empty");
  let residual=count(out.active,rows,new Set(out.remainingRows));
  if(base!==residual)throw Error("phase equisatisfiability");
  if(residual){
   let solution=null;
   for(let bits=0;bits<2**out.active.length;bits++){
    let selected=[...out.chosen,...out.active.filter((_,i)=>bits>>i&1)],seen=new Set(),ok=true;
    for(let v of selected)for(let j of rows[v]){if(seen.has(j))ok=false;seen.add(j)}
    if(ok&&seen.size===target.size&&[...target].every(j=>seen.has(j))){solution=selected;break}
   }
   if(!solution)throw Error("phase original reopen");
  }
  if(expect!==null&&out.status!==expect)throw Error("phase control");
  const audit=reverseProductiveLedger(ids,rows,out);
  if(audit.status!=="PASS")throw Error("phase reverse");
  results.reverseAudits++;results.phaseChosen+=out.steps.filter(x=>x.kind==="phase").length;
  results.phaseCases+=out.steps.some(x=>x.kind==="phase");
  return out
 }
 for(let t=0;t<500;t++){
  let n=2+rnd(7),m=2+rnd(7),ids=Array.from({length:n},(_,j)=>j+1),rows={};
  for(let v of ids)rows[v]=Array.from({length:m},(_,j)=>j).filter(()=>rnd(5)<2);
  let x=check(ids,rows,1000000);results.random++;results.inhabited+=x?.status==="WITNESS";
  if(t%5===0)check(ids,rows,2);
 }
 for(let n of [4,6,8,10]){let ids=Array.from({length:n},(_,j)=>j+1),rows={};for(let v of ids)rows[v]=[(v+n-2)%n,(v-1)%n];
  const x=check(ids,rows,1000000,"WITNESS");if(!x.steps.some(s=>s.kind==="phase"))throw Error("even phase not acquired");results.evenSolved++;
 }
 results.large=[];
 for(const n of [16,32,64,128]){
  const ids=Array.from({length:n},(_,j)=>j+1),rows={};
  for(const v of ids)rows[v]=[(v+n-2)%n,(v-1)%n];
  const cut=new Set(ids.filter(v=>v%2));
  const ordinary=productiveRankReduction(ids,rows,cut,500000,"plain"),
        z=productiveRankReduction(ids,rows,cut,500000,"phase");
  if(ordinary.status!=="RESIDUAL"||z.status!=="WITNESS"||z.chosen.length!==n/2)throw Error("large phase cycle");
  const cover=new Set();for(const v of z.chosen)for(const j of rows[v]){if(cover.has(j))throw Error("large phase overlap");cover.add(j)}
  if(cover.size!==n||reverseProductiveLedger(ids,rows,z).status!=="PASS")throw Error("large phase replay");
  results.large.push({n,ordinaryWork:ordinary.work,phaseWork:z.work,phaseSelected:z.chosen.length});
 }
 for(let n of [3,5,7]){let ids=Array.from({length:n},(_,j)=>j+1),rows={};for(let v of ids)rows[v]=[(v+n-2)%n,(v-1)%n];
  let x=check(ids,rows,1000000);if(x.status==="WITNESS")throw Error("odd cycle accepted");results.oddRefused++;
 }
 return results
}

function highDegreePhaseCampaign(){
 let seed=913369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const stats={random:0,assignments:0,inhabited:0,phasePivots:0,pivotCases:0,reverseAudits:0,smallCaps:0,positiveControls:[],negativeControls:[],large:[]};
 function exact(ids,rows){
  const target=new Set(ids.flatMap(v=>rows[v])),n=ids.length;
  let sat=false,witness=null;
  if(n>16)throw Error("exhaustive only small");
  for(let bits=0;bits<2**n;bits++){
   let used=new Set(),valid=true,chosen=[];
   for(let i=0;i<n;i++)if(bits>>i&1){
    chosen.push(ids[i]);
    for(const j of rows[ids[i]]){if(used.has(j)){valid=false;break}used.add(j)}
    if(!valid)break
   }
   if(valid&&used.size===target.size&&[...target].every(j=>used.has(j))){sat=true;witness??=chosen}
   stats.assignments++;
  }
  return {sat,witness,target}
 }
 function check(ids,rows,brute=true){
  const target=new Set(ids.flatMap(v=>rows[v])),q=productiveRankReduction(ids,rows,new Set(ids.filter((_,i)=>i%2===0)),1000000,"pivot");
  if(q.status==="UNKNOWN")throw Error("unexpected budget");
  const audit=reverseProductiveLedger(ids,rows,q);
  if(audit.status!=="PASS")throw Error("inverse phase pivot");
  stats.reverseAudits++;
  let source=brute?exact(ids,rows):null;
  if(source&&q.status==="WITNESS"&&!source.sat)throw Error("invalid witness");
  if(source&&q.status==="EMPTY"&&source.sat)throw Error("false empty");
  let residual=null;
  if(brute){
   residual=exact(q.active,rows);
   // The original selected columns retire original rows; residual
   // enumeration must target exactly the still-uncovered coordinates.
   let sat=false;
   for(let bits=0;bits<2**q.active.length;bits++){
    const selected=[...q.chosen,...q.active.filter((_,i)=>bits>>i&1)],used=new Set();
    let ok=true;
    for(const v of selected)for(const j of rows[v]){if(used.has(j))ok=false;used.add(j)}
    if(ok&&used.size===target.size&&[...target].every(j=>used.has(j)))sat=true
    stats.assignments++
   }
   if(sat!==source.sat)throw Error("phase productive equivalence");
  }
  if(q.status==="WITNESS"){
   let used=new Set();
   for(const v of q.chosen)for(const j of rows[v]){if(used.has(j))throw Error("phase overlap");used.add(j)}
   if(used.size!==target.size||[...target].some(j=>!used.has(j)))throw Error("original phase full cover")
  }
  stats.phasePivots+=q.steps.filter(x=>x.kind==="phase-pivot").length;
  stats.pivotCases+=q.steps.some(x=>x.kind==="phase-pivot");
  for(const cap of [0,1,2,5,20]){
   let z=productiveRankReduction(ids,rows,new Set(),cap,"pivot");
   if(z.work>cap)throw Error("cap overflow");stats.smallCaps+=z.status==="UNKNOWN"
  }
  return q
 }
 for(let i=0;i<400;i++){
  const n=3+rnd(6),m=2+rnd(7),ids=Array.from({length:n},(_,j)=>j+1),rows={};
  for(const v of ids)rows[v]=Array.from({length:m},(_,j)=>j).filter(()=>rnd(6)<2);
  const original=exact(ids,rows);stats.inhabited+=original.sat;
  check(ids,rows,true);stats.random++
 }
 for(const n of [4,6,8,10,12]){
  const ids=Array.from({length:n},(_,j)=>j+1),rows={};
  for(const v of ids)rows[v]=[(v+n-2)%n,(v-1)%n];
  rows[1].push(n);rows[2].push(n);rows[3].push(n);
  const q=check(ids,rows,true);
  if(q.status!=="WITNESS"||q.steps.filter(x=>x.kind==="phase-pivot").length!==n/2)throw Error("pivot ring control");
  stats.positiveControls.push({n,work:q.work,phase:q.steps.filter(x=>x.kind==="phase-pivot").length})
 }
 for(const n of [4,6,8]){
  const ids=Array.from({length:n},(_,j)=>j+1),rows={};
  for(const v of ids)rows[v]=[(v+n-2)%n,(v-1)%n];
  // A high-degree row with three same-colour vertices has 3 or 0,
  // never exactly one, and must NOT force a witness.
  for(const v of [1,3,5].filter(v=>v<=n))rows[v].push(n);
  const q=check(ids,rows,true);
  if(q.status==="WITNESS")throw Error("adverse high-degree row");
  stats.negativeControls.push({n,status:q.status,pivot:q.steps.some(x=>x.kind==="phase-pivot")})
 }
 for(const n of [16,32,64,128]){
  const ids=Array.from({length:n},(_,j)=>j+1),rows={};
  for(const v of ids)rows[v]=[(v+n-2)%n,(v-1)%n];
  for(const v of [1,2,3])rows[v].push(n);
  let old=productiveRankReduction(ids,rows,new Set(),"plain"==="plain"?500000:500000,"plain");
  let got=productiveRankReduction(ids,rows,new Set(),500000,"pivot");
  if(old.status!=="RESIDUAL"||got.status!=="WITNESS"||got.chosen.length!==n/2||reverseProductiveLedger(ids,rows,got).status!=="PASS")throw Error("growing pivot");
  const target=new Set(ids.flatMap(v=>rows[v])),used=new Set();
  for(const v of got.chosen)for(const j of rows[v]){if(used.has(j))throw Error("growing overlap");used.add(j)}
  if(used.size!==target.size)throw Error("growing target");
  stats.large.push({n,baselineStatus:old.status,baselineWork:old.work,pivotWork:got.work,selected:got.chosen.length})
 }
 return stats
}

module.exports={standard,components,cutWidth,entryGraph,projectEntryTree,discover,projectComponents,projectionTest,selfTest,productiveRankReduction,reverseProductiveLedger,productiveRankCampaign,phaseProductiveCampaign,highDegreePhaseCampaign};
if(require.main===module)console.log(JSON.stringify(selfTest(),null,2));
