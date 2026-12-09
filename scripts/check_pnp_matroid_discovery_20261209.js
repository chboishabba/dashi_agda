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
 const n=ids.length,rows=new Map();
 for(let j=0;j<n;j++)for(const r of rowList[ids[j]]){pay();if(!rows.has(r)){pay(n);rows.set(r,Array(n).fill(0))}rows.get(r)[j]=1}
 const a=[...rows.values()],basis=[];let k=0;
 for(let j=0;j<n&&k<a.length;j++){
  let i=k;while(i<a.length&&!a[i][j]){pay();i++}pay();
  if(i===a.length)continue;
  [a[k],a[i]]=[a[i],a[k]];const inv=a[k][j];
  for(let c=0;c<n;c++){pay();a[k][c]=a[k][c]*inv%3}
  for(let h=0;h<a.length;h++)if(h!==k){pay();const f=a[h][j];if(f)for(let c=0;c<n;c++){pay();a[h][c]=(a[h][c]+9-f*a[k][c])%3}}
  basis.push(j);k++;
 }
 const bs=new Set(basis),other=[];for(let j=0;j<n;j++){pay();if(!bs.has(j))other.push(j)}
 const D=basis.map((_,i)=>other.map(j=>{pay();return a[i][j]}));
 return {ids:ids.slice(),basis,other,D}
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

function discover(ids,rowList,k,pay=()=>{},maxExact=12){
 if(!ids.length)return {status:"UNKNOWN"};
 const s=standard(ids,rowList,pay),n=ids.length,all=(1n<<BigInt(n))-1n,cache=new Map(),memo=new Map();
 function width(x){pay();let y=all^x;if(y<x)x=y;if(!cache.has(x))cache.set(x,cutWidth(s,x,pay));return cache.get(x)}
 function count(x){let c=0;while(x){pay();x&=x-1n;c++}return c}
 function leaf(x){let j=0;while(x>1n){pay();x>>=1n;j++}return ids[j]}
 function exact(x){pay();if(memo.has(x))return memo.get(x);
  let z=null;if(width(x)<=k){
   if(!(x&(x-1n)))z=leaf(x);
   else{const first=x&-x;for(let l=(x-1n)&x;l;l=(l-1n)&x){pay();if(!(l&first))continue;const a=exact(l);if(a===null)continue;const b=exact(x^l);if(b!==null){z=[a,b];break}}}
  }memo.set(x,z);return z
 }
 // Deterministic source-only coalescence; failure is not a width proof.
 let parts=ids.map((v,j)=>({mask:1n<<BigInt(j),tree:v,size:1}));pay(n);
 if(parts.some(p=>width(p.mask)>k))return {status:"WIDTH_GT",reason:"singleton",cuts:cache.size};
 while(parts.length>1){
  let best=null;
  for(let i=0;i<parts.length;i++)for(let j=i+1;j<parts.length;j++){
   pay();const a=parts[i],b=parts[j],m=a.mask|b.mask,d=width(m),size=a.size+b.size;
   if(d<=k&&(!best||d<best.d||d===best.d&&size<best.size))best={i,j,m,d,size}
  }
  if(!best)break;
  const {i,j,m,size}=best,a=parts[i],b=parts[j];pay(parts.length);
  parts.splice(j,1);parts.splice(i,1,{mask:m,tree:[a.tree,b.tree],size});
 }
 if(parts.length===1)return {status:"TREE",tree:parts[0].tree,method:"coalescence",cuts:cache.size};
 if(n>maxExact)return {status:"UNKNOWN",cuts:cache.size};
 const tree=exact(all);return tree===null?{status:"WIDTH_GT",reason:"complete subset recurrence",cuts:cache.size,states:memo.size}:{status:"TREE",tree,method:"subset recurrence",cuts:cache.size,states:memo.size}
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
module.exports={standard,cutWidth,entryGraph,projectEntryTree,discover,selfTest};
if(require.main===module)console.log(JSON.stringify(selfTest(),null,2));
