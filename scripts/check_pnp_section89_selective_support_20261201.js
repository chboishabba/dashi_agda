// Section89: zero-defect consumer only. Original source retained by caller.
function selective(n,flats,pins=[],limit=1000){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},bit=i=>1n<<BigInt(i),full=bit(n)-1n;
 ck(Number.isSafeInteger(n)&&n>=0&&n<=512&&Number.isSafeInteger(limit)&&limit>=0);
 const stats={expanded:0,unique:0,reused:0,frontier:0,forced:0,absorbed:0,components:0,rankCalls:0,rowOps:0,forestPairs:0,reopens:0};
 const pop=a=>{let k=0;while(a){a&=a-1n;k++}return k},par=a=>pop(a)%2;
 function rref(rows){stats.rankCalls++;let M=new Map();for(let [a,b] of rows){ck(typeof a==="bigint"&&a>=0n&&(a&~full)===0n&&(b===0||b===1));while(a){let p=a&-a;if(!M.has(p)){M.set(p,[a,b]);break}let [c,d]=M.get(p);a^=c;b^=d;stats.rowOps++}if(!a&&b)return null}let P=[...M.keys()].sort((a,b)=>a<b?-1:a>b?1:0);for(let j=P.length-1;j>=0;j--)for(let i=0;i<j;i++){let A=M.get(P[i]),B=M.get(P[j]);if(A[0]&P[j]){A[0]^=B[0];A[1]^=B[1];stats.rowOps++}}return P.map(p=>M.get(p))}
 const key=R=>R.map(([a,b])=>a.toString(16)+":"+b).join(","),union=R=>R.reduce((a,[b])=>a|b,0n);
 function normalize(E){let D=new Map();for(let R of E){let S=rref(R);if(S===null)continue;if(!S.length)return [[]];D.set(key(S),S)}let A=[...D.values()].sort((a,b)=>a.length-b.length||(key(a)<key(b)?-1:1)),out=[];for(let R of A){if(A.length<=128&&out.some(S=>{let T=rref(R.concat(S));return T!==null&&T.length===R.length})){stats.absorbed++;continue}out.push(R)}return out.sort((a,b)=>key(a)<key(b)?-1:1)}
 function sub(E,p,a,b){return E.map(R=>R.map(([u,v])=>u&p?[u^a,v^b]:[u,v]))}
 const count=(mask,R)=>R===null?0n:1n<<BigInt(pop(mask)-R.length);
 function bound(mask,E){const N=count(mask,[]),W=E.map(R=>count(mask,R));let L=N-W.reduce((a,b)=>a+b,0n),U=N-W.reduce((a,b)=>a>b?a:b,0n),terms=E.map(R=>[-1n,R]),pairs=[];
  if(E.length<=32){for(let i=0;i<E.length;i++)for(let j=0;j<i;j++){let R=rref(E[i].concat(E[j]));stats.forestPairs++;if(R!==null)pairs.push({i,j,R,w:count(mask,R)})}pairs.sort((a,b)=>a.w>b.w?-1:a.w<b.w?1:0);let parent=E.map((_,i)=>i);const root=i=>{while(parent[i]!==i)i=parent[i];return i};for(let {i,j,R,w} of pairs){let a=root(i),b=root(j);if(a===b)continue;parent[a]=b;L+=w;terms.push([1n,R])}}
  return {lo:L>0n?L:0n,hi:U,terms:[[1n,[]],...terms]}}
 function reopen(mask,terms){let x=0n;const mass=(m,T)=>T.reduce((s,[c,R])=>s+c*count(m,R),0n);let value=mass(mask,terms);ck(value>0n);while(mask){let p=mask&-mask,m=mask^p,T=terms.map(([c,R])=>[c,R===null?null:rref(sub([R],p,p,0)[0])]),a=mass(m,T);if(a>0n){terms=T;value=a}else{terms=terms.map(([c,R])=>[c,R===null?null:rref(sub([R],p,p,1)[0])]);x|=p;value-=a;ck(mass(m,terms)===value&&value>0n)}mask=m;stats.reopens++}ck(value===1n);return x}
 let memo=new Map(),nodes=[];
 function solve(mask,E){E=normalize(E);let k=mask.toString(16)+"|"+JSON.stringify(E.map(key));if(memo.has(k)){stats.reused++;return memo.get(k)}
  let id=nodes.length;nodes.push(null);stats.unique++;
  function finish(lo,hi,w,kind,extra={}){ck(lo>=0n&&lo<=hi&&hi<=count(mask,[]));let z={id,lo,hi,w,kind};nodes[id]={mask:mask.toString(16),events:E.map(key),lo:String(lo),hi:String(hi),kind,...extra};memo.set(k,z);return z}
  if(E.some(R=>!R.length))return finish(0n,0n,null,"empty");if(!E.length)return finish(count(mask,[]),count(mask,[]),0n,"free");
  if(stats.expanded>=limit){stats.frontier++;let {lo,hi,terms}=bound(mask,E);return finish(lo,hi,lo>0n?reopen(mask,terms):null,"bounded")}
  stats.expanded++;let unit=E.find(R=>R.length===1);
  if(unit){let [a,b]=unit[0],p=a&-a,v=b^1;stats.forced++;let C=solve(mask^p,sub(E,p,a,v)),w=C.w===null?null:C.w|((par((a^p)&C.w)^v)?p:0n);return finish(C.lo,C.hi,w,"forced",{child:C.id,p:String(p),a:String(a),v})}
  let groups=[];for(let R of E){let m=union(R),A=[R],rest=[];for(let g of groups){if(g.mask&m){m|=g.mask;A.push(...g.events)}else rest.push(g)}rest.push({mask:m,events:A});groups=rest}
  let used=groups.reduce((a,g)=>a|g.mask,0n),free=mask&~used;
  if(groups.length>1||free){stats.components++;let C=groups.map(g=>solve(g.mask,g.events)),scale=count(free,[]),lo=scale,hi=scale,w=0n;for(let c of C){lo*=c.lo;hi*=c.hi;w=w===null||c.w===null?null:w|c.w}return finish(lo,hi,w,"product",{children:C.map(c=>c.id),free:String(free)})}
  let weights=new Map();for(let R of E)for(let [a] of R)while(a){let p=a&-a;weights.set(p,(weights.get(p)||0)+1);a^=p}let p=[...weights].sort((a,b)=>b[1]-a[1]||(a[0]<b[0]?-1:1))[0][0];
  let A=solve(mask^p,sub(E,p,p,0)),B=solve(mask^p,sub(E,p,p,1)),w=A.w!==null?A.w:B.w!==null?B.w|p:null;return finish(A.lo+B.lo,A.hi+B.hi,w,"split",{children:[A.id,B.id],p:String(p)})
 }
 const root=solve(full,flats.concat(pins.map(([a,b])=>[[a,b^1]])));
 if(root.w!==null)ck(pins.every(([a,b])=>par(a&root.w)===b)&&flats.every(R=>!R.every(([a,b])=>par(a&root.w)===b)),"original witness");
 return {status:root.w!==null?"WITNESS":root.hi===0n?"EMPTY":"UNKNOWN",lo:root.lo,hi:root.hi,witness:root.w,root:root.id,nodes,stats}
}
function campaign(solve){
 let seed=3698901;const rng=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*k)},bit=i=>1n<<BigInt(i),par=a=>{let b=0;while(a){a&=a-1n;b^=1}return b},ck=(x,m)=>{if(!x)throw Error(m||"campaign")};
 let trials=0,points=0,witnesses=0,empty=0,exact=0,interval=0;
 for(let t=0;t<180;t++){let n=2+rng(7),E=Array.from({length:rng(15)},()=>Array.from({length:1+rng(4)},()=>[BigInt(rng(1<<n)),rng(2)])),P=Array.from({length:rng(3)},()=>[BigInt(rng(1<<n)),rng(2)]),truth=0n;for(let x=0n;x<bit(n);x++){points++;if(P.every(([a,b])=>par(a&x)===b)&&E.every(R=>!R.every(([a,b])=>par(a&x)===b)))truth++}
  for(let cap of [0,1,8,1000]){let z=solve(n,E,P,cap);trials++;ck(z.lo<=truth&&truth<=z.hi,"interval "+t+" "+cap+" "+truth+" "+z.lo+" "+z.hi);if(z.status==="WITNESS"){witnesses++;ck(truth>0n)}if(z.status==="EMPTY"){empty++;ck(truth===0n)}if(z.lo===z.hi)exact++;else interval++;if(cap===1000)ck(z.lo===truth&&z.hi===truth,"exact")}}
 let dense=[];for(let n of [12,20,32,48,72,96]){let E=[];for(let i=0;i<Math.round(4.26*n);i++){let S=new Set();while(S.size<3)S.add(rng(n));E.push([...S].map(j=>[bit(j),rng(2)]))}let z=solve(n,E,[],128);dense.push({n,m:E.length,status:z.status,lo:String(z.lo),hi:String(z.hi),stats:z.stats})}
 let clique=[];for(let n of [8,12,16,20,24]){let E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)E.push([[bit(i),0],[bit(j),0],[bit(k),0]]);let z=solve(n,E,[],1000),truth=BigInt(1+n+n*(n-1)/2);ck(z.lo===truth&&z.hi===truth,"clique "+n);clique.push({n,count:String(z.lo),stats:z.stats})}
 return {trials,points,witnesses,empty,exact,interval,dense,clique}
}
module.exports={selective,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(selective),null,2));
