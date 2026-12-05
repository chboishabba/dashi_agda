// Section90: reuse existing Section89 consumer; normal-space factor producer from the existing affine-normal donor.
function factorSupport(selective,n,flats,pins=[],cap=1000,adaptive=false){
 const ck=(v,m)=>{if(!v)throw Error(m||"factor check")},bit=i=>1n<<BigInt(i),all=bit(n)-1n,par=x=>{let p=0;while(x){x&=x-1n;p^=1}return p},idx=x=>x.toString(2).length-1;
 ck(Number.isSafeInteger(n)&&n>=0&&n<=512&&Number.isSafeInteger(cap)&&cap>=0);
 const stats={rankCalls:0,rowOps:0,normalReads:0,cofaceScans:0,cofaceMerges:0,components:0,rank:0,cacheHits:0,expanded:0,unique:0,frontier:0,localRankCalls:0,localRowOps:0,localForestPairs:0,localReopens:0};
 function canon(rows){stats.rankCalls++;let M=new Map();for(let [a,b] of rows){ck(typeof a==="bigint"&&a>=0n&&(a&~all)===0n&&(b===0||b===1));while(a){let p=bit(idx(a)),v=M.get(p);if(!v){M.set(p,[a,b]);break}a^=v[0];b^=v[1];stats.rowOps++}if(!a&&b)return null}
  let P=[...M.keys()].sort((a,b)=>a>b?-1:a<b?1:0);for(let j=P.length-1;j>=0;j--)for(let i=0;i<j;i++){let a=M.get(P[i]),b=M.get(P[j]);if(a[0]&P[j]){a[0]^=b[0];a[1]^=b[1];stats.rowOps++}}return P.map(p=>M.get(p))}
 const key=R=>JSON.stringify(R.map(([a,b])=>[a.toString(16),b]));
 function distinct(E){return [...new Map(E.map(R=>[key(R),R])).values()].sort((a,b)=>key(a)<key(b)?-1:key(a)>key(b)?1:0)}
 let E=distinct(flats.concat(pins.map(([a,b])=>[[a,b^1]])).map(canon).filter(R=>R!==null)),cofaces=[];
 // Parallel affine cosets of the SAME normal space: their union is a
 // codimension-one enlargement. Retain the two original orientations.
 // Cap simplification scans, not correctness; skipped joins remain exact.
 const scanCap=20000;
 for(;;){if(E.some(R=>R.length===0)||stats.cofaceScans>=scanCap)break;
  let D=new Map(),pair=null;
  for(let i=0;i<E.length;i++){if(stats.cofaceScans>=scanCap)break;stats.cofaceScans++;let k=E[i].map(([a])=>a.toString(16)).join(",");
   if(D.has(k)){pair=[D.get(k),i];break}D.set(k,i)}
  if(!pair)break;
  let [i,j]=pair,A=E[i],B=E[j],q=A.findIndex(([a,b],k)=>b!==B[k][1]);ck(q>=0);
  let H=canon(A.flatMap(([a,b],k)=>k===q?[]:[b===B[k][1]?[a,b]:[a^A[q][0],b^A[q][1]]]));
  ck(H!==null&&H.length===A.length-1,"coface rank");cofaces.push({left:key(A),right:key(B),union:key(H)});stats.cofaceMerges++;E=distinct(E.filter((_,k)=>k!==i&&k!==j).concat([H]))
 }
 const satisfies=(x,R,F)=>R.every(([a,b])=>par(a&x)===b)&&F.every(G=>!G.every(([a,b])=>par(a&x)===b));
 if(E.some(R=>!R.length))return {status:"EMPTY",lo:0n,hi:0n,witness:null,stats,cofaces,parts:[],basis:[]};
 // Reuse the donor's independent original normal basis. Each echelon
 // row retains its expression in actual selected source normals.
 let basis=[],M=new Map();
 function express(a){let c=0n;for(let [p,[u,v]] of [...M].sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0)){stats.normalReads++;if(a&p){a^=u;c^=v;stats.rowOps++}}return [a,c]}
 for(let R of E)for(let [a] of R){let [u,c]=express(a);if(u){let p=bit(idx(u));M.set(p,[u,c^bit(basis.length)]);basis.push(a)}}
 let k=basis.length;stats.rank=k;
 let Q=E.map(R=>R.map(([a,b])=>{let [u,c]=express(a);ck(!u&&c);return [c,b]}));
 let parent=Array.from({length:k},(_,i)=>i);
 const root=i=>{while(i!==parent[i])i=parent[i];return i};
 function inds(m){let a=[];while(m){let p=m&-m;a.push(idx(p));m^=p}return a}
 for(let R of Q){let I=inds(R.reduce((a,[b])=>a|b,0n));for(let j of I.slice(1))parent[root(j)]=root(I[0])}
 let groups=new Map();for(let i=0;i<k;i++){let r=root(i);if(!groups.has(r))groups.set(r,{I:[],F:[]});groups.get(r).I.push(i)}
 for(let R of Q){let I=inds(R.reduce((a,[b])=>a|b,0n));groups.get(root(I[0])).F.push(R)}
 // A full-rank connected rechart need not help. Preserve original search
 // when there is no substantial detected coface contraction. Gate is a
 // performance heuristic, never a semantic admission criterion.
 if(adaptive&&groups.size===1&&k===n&&stats.cofaceMerges*4<Math.max(1,flats.length+pins.length)){
  let z=selective(n,flats,pins,cap);stats.components=1;
  stats.expanded=z.stats.expanded;stats.unique=z.stats.unique;stats.frontier=z.stats.frontier;
  stats.localRankCalls=z.stats.rankCalls;stats.localRowOps=z.stats.rowOps;stats.localForestPairs=z.stats.forestPairs;stats.localReopens=z.stats.reopens;
  return {...z,route:"original",stats,cofaces,basis:basis.map(String),parts:[]}
 }
 let cache=new Map(),lo=1n<<BigInt(n-k),hi=lo,y=0n,hasWitness=true,parts=[];
 for(let {I,F} of groups.values()){let local=distinct(F.map(R=>canon(R.map(([a,b])=>[I.reduce((s,i,j)=>s|((a&bit(i))?bit(j):0n),0n),b]))));
  let cacheKey=JSON.stringify([I.length,local.map(key)]),z=cache.get(cacheKey),hit=!!z;
  if(hit)stats.cacheHits++;else{z=selective(I.length,local,[],Math.max(0,cap-stats.expanded));stats.expanded+=z.stats.expanded;stats.unique+=z.stats.unique;stats.frontier+=z.stats.frontier;stats.localRankCalls+=z.stats.rankCalls;stats.localRowOps+=z.stats.rowOps;stats.localForestPairs+=z.stats.forestPairs;stats.localReopens+=z.stats.reopens;if(z.lo===z.hi)cache.set(cacheKey,z)}
  lo*=z.lo;hi*=z.hi;if(z.witness===null)hasWitness=false;else I.forEach((i,j)=>{if(z.witness&bit(j))y|=bit(i)});
  parts.push({I,local:local.map(key),lo:String(z.lo),hi:String(z.hi),hit,witness:z.witness===null?null:String(z.witness)});
 }
 stats.components=parts.length;
 let witness=null;if(hasWitness){let rows=canon(basis.map((a,i)=>[a,Number((y>>BigInt(i))&1n)]));ck(rows!==null&&rows.length===k);witness=rows.reduce((x,[a,b])=>x|(b?bit(idx(a)):0n),0n);ck(satisfies(witness,pins,flats),"original source witness")}
 return {status:witness!==null?"WITNESS":hi===0n?"EMPTY":"UNKNOWN",route:"factor",lo,hi,witness,stats,cofaces,parts,basis:basis.map(String)}
}
function campaign(selective,factorSupport){
 let seed=3699001;const rng=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*k)},bit=i=>1n<<BigInt(i),par=a=>{let b=0;while(a){a&=a-1n;b^=1}return b},ck=(x,m)=>{if(!x)throw Error(m||"campaign")},factor=(n,E,P,c)=>factorSupport(selective,n,E,P,c);
 let points=0,trials=0,exact=0,witnesses=0,empty=0,merges=0;
 for(let t=0;t<200;t++){let n=1+rng(8),E=Array.from({length:rng(15)},()=>Array.from({length:1+rng(4)},()=>[BigInt(rng(1<<n)),rng(2)])),P=Array.from({length:rng(3)},()=>[BigInt(rng(1<<n)),rng(2)]),truth=0n;
  for(let x=0n;x<bit(n);x++){points++;if(P.every(([a,b])=>par(a&x)===b)&&E.every(R=>!R.every(([a,b])=>par(a&x)===b)))truth++}
  for(let cap of [0,1,8,1000]){let z=factor(n,E,P,cap);trials++;ck(z.lo<=truth&&truth<=z.hi,"interval");if(z.status==="WITNESS"){witnesses++;ck(truth>0n)}if(z.status==="EMPTY"){empty++;ck(truth===0n)}if(z.lo===z.hi)exact++;if(cap===1000)ck(z.lo===truth&&z.hi===truth,"exact");merges+=z.stats.cofaceMerges}
 }
 let dense=[];for(let n of [8,16,32,64,128]){let mask=bit(n)-1n,N=Array.from({length:n},(_,i)=>mask^bit(i)),E=[];for(let i=0;i<n;i+=2)E.push([[N[i],0],[N[i+1],0]]);
  let z=factor(n,E,[],128),truth=3n**BigInt(n/2);ck(z.lo===truth&&z.hi===truth,"dense product");let b=selective(n,E,[],128);ck(b.lo<=truth&&truth<=b.hi,"baseline");dense.push({n,truth:String(truth),old:{status:b.status,expanded:b.stats.expanded,unique:b.stats.unique,lo:String(b.lo),hi:String(b.hi)},new:{status:z.status,...z.stats}})}
 let coface=[];for(let d of [2,3,4,5,6,7,8]){let n=d+2,E=[];for(let x=0;x<2**d;x++)E.push(Array.from({length:d},(_,i)=>[bit(i),(x>>i)&1]).concat([[bit(d),0]]));let z=factor(n,E,[],0);ck(z.lo<=bit(n-1)&&bit(n-1)<=z.hi&&z.witness!==null,"coface");ck(z.stats.cofaceMerges===E.length-1);coface.push({n,events:E.length,lo:String(z.lo),hi:String(z.hi),stats:z.stats})}
 // Same original Section89 generator, including RNG consumption.
 let old= requireCampaign(selective), next=requireCampaign(factor);
 return {trials,points,exact,witnesses,empty,merges,dense,coface,matched:old.dense.map((a,i)=>({n:a.n,old:a.status,new:next.dense[i].status,oldExpanded:a.stats.expanded,newExpanded:next.dense[i].stats.expanded,oldLo:a.lo,newLo:next.dense[i].lo,oldHi:a.hi,newHi:next.dense[i].hi})),matchedClique:next.clique.map(x=>({n:x.n,count:x.count,stats:x.stats}))}
}
const {selective,campaign:requireCampaign}=require('./check_pnp_section89_selective_support_20261201.js');
module.exports={factorSupport};
if(require.main===module)console.log(JSON.stringify(campaign(selective,factorSupport),null,2));
