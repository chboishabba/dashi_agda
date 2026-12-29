'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Exact S3 boundary orbit reduction.
function graphAcquire(n,E,caps={}){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,s)=>{if(!b)throw Error(s)};
 const limit=caps.work??1e7,mem=caps.cells??1e6,local=caps.piece??8,core=caps.core??10;
 ck([n,limit,mem,local,core].every(Number.isSafeInteger)&&n>=0&&limit>=0&&mem>=0&&local>=1&&local<=12&&core>=0&&core<=14,"parameters");
 let work=0,cells=0,peels=0,merges=0,pieces=0,probes=0,trials=0,maxCore=0,types=[0,0,0,0];
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k},reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,more={})=>({status,work,cells,peels,merges,pieces,probes,trials,maxCore,types,...more});
 try{
  pay(1+n+E.length);reserve(n+2*E.length);const G=new Map(Array.from({length:n},(_,i)=>[i,new Set()]));
  for(const [u,v] of E){ck(Number.isInteger(u)&&Number.isInteger(v)&&u>=0&&u<v&&v<n,"edge");G.get(u).add(v);G.get(v).add(u)}
  const history=[],colour=Array(n).fill(-1);reserve(n);
  function edge(u,v){pay(1);if(u===v)return false;if(!G.get(u).has(v)){reserve(2);G.get(u).add(v);G.get(v).add(u)}return true}
  function remove(v){const ns=G.get(v);for(const u of ns){pay(1);G.get(u).delete(v)}G.delete(v)}
  function merge(u,v){pay(1);if(G.get(u).has(v))return false;const ns=[...G.get(v)];reserve(ns.length+1);remove(v);for(const w of ns)if(!edge(u,w))return false;history.push({kind:"merge",u,v});merges++;return true}
  // Exhaustive local image with boundary pins, using explicit finite odometer.
  function section(I,B,pins){
   const V=[...B,...I],idx=new Map(V.map((v,i)=>[v,i])),L=[];reserve(V.length*2);
   for(let u of V)for(let v of G.get(u)){pay(1);if(u<v&&idx.has(v)){reserve(2);L.push([idx.get(u),idx.get(v)])}}
   for(let k=0;k<3**I.length;k++){pay(1+I.length);trials++;let t=k,x=pins.slice();for(let i=0;i<I.length;i++){x.push(t%3);t=Math.floor(t/3)}
    let ok=true;for(const [u,v] of L){pay(1);if(x[u]===x[v]){ok=false;break}}if(ok){reserve(x.length);return x.slice(B.length)}
   }return null
  }
  function findPiece(B){
   probes++;const ban=new Set(B),seen=new Set();reserve(G.size+B.length);
   for(const start of G.keys()){pay(1);if(ban.has(start)||seen.has(start))continue;
    const I=[start],N=new Set();seen.add(start);
    for(let p=0;p<I.length;p++)for(let u of G.get(I[p])){pay(1);if(ban.has(u)){N.add(u);continue}if(!seen.has(u)){seen.add(u);I.push(u)}}
    if(I.length<=local&&I.length<G.size-B.length&&N.size===B.length)return I
   }return null
  }
  function reducePiece(I,B){
   const a=section(I,B,B.map(()=>0)),b=B.length===2?section(I,B,[0,1]):null;
   let mask=Number(a!==null)+2*Number(b!==null);types[mask]++;pieces++;
   if(!mask)return false;
   reserve(I.length+B.length+1);history.push({kind:"piece",I,B,a,b});
   for(let v of I)remove(v);
   if(B.length===2){if(mask===1)return merge(B[0],B[1]);if(mask===2)return edge(B[0],B[1])}
   return true
  }
  // Optional original chart boundary is a hint only; discover and verify
  // its actual separated component before evaluating either orbit.
  if(caps.preferredBoundary!==undefined){
   const B=caps.preferredBoundary;ck(Array.isArray(B)&&B.length<=2&&new Set(B).size===B.length&&B.every(v=>G.has(v)),"boundary hint");
   const I=findPiece(B);if(I&&!reducePiece(I,B))return done("EMPTY");
  }
  while(G.size){
   pay(1+G.size);let changed=false;
   for(const [v,N] of G)if(N.size<=2){let ns=[...N];reserve(ns.length+1);history.push({kind:"peel",v,ns});remove(v);peels++;changed=true;break}
   if(changed)continue;
   // Adjacent common neighbours force the two poles to coincide.
   outer:for(const [u,N] of G)for(let v of N){pay(1);if(u>=v)continue;let first=null;const common=[];
    for(let w of N){pay(1);if(G.get(v).has(w))common.push(w)}
    if(common.length>1){first=common[0];for(let j=1;j<common.length;j++){pay(1);if(!merge(first,common[j]))return done("EMPTY")}changed=true;break outer}
   }
   if(changed)continue;
   // Search bounded pieces with 0,1,2 boundary vertices. Large degree
   // first is only an ordering heuristic; every admitted piece is checked.
   let I=findPiece([]);if(I){if(!reducePiece(I,[]))return done("EMPTY");continue}
   let V=[...G.keys()].sort((a,b)=>{pay(1);return G.get(b).size-G.get(a).size||a-b});reserve(V.length);
   let B=null;
   // Cheap high-incidence boundary probe before full discovery.
   if(V.length>1){I=findPiece(V.slice(0,2));if(I)B=V.slice(0,2)}
   if(!B)for(let u of V){I=findPiece([u]);if(I){B=[u];break}}
   if(!B)outer:for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){pay(1);if(i===0&&j===1)continue;I=findPiece([V[i],V[j]]);if(I){B=[V[i],V[j]];break outer}}
   if(B){if(!reducePiece(I,B))return done("EMPTY");continue}
   maxCore=Math.max(maxCore,G.size);if(G.size>core)return done("UNKNOWN",{reason:"irreducible core"});
   const x=section(V,[],[]);if(!x)return done("EMPTY");V.forEach((v,i)=>colour[v]=x[i]);break
  }
  for(let j=history.length-1;j>=0;j--){pay(1);const h=history[j];
   if(h.kind==="merge"){ck(colour[h.u]>=0,"merge reopen");colour[h.v]=colour[h.u]}
   else if(h.kind==="peel"){const used=h.ns.map(v=>colour[v]);ck(used.every(a=>a>=0),"peel reopen");colour[h.v]=[0,1,2].find(a=>!used.includes(a))}
   else {const q=h.B.map(v=>colour[v]);ck(q.every(a=>a>=0),"piece reopen");let same=q.length<2||q[0]===q[1],x=same?h.a:h.b;ck(x!==null,"boundary membership");
    const p=q.length===0?[0,1,2]:same?[q[0],...[0,1,2].filter(a=>a!==q[0])]:[...q,[0,1,2].find(a=>!q.includes(a))];
    pay(1+h.I.length);h.I.forEach((v,i)=>colour[v]=p[x[i]])
   }
  }
  pay(n+E.length);ck(colour.every(a=>a>=0&&a<3)&&E.every(([u,v])=>colour[u]!==colour[v]),"original graph replay");
  return done("WITNESS",{colour})
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function signedColourAcquire(n,E,caps,O){
 let q=graphAcquire(n,E,caps);if(q.status!=="WITNESS")return q;
 const mod=x=>(x%3+3)%3,work=1+n+6*E.length,cells=2*n+E.length;
 if(q.work+work>(caps.work??1e7)||q.cells+cells>(caps.cells??1e6))return {...q,status:"UNKNOWN",colour:undefined,reason:"source reopening budget"};
 const S=O.colouringSource(n,E),word=q.colour.flatMap(a=>a===0?[1,2]:a===1?[2,2]:[1,1]);for(let [u,v] of E)word.push(mod(q.colour[u]-q.colour[v]));
 if(!word.every(a=>a===1||a===2)||!S.rows.every(row=>mod(row.reduce((s,[j,a])=>s+a*word[j],0))===0))throw Error("original signed replay");
 return {...q,work:q.work+work,cells:q.cells+cells,word}
}

function campaign(O){
 const ck=(b,s)=>{if(!b)throw Error(s)},caps={work:3e7,cells:5e6,piece:6,core:8};
 let graphs=0,yes=0,no=0,points=0,stats=[0,0,0,0];
 for(let n=1;n<=5;n++){let pairs=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)pairs.push([u,v]);
  for(let mask=0;mask<2**pairs.length;mask++){const E=pairs.filter((_,i)=>mask>>i&1);let want=false;
   for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);points++;if(E.every(([u,v])=>x[u]!==x[v]))want=true}
   let q=signedColourAcquire(n,E,caps,O);ck(q.status===(want?"WITNESS":"EMPTY"),"graph oracle");q.types.forEach((a,i)=>stats[i]+=a);graphs++;if(want)yes++;else no++
  }
 }
 // K3,3 petals on a shared two-vertex boundary, no degree-two or diamond rule.
 let family=[];
 for(let k of [2,4,8,16,32]){let n=2+4*k,E=[];for(let i=0;i<k;i++){let a=2+4*i;for(let u of [0,1,a])for(let v of [a+1,a+2,a+3])E.push([u,v])}
  const q=signedColourAcquire(n,E,{...caps,core:6},O);ck(q.status==="WITNESS"&&q.pieces>=k-1,"petal contraction");family.push({n,edges:E.length,pieces:q.pieces,work:q.work,trials:q.trials,core:q.maxCore})
 }
 // Force every boundary relation directly through pieces with explicit topology:
 // use a K3,3 component attached to two terminals, a diamond and an actual K4.
 let seed=369110,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),random=0,randomPoints=0;
 for(let t=0;t<180;t++){let n=6+rnd(3),E=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(rnd(3)===0)E.push([u,v]);let yes=false;
  for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);randomPoints++;if(E.every(([u,v])=>x[u]!==x[v]))yes=true}
  let q=signedColourAcquire(n,E,caps,O);ck(q.status===(yes?"WITNESS":"EMPTY"),"random oracle");random++
 }
 const fixtures=[
  {mask:0,n:7,E:[[0,2],[1,2],[2,3],[2,4],[2,5],[3,4],[3,5],[4,5],[0,6],[1,6]]},
  {mask:1,n:5,E:[[0,2],[0,3],[1,2],[1,3],[2,3],[0,4],[1,4]]},
  {mask:2,n:6,E:[[0,3],[0,4],[1,2],[2,3],[2,4],[3,4],[0,5],[1,5]]},
  {mask:3,n:4,E:[[0,2],[1,2],[0,3],[1,3]]}
 ];
 for(const f of fixtures){let q=signedColourAcquire(f.n,f.E,{...caps,preferredBoundary:[0,1]},O);
  ck(q.types[f.mask]===1&&q.status===(f.mask===0?"EMPTY":"WITNESS"),"four orbit outcomes "+JSON.stringify(q));
  if(f.mask===1)ck(q.colour[0]===q.colour[1],"equal section");if(f.mask===2)ck(q.colour[0]!==q.colour[1],"different section");
 }
 const P=[];for(let i=0;i<5;i++){let j=(i+1)%5,k=(i+2)%5;P.push([Math.min(i,j),Math.max(i,j)],[i,i+5],[Math.min(i,k)+5,Math.max(i,k)+5])}
 const p=graphAcquire(10,P,{...caps,core:0});ck(p.status==="UNKNOWN"&&p.maxCore===10,"irreducible Petersen control");
 for(let k of ["work","cells"])ck(graphAcquire(2,[[0,1]],{...caps,[k]:0}).status==="UNKNOWN","cap");
 return {graphs,yes,no,points,stats,family,random,randomPoints,orbitOutcomes:4,irreducible:p.status}
}
module.exports={graphAcquire,signedColourAcquire,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_kernel_overlap_20261208.js')),null,2));
