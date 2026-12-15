"use strict";
// Coefficient-valued C3 orthogonality: local character convolution and normalized projection.
// Reuses original chart and cardinality wave owner, full interaction scopes.
function engine(W){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),mod=x=>(x%3+3)%3;
 const bit=i=>1n<<BigInt(i);
 // Frequency polynomial factors: scope sorted original dual axes,
 // entries (ternary charge string, integer cardinality) -> integer.
 // Character coefficients are nonnegative on this original source.
 function count(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000,limit=opt.termLimit??100000,T={work:0,rank:null,axes:0,eliminated:0,maxScope:0,maxTerms:0,pairs:0,projections:0,products:0,free:0,order:[],completed:false},stop=Symbol();
  function pay(v=1){if(v>cap-T.work)throw stop;T.work+=v;}
  function factor(S,D){if(D.size>limit)throw stop;T.maxTerms=Math.max(T.maxTerms,D.size);T.maxScope=Math.max(T.maxScope,S.length);return {S,D};}
  function insert(D,key,value){D.set(key,(D.get(key)??0n)+value);if(D.size>limit)throw stop;}
  const out=(status,e={})=>({status,T,...e});
  try{
   pay(n+C.length+B.length);const g=W.chart(C,n,B,P,pay);
   if(g.inconsistent)return out("COUNT",{kind:"affine",count:"0"});
   T.rank=g.rank;const rows=opt.fullRows?g.U:g.rows,k=g.k,idx=new Map(rows.map((r,i)=>[r,i]));T.axes=rows.length;
   let F=rows.map((_,i)=>factor([i],new Map([["2:0",1n]])));
   for(const j of g.V){const S=C[j].filter(r=>idx.has(r)).map(r=>idx.get(r)).sort((a,b)=>a-b),D=new Map([["0".repeat(S.length)+":0",1n]]);if(k)insert(D,"1".repeat(S.length)+":1",1n);F.push(factor(S,D));pay(1+S.length);}
   function product(a,b){
    const S=[...new Set(a.S.concat(b.S))].sort((a,b)=>a-b),I=a.S.map(v=>S.indexOf(v)),J=b.S.map(v=>S.indexOf(v)),D=new Map();
    pay(1+S.length+a.D.size+b.D.size);T.products++;
    const A=[...a.D].map(([key,v])=>{const [s,d]=key.split(":");return [s,Number(d),v];}),B=[...b.D].map(([key,v])=>{const [s,d]=key.split(":");return [s,Number(d),v];});
    for(const [x,h,u] of A)for(const [y,l,v] of B){pay(1+S.length);T.pairs++;if(h+l>k)continue;const q=Array(S.length).fill(0);for(let i=0;i<I.length;i++)q[I[i]]=Number(x[i]);for(let i=0;i<J.length;i++)q[J[i]]=mod(q[J[i]]+Number(y[i]));insert(D,q.join("")+":"+(h+l),u*v);}
    return factor(S,D);
   }
   const alive=new Set(range(rows.length));
   while(alive.size){
    // Full factor scopes, including unary and lower-arity bridges.
    // The deterministic portfolio sees every currently incident factor.
    const post=new Map([...alive].map(v=>[v,[]]));
    for(const f of F)for(const v of f.S){pay();post.get(v).push(f);}
    let axis=-1,best=null;
    for(const v of alive){const a=post.get(v),S=new Set();let w=0;for(const f of a){pay(1+f.S.length);for(const r of f.S)S.add(r);w+=Math.log2(1+f.D.size);}
     const score=[S.size,w,v];if(!best||score[0]<best[0]||score[0]===best[0]&&(score[1]<best[1]||score[1]===best[1]&&v<axis)){axis=v;best=score;}}
    const bucket=post.get(axis);alive.delete(axis);T.order.push(rows[axis]);T.eliminated++;
    if(!bucket.length){T.free++;continue;} // normalized sum of constant
    const gone=new Set(bucket);F=F.filter(f=>!gone.has(f));
    bucket.sort((a,b)=>a.D.size-b.D.size);let a=bucket.shift();
    // Last multiply+projection fused: avoid materializing the eliminated
    // coordinate in the intermediate factor. Index opposite charges.
    while(bucket.length>1){a=product(a,bucket.shift());}
    const i=a.S.indexOf(axis),D=new Map();
    if(!bucket.length){for(const [key,v] of a.D){pay();T.projections++;const [s,d]=key.split(":");if(s[i]==="0")insert(D,s.slice(0,i)+s.slice(i+1)+":"+d,v);}F.push(factor(a.S.filter(v=>v!==axis),D));}
    else{
     const b=bucket[0],j=b.S.indexOf(axis),S=[...new Set(a.S.concat(b.S))].filter(v=>v!==axis).sort((a,b)=>a-b),I=a.S.map(v=>S.indexOf(v)),J=b.S.map(v=>S.indexOf(v)),parts=[[],[],[]];
     for(const [key,v] of b.D){pay();const [s,d]=key.split(":");parts[Number(s[j])].push([s,Number(d),v]);}
     for(const [key,u] of a.D){pay();const [x,d]=key.split(":"),h=Number(d);for(const [y,l,v] of parts[mod(-Number(x[i]))]){pay(1+S.length);T.pairs++;T.projections++;if(h+l>k)continue;const q=Array(S.length).fill(0);for(let t=0;t<I.length;t++)if(I[t]>=0)q[I[t]]=Number(x[t]);for(let t=0;t<J.length;t++)if(J[t]>=0)q[J[t]]=mod(q[J[t]]+Number(y[t]));insert(D,q.join("")+":"+(h+l),u*v);}}
     F.push(factor(S,D));
    }
    if(!D.size){T.completed=true;return out("COUNT",{kind:"coefficient",count:"0"});}
   }
   let a=factor([],new Map([[":0",1n]]));for(const f of F)a=product(a,f);
   T.completed=true;return out("COUNT",{kind:"coefficient",count:(a.D.get(":"+k)??0n).toString()});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"coefficient work/term cap"});throw e;}
 }
 // Independent original row frontier count. Uses exact integer
 // payments (no modular characters), partitions columns by their first
 // row, and enumerates the unique payer of that row only if unpaid.
 // Complete states with the same paid frontier merge.
 function replay(C,n,B,P,q,opt={}){
  if(q.status==="UNKNOWN")return {status:"UNKNOWN"};
  const cap=opt.work??2000000;let work=0,peak=1;
  // Validate query scope and affine claims through prior receiver.
  if(q.kind!=="coefficient")return W.replay(C,n,B,P,q,opt);
  W.chart(C,n,B,P,()=>{});
  const paid=new Set(P.flatMap(j=>C[j])),U=range(n).filter(r=>!paid.has(r)),V=B.filter(j=>!P.includes(j)&&C[j].every(r=>!paid.has(r)));
  const proposed=q.T.order.filter(r=>U.includes(r)),S=new Set(proposed);
  ck(S.size===proposed.length,"replay order");const order=proposed.concat(U.filter(r=>!S.has(r))),idx=new Map(order.map((r,i)=>[r,i])),post=order.map(()=>[]);
  for(const j of V){const a=C[j].map(r=>idx.get(r)).sort((a,b)=>a-b);post[a[0]].push(a.reduce((m,r)=>m|bit(r),0n));}
  let D=new Map([[0n,1n]]);
  for(let i=0;i<order.length;i++){const E=new Map(),b=bit(i);function put(x,c){E.set(x,(E.get(x)??0n)+c);}
   for(const [x,c] of D){if(++work>cap)return {status:"UNKNOWN",work,peak};if(x&b)put(x^b,c);else for(const a of post[i]){if(++work>cap)return {status:"UNKNOWN",work,peak};if(!(a&x))put((a|x)^b,c);}}
   D=E;peak=Math.max(peak,D.size);if(!D.size)break;
  }
  const z=(D.get(0n)??0n).toString();ck(z===q.count,"independent original frontier count");return {status:"VERIFIED",work,peak,count:z};
 }
 function acquire(C,n,B=range(C.length),P=[],opt={}){
  let work=0,queries=0;const cap=opt.work??2000000;P=P.slice();function query(){const q=count(C,n,B,P,{...opt,work:cap-work});work+=q.T.work;queries++;return q;}
  let q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};
  if(q.count==="0"){const v=replay(C,n,B,P,q,{work:opt.replayWork??2000000});if(v.status!=="VERIFIED")return {status:"UNKNOWN",reason:"replay cap",work,queries};return {status:"REFUSED",cert:{bank:B,pins:P,query:q},work,queries,replay:v};}
  while(P.length<n/3){const paid=new Set(P.flatMap(j=>C[j])),r=range(n).find(r=>!paid.has(r));let found=false;
   for(const j of B.filter(j=>C[j].includes(r)&&C[j].every(r=>!paid.has(r)))){P.push(j);q=query();if(q.status==="UNKNOWN")return {status:"UNKNOWN",work,queries};if(q.count!=="0"){found=true;break;}P.pop();}
   ck(found,"positive partition");
  }ck(new Set(P.flatMap(j=>C[j])).size===n,"original endpoint");return {status:"WITNESS",W:P,work,queries};
 }
 function verifyReturn(C,n,cert,opt={}){
  ck(cert.query.status==="COUNT"&&cert.query.count==="0","zero premise");const v=replay(C,n,cert.bank,cert.pins,cert.query,opt);if(v.status!=="VERIFIED")return v;
  const g=W.chart(C,n,cert.bank,cert.pins,()=>{}),B=new Set(cert.pins.concat(g.V));return {status:"VERIFIED",E:range(C.length).filter(j=>!B.has(j)),replay:v};
 }
 return {count,replay,acquire,verifyReturn};
}
function controls(E,W){
 let seed=369919,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const T={sources:0,queries:0,subsets:0,dualComparisons:0,positive:0,zero:0,acquired:0,refused:0,replays:0,caps:0,tamper:0},ck=(x,m)=>{if(!x)throw Error(m)};
 for(let t=0;t<180;t++){
  const n=3*(1+rnd(4)),C=Array.from({length:3+rnd(9)},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);const Ws=[];
  for(let b=0;b<2**C.length;b++){T.subsets++;const w=C.map((_,j)=>j).filter(j=>b>>j&1);if(w.length===n/3&&new Set(w.flatMap(j=>C[j])).size===n)Ws.push(w);}
  for(let i=0;i<3;i++){const B=C.map((_,j)=>j).filter(()=>rnd(4)!==0),P=i&&B.length?[B[rnd(B.length)]]:[],a=Ws.filter(w=>P.every(j=>w.includes(j))&&w.every(j=>B.includes(j))).length;
   const old=W.count(C,n,B,P,{work:10000000,rankLimit:8});for(const fullRows of [false,true]){
    const q=E.count(C,n,B,P,{work:10000000,fullRows});ck(q.status==="COUNT"&&q.count===String(a),"coefficient oracle");const v=E.replay(C,n,B,P,q);ck(v.status==="VERIFIED","replay");T.replays++;T.queries++;T.positive+=a>0;T.zero+=!a;
    if(old.status==="COUNT"){ck(old.count===q.count,"dual comparison");T.dualComparisons++;}
    if(!T.tamper&&q.kind==="coefficient"){let ok=false;try{E.replay(C,n,B,P,{...q,count:String(a+1)});}catch(e){ok=true;}ck(ok,"tamper");T.tamper++;}
   }}
  const q=E.acquire(C,n,C.map((_,j)=>j),[],{work:10000000});ck(q.status===(Ws.length?"WITNESS":"REFUSED"),"acquire");if(q.status==="WITNESS")T.acquired++;else{T.refused++;const v=E.verifyReturn(C,n,q.cert);ck(v.status==="VERIFIED"&&Ws.every(w=>w.some(j=>v.E.includes(j))),"return");}
  ck(E.count(C,n,C.map((_,j)=>j),[],{work:0}).status==="UNKNOWN","cap");T.caps++;T.sources++;
 }
 const growth=[];for(const k of [4,16,64]){
  const C=[];for(let i=0;i<k;i++)for(let j=0;j<4;j++)C.push([3*i,3*i+1,3*i+2]);const q=E.count(C,3*k,C.map((_,j)=>j),[],{work:20000000,fullRows:true}),v=E.replay(C,3*k,C.map((_,j)=>j),[],q);ck(q.status==="COUNT"&&q.count===(4n**BigInt(k)).toString()&&v.status==="VERIFIED","factorized large rank");
  growth.push({k,count:q.count,T:q.T,replay:v});
 }
 return {T,growth};
}
module.exports={engine,controls};
if(require.main===module){const W=require("./check_pnp_bidi_cardinality_wave_20261215.js").engine();console.log(JSON.stringify(controls(engine(W),W)));}
