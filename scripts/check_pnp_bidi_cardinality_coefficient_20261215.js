"use strict";
// Coefficient-valued C3 orthogonality: local character convolution and normalized projection.
// Reuses original chart and cardinality wave owner, full interaction scopes.
function engine(W){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),mod=x=>(x%3+3)%3;
 const bit=i=>1n<<BigInt(i);
 // Frequency polynomial factors: scope sorted original dual axes,
 // entries (ternary charge string, integer cardinality) -> integer.
 // Character coefficients are nonnegative on this original source.
 function run(n,k,rows,initial,opt={},T0={},ring=null){
  const cap=opt.work??2000000,limit=opt.termLimit??100000,T={work:0,rank:null,axes:0,eliminated:0,maxScope:0,maxTerms:0,pairs:0,projections:0,products:0,free:0,order:[],completed:false},stop=Symbol();
  function pay(v=1){if(v>cap-T.work)throw stop;T.work+=v;}
  const R=ring??{one:1n,zero:0n,add:(a,b)=>a+b,mul:(a,b)=>a*b,isZero:a=>a===0n};Object.assign(T,T0);T.axes=rows.length;
  function factor(S,D){if(D.size>limit)throw stop;T.maxTerms=Math.max(T.maxTerms,D.size);T.maxScope=Math.max(T.maxScope,S.length);return {S,D};}
  function insert(D,key,value){const z=R.add(D.get(key)??R.zero,value);if(R.isZero(z))D.delete(key);else D.set(key,z);if(D.size>limit)throw stop;}
  const out=(status,e={})=>({status,T,...e});
  try{
   let F=initial.map(f=>{pay(1+f.S.length+f.D.size);return factor(f.S,f.D);});
   function product(a,b){
    const S=[...new Set(a.S.concat(b.S))].sort((a,b)=>a-b),I=a.S.map(v=>S.indexOf(v)),J=b.S.map(v=>S.indexOf(v)),D=new Map();
    pay(1+S.length+a.D.size+b.D.size);T.products++;
    const A=[...a.D].map(([key,v])=>{const [s,d]=key.split(":");return [s,Number(d),v];}),B=[...b.D].map(([key,v])=>{const [s,d]=key.split(":");return [s,Number(d),v];});
    for(const [x,h,u] of A)for(const [y,l,v] of B){pay(1+S.length);T.pairs++;if(h+l>k)continue;const q=Array(S.length).fill(0);for(let i=0;i<I.length;i++)q[I[i]]=Number(x[i]);for(let i=0;i<J.length;i++)q[J[i]]=mod(q[J[i]]+Number(y[i]));insert(D,q.join("")+":"+(h+l),R.mul(u,v));}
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
     for(const [key,u] of a.D){pay();const [x,d]=key.split(":"),h=Number(d);for(const [y,l,v] of parts[mod(-Number(x[i]))]){pay(1+S.length);T.pairs++;T.projections++;if(h+l>k)continue;const q=Array(S.length).fill(0);for(let t=0;t<I.length;t++)if(I[t]>=0)q[I[t]]=Number(x[t]);for(let t=0;t<J.length;t++)if(J[t]>=0)q[J[t]]=mod(q[J[t]]+Number(y[t]));insert(D,q.join("")+":"+(h+l),R.mul(u,v));}}
     F.push(factor(S,D));
    }
    if(!D.size){T.completed=true;return out("VALUE",{value:R.zero});}
   }
   let a=factor([],new Map([[":0",R.one]]));for(const f of F)a=product(a,f);
   T.completed=true;return out("VALUE",{value:a.D.get(":"+k)??R.zero});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"coefficient work/term cap"});throw e;}
 }

 function count(C,n,B=range(C.length),P=[],opt={}){
  const cap=opt.work??2000000,stop=Symbol();let work=0;
  function pay(v=1){if(v>cap-work)throw stop;work+=v;}
  try{
   pay(n+C.length+B.length);const g=W.chart(C,n,B,P,pay);
   if(g.inconsistent)return {status:"COUNT",kind:"affine",count:"0",T:{work,rank:null}};
   const rows=opt.fullRows?g.U:g.rows,k=g.k,idx=new Map(rows.map((r,i)=>[r,i]));
   let F=rows.map((_,i)=>({S:[i],D:new Map([["2:0",1n]])}));
   for(const j of g.V){const S=C[j].filter(r=>idx.has(r)).map(r=>idx.get(r)).sort((a,b)=>a-b),D=new Map([["0".repeat(S.length)+":0",1n]]);if(k)D.set("1".repeat(S.length)+":1",1n);F.push({S,D});pay(1+S.length);}
   const q=run(rows.length,k,rows,F,{...opt,work:cap-work},{rank:g.rank});
   q.T.work+=work;if(q.status!=="VALUE")return q;
   return {status:"COUNT",kind:"coefficient",count:q.value.toString(),T:q.T};
  }catch(e){if(e===stop)return {status:"UNKNOWN",reason:"chart work cap",T:{work,rank:null}};throw e;}
 }
 // Compiled mixed pure-phase packets use common integer denominators.
 // Each packet is the complete local Fourier expansion, not a sample.
 // The producer supplies coefficients; this generic contraction does
 // not certify that they describe the caller's original source.
 function contractPackets(n,k,packets,opt={}){
  ck(Number.isSafeInteger(n)&&n>=0&&Number.isSafeInteger(k)&&k>=0&&Array.isArray(packets),"packet scope");
  const R={one:[1n,0n],zero:[0n,0n],add:([a,b],[c,d])=>[a+c,b+d],mul:([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],isZero:([a,b])=>a===0n&&b===0n};
  let denominator=1n,setup=0;const initial=[],cap=opt.work??2000000,stop=Symbol();
  const pay=v=>{if(v>cap-setup)throw stop;setup+=v;};
  try{pay(1+n+packets.length);
  for(const f of packets){
   pay(1+f.scope.length+f.terms.length);
   ck(Array.isArray(f.scope)&&f.scope.every((i,j)=>Number.isInteger(i)&&i>=0&&i<n&&(!j||f.scope[j-1]<i)),"packet axes");
   const d=BigInt(f.denominator);ck(d>0n,"packet denominator");denominator*=d;
   const D=new Map();for(const t of f.terms){pay(1+f.scope.length);ck(typeof t.charge==="string"&&t.charge.length===f.scope.length&&/^[012]*$/.test(t.charge)&&Number.isSafeInteger(t.degree)&&t.degree>=0,"packet term");
    if(t.degree>k)continue;const key=t.charge+":"+t.degree,v=t.value.map(BigInt);ck(v.length===2,"Eisenstein pair");
    const z=R.add(D.get(key)??R.zero,v);if(R.isZero(z))D.delete(key);else D.set(key,z);if(D.size>(opt.termLimit??100000))throw stop;
   }initial.push({S:f.scope,D});
  }
  const q=run(n,k,range(n),initial,{...opt,work:cap-setup},{},R);q.T.work+=setup;if(q.status!=="VALUE")return q;
  return {status:"VALUE",numerator:q.value.map(String),denominator:denominator.toString(),T:q.T};
  }catch(e){if(e===stop)return {status:"UNKNOWN",reason:"packet setup cap",T:{work:setup}};throw e;}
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
 return {count,replay,acquire,verifyReturn,contractPackets};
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

function mixedControls(E){
 const O=[[1n,0n],[0n,1n],[-1n,-1n]],add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],mod=x=>(x%3+3)%3,range=n=>Array.from({length:n},(_,i)=>i);
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369912,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function pts(n){return range(3**n).map(i=>range(n).map(()=>{let a=i%3;i=Math.floor(i/3);return a;}));}
 // Independent exhaustive local DFT oracle for the Python Gauss compiler's packet contract.
 function phasePacket(scope,terms,degree=0){
  const n=scope.length,points=pts(n),out=[];
  for(const a of points){let v=[0n,0n];for(const x of points){const e=terms.reduce((s,[m,c])=>s+c*m.reduce((p,i)=>p*x[i],1),0)-a.reduce((s,b,i)=>s+b*x[i],0);v=add(v,O[mod(e)]);}
   if(v.some(Boolean))out.push({charge:a.join(""),degree,value:v.map(String)});
  }return {scope,denominator:String(3**n),terms:out};
 }
 function bin(scope){return {scope,denominator:"1",terms:[{charge:"0".repeat(scope.length),degree:0,value:["1","0"]},{charge:"1".repeat(scope.length),degree:1,value:["1","0"]}]};}
 const T={queries:0,points:0,localPackets:0,cubic:0,quadratic:0,caps:0};let strict;
 for(let t=0;t<180;t++){
  const n=3+rnd(4),k=rnd(4),factors=[],phases=[];
  for(let i=0;i<3;i++){const S=[...new Set([rnd(n),rnd(n),rnd(n)])].sort((a,b)=>a-b);factors.push(S);}
  for(let i=0;i<4;i++){const S=range(n).filter(()=>rnd(2)===0).slice(0,3);if(!S.length)S.push(rnd(n));const m=range(S.length),terms=[[m,1+rnd(2)]];phases.push({S,terms});T.cubic+=m.length===3;T.quadratic+=m.length===2;}
  if(t===0){phases.length=0;phases.push({S:[0,1,2],terms:[[[0,1,2],1]]},{S:[1,2],terms:[[[0,1],2]]});}
  const F=factors.map(bin).concat(phases.map(p=>phasePacket(p.S,p.terms)));T.localPackets+=F.length;let ans=[0n,0n];
  for(const x of pts(n)){T.points++;let d=0;for(const p of phases)for(const [m,c] of p.terms)d+=c*m.reduce((a,i)=>a*x[p.S[i]],1);
   for(let b=0;b<2**factors.length;b++){const selected=factors.filter((_,i)=>b>>i&1);if(selected.length!==k)continue;ans=add(ans,O[mod(d+selected.flat().reduce((s,i)=>s+x[i],0))]);}}
  const z=E.contractPackets(n,k,F,{work:10000000}),den=BigInt(z.denominator),num=z.numerator.map(BigInt);
  ck(z.status==="VALUE"&&num.every((a,i)=>a*3n**BigInt(n)===ans[i]*den),"mixed coefficient DFT oracle");T.queries++;
  if(t===0)strict={n,k,factors,phases,result:z,reference:ans.map(String)};
  ck(E.contractPackets(n,k,F,{work:0}).status==="UNKNOWN","cap");T.caps++;
 }return {T,strict};
}
module.exports.mixedControls=mixedControls;
