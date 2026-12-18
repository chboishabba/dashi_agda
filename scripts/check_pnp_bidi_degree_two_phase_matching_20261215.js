"use strict";
// Classical Edmonds matching / Gallai-Edmonds / Tutte; signed exact-one degree-two scope only. Johl Brown / DASHI, agent-assisted.
function engine(){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 // Edmonds alternating-forest blossom contraction, unweighted maximum matching.
 function maximum(N,edges,skip,pay,T){
  const g=Array.from({length:N},()=>[]);for(const [u,v] of edges){pay();if(u!==skip&&v!==skip){g[u].push(v);g[v].push(u);}}
  const match=Array(N).fill(-1);
  for(let root=0;root<N;root++)if(root!==skip&&match[root]<0){
   const p=Array(N).fill(-1),base=range(N),used=Array(N).fill(false),q=[root];used[root]=true;
   function lca(a,b){const seen=new Set();for(;;){pay();a=base[a];seen.add(a);if(match[a]<0)break;a=p[match[a]];}for(;;){pay();b=base[b];if(seen.has(b))return b;b=p[match[b]];}}
   function mark(v,b,c,bl){while(base[v]!==b){pay();bl[base[v]]=bl[base[match[v]]]=true;p[v]=c;c=match[v];v=p[match[v]];}}
   let end=-1;
   for(let h=0;h<q.length&&end<0;h++){const v=q[h];for(const u of g[v]){pay();if(base[v]===base[u]||match[v]===u)continue;
    if(u===root||(match[u]>=0&&p[match[u]]>=0)){
     const b=lca(v,u),bl=Array(N).fill(false);mark(v,b,u,bl);mark(u,b,v,bl);T.blossoms++;
     for(let i=0;i<N;i++){pay();if(bl[base[i]]){base[i]=b;if(!used[i]){used[i]=true;q.push(i);}}}
    }else if(p[u]<0){p[u]=v;if(match[u]<0){end=u;break;}const a=match[u];used[a]=true;q.push(a);}
   }}
   if(end>=0){T.augments++;while(end>=0){pay();const v=p[end],old=match[v];match[v]=end;match[end]=v;end=old;}}
  }
  return match;
 }
 function barrier(N,edges,B){
  ck(Array.isArray(B)&&new Set(B).size===B.length&&B.every(v=>Number.isInteger(v)&&v>=0&&v<N),"barrier vertices");
  const b=new Set(B),g=Array.from({length:N},()=>[]);for(const [u,v] of edges)if(!b.has(u)&&!b.has(v)){g[u].push(v);g[v].push(u);}
  const seen=new Set(b),sizes=[];
  for(let r=0;r<N;r++)if(!seen.has(r)){const q=[r];seen.add(r);for(let i=0;i<q.length;i++)for(const s of g[q[i]])if(!seen.has(s)){seen.add(s);q.push(s);}sizes.push(q.length);}
  return {odd:sizes.filter(x=>x%2).length,sizes};
 }
 function graphSolve(N,edges,pay,T){
  const m=maximum(N,edges,-1,pay,T),size=m.filter(x=>x>=0).length;
  if(size===N)return {status:"WITNESS",match:m};
  // Gallai-Edmonds D = vertices omitted by some maximum matching.
  // A=N(D)\\D is a Tutte barrier when no perfect matching exists.
  const D=new Set();for(let v=0;v<N;v++){pay();T.exposureQueries++;if(maximum(N,edges,v,pay,T).filter(x=>x>=0).length===size)D.add(v);}
  const A=new Set();for(const [u,v] of edges){pay();if(D.has(u)&&!D.has(v))A.add(v);if(D.has(v)&&!D.has(u))A.add(u);}
  const B=[...A];pay(N+edges.length);const z=barrier(N,edges,B);ck(z.odd>B.length,"Tutte barrier acquisition");return {status:"REFUSED",barrier:B};
 }
 // Each factor is a signed exact-one, literal [variable,bit].
 function graph(k,F,pay=()=>{}){
  ck(Number.isInteger(k)&&k>=0&&F.every(a=>new Set(a.map(l=>l[0])).size===a.length&&a.every(([p,b])=>Number.isInteger(p)&&p>=0&&p<k&&(b===0||b===1))),"factor source");
  const occ=Array.from({length:k},()=>[]);for(let r=0;r<F.length;r++)for(const [p,b] of F[r]){pay();occ[p].push([r,b]);}
  if(occ.some(a=>a.length>2))return null;
  let N=F.length;const edges=[],meta=[],optional=[];
  function edge(u,v,p,b){pay();edges.push([u,v]);meta.push({p,b});}
  for(let p=0;p<k;p++){
   const a=occ[p];if(!a.length)continue;const [r,b]=a[0];
   if(a.length===1){const d=N++;optional.push(d);edge(r,d,p,b);}
   else {const [s,c]=a[1];if(b===c)edge(r,s,p,b);else {const d=N++;edge(r,d,p,b);edge(s,d,p,c);}}
  }
  if(N%2)optional.push(N++);
  for(let i=0;i<optional.length;i++)for(let j=i+1;j<optional.length;j++)edge(optional[i],optional[j],-1,0);
  return {N,edges,meta,occ};
 }
 function factors(k,F,opt={}){
  const T={work:0,augments:0,blossoms:0,exposureQueries:0},cap=opt.work??10000000,stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;};
  try{
   pay(1+k+F.length);const g=graph(k,F,pay);if(!g)return {status:"UNKNOWN",reason:"phase occurrence exceeds two",T};
   const z=graphSolve(g.N,g.edges,pay,T);
   if(z.status==="REFUSED")return {...z,T,vertices:g.N,edges:g.edges.length};
   const x=g.occ.map(a=>a.length?a[0][1]^1:0),seen=new Set();
   for(let u=0;u<g.N;u++)if(u<z.match[u]){
    const v=z.match[u],i=g.edges.findIndex(([a,b])=>a===u&&b===v||a===v&&b===u);pay(g.edges.length);ck(i>=0,"matching edge");const {p,b}=g.meta[i];if(p>=0){ck(!seen.has(p),"phase chosen once");seen.add(p);x[p]=b;}
   }
   ck(F.every(a=>a.filter(([p,b])=>x[p]===b).length===1),"factor endpoint");
   return {status:"WITNESS",x,T,vertices:g.N,edges:g.edges.length};
  }catch(e){if(e===stop)return {status:"UNKNOWN",reason:"cap",T};throw e;}
 }
 function replayFactors(k,F,z){
  if(z.status==="UNKNOWN")return;
  if(z.status==="WITNESS"){ck(Array.isArray(z.x)&&z.x.length===k&&z.x.every(b=>b===0||b===1)&&F.every(a=>a.filter(([p,b])=>z.x[p]===b).length===1),"factor witness");return;}
  const g=graph(k,F);ck(g&&z.status==="REFUSED","factor refusal scope");const b=barrier(g.N,g.edges,z.barrier);ck(b.odd>z.barrier.length,"Tutte odd component inequality");return b;
 }

 function exceptions(k,F){
  const d=Array(k).fill(0);for(const a of F)for(const [p] of a)d[p]++;
  return range(k).filter(p=>d[p]>2);
 }
 // Exact restriction by exceptional phase choices, then original
 // signed exact-one unit closure. No new phase identifications.
 function restrict(k,F,X,b,pay=()=>{}){
  const x=Array(k).fill(-1);for(let i=0;i<X.length;i++)x[X[i]]=Number(b>>BigInt(i)&1n);
  for(;;){let changed=false;const G=[];
   for(const a of F){pay(1+a.length);const yes=a.filter(([p,v])=>x[p]===v).length,L=a.filter(([p])=>x[p]<0);
    if(yes>1||yes===0&&!L.length)return {impossible:true};
    if(yes===1||L.length===1){
     for(const [p,v] of L){x[p]=yes===1?v^1:v;changed=true;}
    }else G.push(L);
   }
   if(!changed)return {x,F:G};
  }
 }
 function parameter(k,F,opt={}){
  const X=exceptions(k,F),cap=opt.work??10000000,T={work:0,exceptional:X.length,leaves:0,unitRefusals:0,matchingRefusals:0,matchingWork:0},proof=[],stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;};
  const out=(status,e={})=>({status,T,...e});
  if(X.length>(opt.exceptionLimit??16))return out("UNKNOWN",{reason:"exception cap"});
  try{
   pay(k+F.reduce((s,a)=>s+1+a.length,0));
   for(let b=0n;b<(1n<<BigInt(X.length));b++){
    pay(1+X.length);T.leaves++;const g=restrict(k,F,X,b,pay);
    if(g.impossible){T.unitRefusals++;proof.push({kind:"unit"});continue;}
    const z=factors(k,g.F,{work:cap-T.work});pay(z.T.work);T.matchingWork+=z.T.work;
    if(z.status==="UNKNOWN")return out("UNKNOWN",{reason:z.reason});
    if(z.status==="REFUSED"){T.matchingRefusals++;proof.push({kind:"matching",barrier:z.barrier});continue;}
    const x=g.x.map((a,p)=>a<0?z.x[p]:a);ck(F.every(a=>a.filter(([p,v])=>x[p]===v).length===1),"parameter witness");return out("WITNESS",{x});
   }return out("REFUSED",{proof});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"cap"});throw e;}
 }
 function replayParameter(k,F,z){
  if(z.status==="UNKNOWN")return;
  if(z.status==="WITNESS"){replayFactors(k,F,z);return;}
  const X=exceptions(k,F);ck(z.status==="REFUSED"&&Array.isArray(z.proof)&&BigInt(z.proof.length)===(1n<<BigInt(X.length)),"all exceptional assignments");
  for(let i=0;i<z.proof.length;i++){
   const g=restrict(k,F,X,BigInt(i)),p=z.proof[i];
   if(p.kind==="unit")ck(g.impossible,"unit refusal");
   else {ck(!g.impossible&&p.kind==="matching","matching leaf");replayFactors(k,g.F,{status:"REFUSED",barrier:p.barrier});}
  }
 }
 // Original live two-payer geometry + deterministic exact signed row
 // simplification. Keep complete occurrence incidence for reopening.
 function chart(C,n,bank,pins,pay=()=>{}){
  ck(Number.isInteger(n)&&n>=0&&n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source");
  ck(new Set(bank).size===bank.length&&bank.every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&new Set(pins).size===pins.length&&pins.every(j=>bank.includes(j)),"scope");
  const paid=new Set();for(const j of pins)for(const r of C[j]){ck(!paid.has(r),"disjoint pins");paid.add(r);}
  const V=bank.filter(j=>pins.includes(j)||C[j].every(r=>!paid.has(r))),post=Array.from({length:n},()=>[]),adj=Array.from({length:C.length},()=>[]);
  for(const j of V)for(const r of C[j]){pay();post[r].push(j);}
  for(const a of post)if(a.length===2){adj[a[0]].push(a[1]);adj[a[1]].push(a[0]);}
  const phase=Array(C.length).fill(-1),sign=Array(C.length).fill(0);let k=0;
  for(const j of V)if(phase[j]<0){const q=[j];phase[j]=k;for(let i=0;i<q.length;i++)for(const u of adj[q[i]]){pay();const v=q[i];if(phase[u]<0){phase[u]=k;sign[u]=sign[v]^1;q.push(u);}else if(sign[u]===sign[v])return {impossible:true,reason:"odd phase"};}k++;}
  const x=Array(k).fill(-1),forms=post.map(a=>{const f=new Map();for(const j of a){pay();const p=phase[j],v=f.get(p)||[0,0];v[sign[j]^1]++;f.set(p,v);}return [...f];});
  let F=[];for(;;){let changed=false;F=[];const seen=new Set();
   for(const f of forms){let base=0,L=[];for(const [p,a] of f){pay();if(x[p]>=0)base+=a[x[p]];else{base+=Math.min(...a);if(a[0]!==a[1])L.push([p,Number(a[1]>a[0]),Math.abs(a[1]-a[0])]);}}
    if(base>1||base===0&&!L.some(a=>a[2]===1))return {impossible:true,reason:"original row"};
    let force=L.filter(a=>base===1||a[2]>1).map(([p,b])=>[p,b^1]);const one=L.filter(a=>a[2]===1).map(([p,b])=>[p,b]);
    if(base===0&&one.length===1)force.push(one[0]);
    if(force.length){for(const [p,b] of force){if(x[p]>=0&&x[p]!==b)return {impossible:true,reason:"unit conflict"};if(x[p]<0){x[p]=b;changed=true;}}}
    else if(base===0){one.sort((a,b)=>a[0]-b[0]);const key=JSON.stringify(one);if(!seen.has(key)){seen.add(key);F.push(one);}}
   }
   if(!changed)break;
  }
  return {V,phase,sign,k,x,F};
 }
 function solve(C,n,bank=range(C.length),pins=[],opt={}){
  const T={chartWork:0},cap=opt.work??10000000,stop=Symbol(),pay=(a=1)=>{if(a>cap-T.chartWork)throw stop;T.chartWork+=a;};
  try{
   pay(n+C.length+bank.length);const g=chart(C,n,bank,pins,pay);
   if(g.impossible)return {status:"REFUSED",kind:"chart",T};
   const z=opt.parameter===true?parameter(g.k,g.F,{...opt,work:cap-T.chartWork}):factors(g.k,g.F,{work:cap-T.chartWork});T.matching=z.T;T.phases=g.k;T.factors=g.F.length;
   if(z.status==="UNKNOWN")return {...z,T};
   if(z.status==="REFUSED")return opt.parameter===true?{status:"REFUSED",kind:"parameter",proof:z.proof,T}:{status:"REFUSED",kind:"matching",barrier:z.barrier,T};
   const W=g.V.filter(j=>((g.x[g.phase[j]]<0?z.x[g.phase[j]]:g.x[g.phase[j]])^g.sign[j])===1);
   ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n&&pins.every(j=>W.includes(j)),"original endpoint");return {status:"WITNESS",W,T};
  }catch(e){if(e===stop)return {status:"UNKNOWN",reason:"chart cap",T};throw e;}
 }
 function replay(C,n,bank,pins,z){
  if(z.status==="UNKNOWN")return;
  if(z.status==="WITNESS"){ck(z.W.length===n/3&&new Set(z.W).size===z.W.length&&z.W.every(j=>bank.includes(j))&&pins.every(j=>z.W.includes(j))&&new Set(z.W.flatMap(j=>C[j])).size===n,"original witness");return;}
  const g=chart(C,n,bank,pins);ck(z.status==="REFUSED","status");
  if(z.kind==="chart"){ck(g.impossible,"original phase refusal");return;}
  if(z.kind==="parameter"){ck(!g.impossible,"parameter chart");return replayParameter(g.k,g.F,{status:"REFUSED",proof:z.proof});}
  ck(z.kind==="matching"&&!g.impossible,"matching scope");return replayFactors(g.k,g.F,{status:"REFUSED",barrier:z.barrier});
 }
 // Original proof return: a cover contained in V would satisfy the
 // exact contracted source. Preserve every excluded original payer.
 // Optional bounded reopening shrinks this demand without assuming
 // recognition is monotone under enlarging the carrier.
 function acquire(C,n,bank,pins,opt={}){
  ck(new Set(bank).size===bank.length&&bank.every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&new Set(pins).size===pins.length&&pins.every(j=>bank.includes(j))&&new Set(pins.flatMap(j=>C[j])).size===3*pins.length,"query scope");
  const P=new Set(pins.flatMap(j=>C[j])),V=bank.filter(j=>pins.includes(j)||C[j].every(r=>!P.has(r))),T={queries:0,work:0,reopened:0};
  const cap=opt.work??10000000;
  function query(B){const q=solve(C,n,B,[],{...opt,work:Math.max(0,cap-T.work)});T.queries++;T.work+=q.T.chartWork+(q.T.matching?.work??0);replay(C,n,B,[],q);return q;}
  let B=V.slice(),q=query(B);
  if(q.status!=="REFUSED")return {...q,returnWork:T};
  for(const j of C.map((_,j)=>j).filter(j=>!B.includes(j)).slice(0,opt.reopen??0)){
   if(T.work>=cap)break;const A=B.concat(j),z=query(A);if(z.status==="REFUSED"){B=A;q=z;T.reopened++;}
  }
  const cert={bank:B,proof:q},E=C.map((_,j)=>j).filter(j=>!B.includes(j));
  return {status:"REFUSED",cert,E,returnWork:T};
 }
 function verifyReturn(C,n,cert){
  ck(cert.proof.status==="REFUSED","return refusal");
  replay(C,n,cert.bank,[],cert.proof);
  return C.map((_,j)=>j).filter(j=>!cert.bank.includes(j));
 }
 return {factors,replayFactors,solve,replay,chart,acquire,verifyReturn,parameter,replayParameter,exceptions};
}
function controls(E){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=369531,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const T={factorQueries:0,assignments:0,factorWitness:0,factorRefused:0,blossoms:0,sourceQueries:0,sourceSubsets:0,sourceWitness:0,sourceRefused:0,sourceUnknown:0,sourceMatchingRefused:0,tamper:0,caps:0};
 for(let t=0;t<600;t++){
  const k=1+rnd(11),n=1+rnd(8),F=Array.from({length:n},()=>[]);
  for(let p=0;p<k;p++){const r=rnd(n);F[r].push([p,rnd(2)]);if(n>1&&rnd(3)!==0){const q=(r+1+rnd(n-1))%n;F[q].push([p,rnd(2)]);}}
  let yes=false;for(let b=0;b<2**k;b++){T.assignments++;if(F.every(a=>a.filter(([p,v])=>(b>>p&1)===v).length===1))yes=true;}
  const z=E.factors(k,F);E.replayFactors(k,F,z);ck(z.status===(yes?"WITNESS":"REFUSED"),"factor oracle");T.factorQueries++;T.factorWitness+=yes;T.factorRefused+=!yes;T.blossoms+=z.T.blossoms;
  if(!T.tamper&&z.status==="REFUSED"&&z.barrier.length){const b={...z,barrier:[-1]};let rejected=false;try{E.replayFactors(k,F,b)}catch(e){rejected=true;}ck(rejected,"barrier tamper");T.tamper++;}
 }
 for(let t=0;t<300;t++){
  const n=3*(2+rnd(3)),C=Array.from({length:4+rnd(9)},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]});if(t%3===0)for(let r=0;r<n;r+=3)C.push([r,r+1,r+2]);
  const Ws=[];for(let b=0;b<2**C.length;b++){T.sourceSubsets++;const w=C.map((_,j)=>j).filter(j=>b>>j&1);if(w.length===n/3&&new Set(w.flatMap(j=>C[j])).size===n)Ws.push(w);}
  for(let q=0;q<3;q++){const bank=C.map((_,j)=>j).filter(()=>rnd(5)!==0),pins=q&&bank.length?[bank[rnd(bank.length)]]:[],yes=Ws.some(w=>pins.every(j=>w.includes(j))&&w.every(j=>bank.includes(j))),z=E.solve(C,n,bank,pins);E.replay(C,n,bank,pins,z);
   if(z.status!=="UNKNOWN")ck(z.status===(yes?"WITNESS":"REFUSED"),"source oracle");T.sourceQueries++;T.sourceWitness+=z.status==="WITNESS";T.sourceRefused+=z.status==="REFUSED";T.sourceUnknown+=z.status==="UNKNOWN";T.sourceMatchingRefused+=z.kind==="matching";
  }ck(E.solve(C,n,C.map((_,j)=>j),[],{work:0}).status==="UNKNOWN","cap");T.caps++;
 }
 // Explicit non-bipartite pair-factor graph: two disconnected triangles.
 const F=Array.from({length:6},()=>[]);let k=0;for(const [u,v] of [[0,1],[1,2],[2,0],[3,4],[4,5],[5,3]]){F[u].push([k,1]);F[v].push([k++,1]);}const strict=E.factors(k,F);E.replayFactors(k,F,strict);ck(strict.status==="REFUSED"&&strict.T.blossoms>0,"odd component strict");
 return {T,strict};
}
module.exports={engine,controls};
if(require.main===module)console.log(JSON.stringify(controls(engine())));
