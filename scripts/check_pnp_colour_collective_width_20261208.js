// Johl Brown / DASHI. Exact false-twin colour support quotient and uncompressed collective boundary obstruction. Classical neighbourhood diversity and graphic matroid rank.
function twinAcquire(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 function quotient(n,E){
  ck(Number.isSafeInteger(n)&&n>=1&&Array.isArray(E),"source");
  const N=Array.from({length:n},()=>new Set());
  for(let e of E){ck(Array.isArray(e)&&e.length===2&&e.every(v=>Number.isSafeInteger(v)&&v>=0&&v<n)&&e[0]!==e[1],"edge");let [u,v]=e;N[u].add(v);N[v].add(u)}
  let groups=[],by=new Map(),owner=[];
  for(let v=0;v<n;v++){let key=[...N[v]].sort((a,b)=>a-b).join(",");if(!by.has(key)){by.set(key,groups.length);groups.push([])}let i=by.get(key);groups[i].push(v);owner[v]=i}
  let Q=[],seen=new Set();for(let [u,v] of E){let i=owner[u],j=owner[v];ck(i!==j,"independent class");let a=Math.min(i,j),b=Math.max(i,j),k=a+","+b;if(!seen.has(k)){seen.add(k);Q.push([a,b])}}
  // independently validate exact complete/empty interclass incidence
  for(let i=0;i<groups.length;i++)for(let j=i;j<groups.length;j++){let edge=seen.has(i+","+j);for(let u of groups[i])for(let v of groups[j])ck(N[u].has(v)===edge,"quotient incidence")}
  return {groups,owner,Q};
 }
 const pop=k=>Number(Boolean(k&1))+Number(Boolean(k&2))+Number(Boolean(k&4));
 const onto=(s,k)=>k===1?1n:k===2?2n**BigInt(s)-2n:3n**BigInt(s)-3n*2n**BigInt(s)+3n;
 function acquire(n,E,cap){
  ck(Number.isSafeInteger(cap)&&cap>=0,"cap");
  let work=0;const pay=k=>{if(k>cap-work)throw 0;work+=k};let q;
  try{
   // Precharge dense incidence validation and sort/key overhead conservatively
   // as abstract item operations, not elapsed machine instructions.
   pay(1+n*n+n*(E.length+1)+E.length);q=quotient(n,E);
   const {groups,owner,Q}=q,k=groups.length,adj=Array.from({length:k},()=>[]);
   Q.forEach(([u,v])=>{adj[u].push(v);adj[v].push(u)});
   let masks=Array(k).fill(0),count=0n,model=null,leaves=0;
   const weights=groups.map(g=>{pay(1+g.length);return Array.from({length:8},(_,m)=>m?onto(g.length,pop(m)):0n)});
   function go(i,w){pay(1);if(i===k){count+=w;leaves++;if(!model)model=owner.map(j=>[0,1,2].find(a=>masks[j]&(1<<a)));return}
    for(let m=1;m<8;m++){pay(1+adj[i].length);if(!weights[i][m]||adj[i].some(j=>j<i&&(m&masks[j])))continue;masks[i]=m;go(i+1,w*weights[i][m]);masks[i]=0}
   }
   go(0,1n);if(model)ck(E.every(([u,v])=>model[u]!==model[v]),"original witness");
   return {status:count?"WITNESS":"EMPTY",count:String(count),model,work,classes:k,leaves};
  }catch(e){if(e instanceof RangeError)return {status:"UNKNOWN",work:cap,classes:q?.groups.length,reason:"resource"};if(e!==0)throw e;return {status:"UNKNOWN",work,classes:q?.groups.length}}
 }
 // Balanced edge cut: exact graphic rank and collective span intersection.
 function rank(n,E){let p=Array.from({length:n},(_,i)=>i);const root=i=>{while(i!==p[i])i=p[i];return i};let r=0;for(let [u,v] of E){let a=root(u),b=root(v);if(a!==b){p[a]=b;r++}}return r}
 function cut(n,A,B){return rank(n,A)+rank(n,B)-rank(n,[...A,...B])}
 function bip(k){return Array.from({length:k*k},(_,i)=>[Math.floor(i/k),k+i%k])}

 // Source decision policy: bipartiteness is a witness route, not a
 // count oracle. It also works when the twin quotient has no compression.
 function bipartite(n,E,cap){
  ck(Number.isSafeInteger(n)&&n>=1&&Array.isArray(E)&&Number.isSafeInteger(cap)&&cap>=0,"parameters");
  let work=0;const pay=k=>{if(k>cap-work)throw 0;work+=k};
  try{
   pay(n+E.length);let adj=Array.from({length:n},()=>[]);
   for(let e of E){ck(Array.isArray(e)&&e.length===2&&e.every(v=>Number.isSafeInteger(v)&&v>=0&&v<n)&&e[0]!==e[1],"edge");let [u,v]=e;adj[u].push(v);adj[v].push(u)}
   let x=Array(n).fill(-1),conflict=false;
   for(let v=0;v<n;v++)if(x[v]<0){x[v]=0;let Q=[v];for(let j=0;j<Q.length;j++){pay(1);let u=Q[j];for(let w of adj[u]){pay(1);if(x[w]<0){x[w]=1-x[u];Q.push(w)}else if(x[w]===x[u])conflict=true}}}
   if(conflict)return {status:"NOT_BIPARTITE",work};
   pay(E.length);ck(E.every(([u,v])=>x[u]!==x[v]),"original witness");return {status:"WITNESS",model:x,work};
  }catch(e){if(e!==0)throw e;return {status:"UNKNOWN",work}}
 }
 function policy(n,E,caps,T,A){
  ck(caps&&["bipartite","quotient","chart","tension","pc3"].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0),"caps");
  let receipts={};const b=bipartite(n,E,caps.bipartite);receipts.bipartite=b.work;
  if(b.status==="WITNESS")return {...b,method:"bipartite",receipts};
  let q=acquire(n,E,caps.quotient);receipts.quotient=q.work;
  if(q.status!=="UNKNOWN")return {...q,method:"quotient-count",receipts};
  // Reserve construction separately from the tension kernel. No
  // cross-kernel equivalence of meters is assumed.
  const reserve=BigInt(n+E.length+1)**2n+BigInt(n+1)*BigInt(E.length+1);
  if(reserve<=BigInt(caps.chart)){
   receipts.chart=Number(reserve);
   try{let t=T.chart(n,E),r=T.count(t,caps.tension);receipts.tension=r.work;
    if(r.status!=="UNKNOWN")return {...r,method:"tension-count",receipts};
   }catch(e){if(!(e instanceof RangeError))throw e;receipts.tension=caps.tension;}
  }
  // Degree-three refutation only; no-refutation is not SAT.
  if(caps.pc3>0){
   // Precharge source construction before building dense exponent keys.
   let initial=(BigInt(n)+BigInt(E.length)+1n)*(BigInt(n)+1n)*8n;
   if(initial<=BigInt(caps.pc3)){
    let F=A.graph(n,E),p=A.saturate(n,F,3,caps.pc3-Number(initial));receipts.pc3=Number(initial)+p.work;
    if(p.status==="EMPTY"){let proof=A.trim(p);A.replay(n,F,3,proof);return {status:"EMPTY",method:"strict-pc3",proof,receipts}}
   }
  }
  return {status:"UNKNOWN",method:"refusal",receipts};
 }
 function crown(k){return bip(k).filter(([u,v])=>u!==v-k)}
 // An exact colour-refutation in a quotient lifts into the original
 // induced representative subgraph by variable renaming.
 function quotientProof(A,n,E,B,cap){
  const q=quotient(n,E),k=q.groups.length,F=A.graph(k,q.Q),p=A.saturate(k,F,B,cap);
  if(p.status!=="EMPTY")return {status:p.status,work:p.work};
  let t=A.trim(p);A.replay(k,F,B,t);
  const rep=q.groups.map(g=>g[0]),edgeMap=new Map(E.map(([u,v],i)=>[Math.min(u,v)+","+Math.max(u,v),i]));
  let mapped=t.lines.map(a=>{
   let poly=new Map([...a.p].map(([key,c])=>{let e=Array(n).fill(0);key.split(",").map(Number).forEach((v,j)=>e[rep[j]]=v);return [e.join(","),c]}));
   let extra=a.extra;if(a.rule==="ax"){if(extra<k)extra=rep[extra];else{let [u,v]=q.Q[extra-k].map(j=>rep[j]);extra=n+edgeMap.get(Math.min(u,v)+","+Math.max(u,v));}}
   if(a.rule==="mul")extra=rep[extra];return {...a,p:poly,extra};
  });
  const result={...t,lines:mapped};A.replay(n,A.graph(n,E),B,result);
  return {status:"EMPTY",classes:k,sourceWork:p.work,retained:mapped.length,occurrences:mapped.reduce((s,a)=>s+a.p.size,0)};
 }
 function policyCampaign(T,A){
  let counts={},tests=0,refusals=0;
  const caps={bipartite:100000,quotient:1000000,chart:100000,tension:100000,pc3:100000};
  for(let n=1;n<=5;n++){let P=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)P.push([u,v]);
   for(let mask=0;mask<2**P.length;mask++){let E=P.filter((_,i)=>mask>>i&1),a=policy(n,E,caps,T,A),expected=T.count(T.chart(n,E),1000000,"tree");ck(a.status===expected.status,"policy original parity");if(a.model)ck(E.every(([u,v])=>a.model[u]!==a.model[v]),"policy witness");counts[a.method]=(counts[a.method]||0)+1;tests++}}
  let controls=[];for(let k of [4,8,16,32,64]){let E=crown(k),q=quotient(2*k,E),r=policy(2*k,E,caps,T,A);ck(q.groups.length===2*k&&r.status==="WITNESS"&&r.method==="bipartite","twin-free escape");controls.push({k,classes:q.groups.length,work:r.receipts.bipartite,widthLower:Math.max(0,Math.ceil(k/4-3))})}
  let E=[];const s=4;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let u=0;u<s;u++)for(let v=0;v<s;v++)E.push([i*s+u,j*s+v]);let p=quotientProof(A,4*s,E,3,100000);ck(p.status==="EMPTY"&&p.classes===4,"blow-up proof lift");
  let P=[[0,1],[1,2],[2,0]],r=policy(3,P,{bipartite:0,quotient:0,chart:0,tension:0,pc3:0},T,A);ck(r.status==="UNKNOWN","refusal");refusals++;
  // Force original tension and strict negative routes on disjoint controls.
  let z=policy(3,P,{bipartite:0,quotient:0,chart:1000,tension:10000,pc3:0},T,A);ck(z.status==="WITNESS"&&z.method==="tension-count","forced tension");
  let K=[];for(let u=0;u<4;u++)for(let v=u+1;v<4;v++)K.push([u,v]);z=policy(4,K,{bipartite:0,quotient:0,chart:0,tension:0,pc3:100000},T,A);ck(z.status==="EMPTY"&&z.method==="strict-pc3","forced strict proof");
  return {tests,counts,controls,blowup:p,refusals,forcedRoutes:2,status:"PASS"};
 }
 function campaign(){
  let graphs=0,points=0,balancedCuts=0,minima=[];
  for(let n=1;n<=5;n++){let P=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)P.push([u,v]);
   for(let s=0;s<2**P.length;s++){let E=P.filter((_,i)=>s>>i&1),N=0;for(let j=0;j<3**n;j++){let z=j,x=Array.from({length:n},()=>{let a=z%3;z=Math.floor(z/3);return a});N+=Number(E.every(([u,v])=>x[u]!==x[v]));points++}let a=acquire(n,E,1000000);ck(BigInt(a.count)===BigInt(N),"exact quotient count");graphs++}
  }
  for(let k=2;k<=4;k++){let E=bip(k),m=E.length,lo=Infinity;for(let s=0;s<2**m;s++){let A=[],B=[];E.forEach((e,i)=>(s>>i&1?A:B).push(e));if(3*A.length<m||3*B.length<m)continue;let w=cut(2*k,A,B);ck(4*(rank(2*k,A)+1)**2>=16*A.length&&4*(rank(2*k,B)+1)**2>=16*B.length,"rank edge envelope");ck(4*(w+1)>=k,"width lower bound");lo=Math.min(lo,w);balancedCuts++}minima.push({k,min:lo})}
  let family=[];for(let k of [4,8,16,32,64,128]){let E=bip(k),a=acquire(2*k,E,100000000);ck(a.classes===2&&BigInt(a.count)===6n*2n**BigInt(k)-6n,"closed bipartite count");family.push({k,vertices:2*k,edges:E.length,widthLower:Math.max(0,Math.ceil(k/4-1)),count:a.count,work:a.work,classes:a.classes,leaves:a.leaves})}
  ck(acquire(8,bip(4),0).status==="UNKNOWN","cap");
  return {graphs,points,balancedCuts,minima,family,status:"PASS"}
 }
 return {quotient,acquire,rank,cut,bip,campaign,bipartite,policy,quotientProof,policyCampaign}
}
if(typeof module!=="undefined"){module.exports=twinAcquire();if(require.main===module)console.log(JSON.stringify({width:module.exports.campaign(),policy:module.exports.policyCampaign(require('./check_pnp_colour_tension_20261208.js'),require('./check_pnp_strict_pc3_echelon_20261208.js'))},null,2));}
