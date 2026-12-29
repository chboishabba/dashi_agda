// Section94: source-owned signed Toeplitz coefficient/translation sectors.
function kernel(){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},mod=x=>(x%3+3)%3,seq=n=>Array.from({length:n},(_,i)=>i),pow=(b,n)=>BigInt(b)**BigInt(n);
 function norm(F){let M=new Map();for(let c of F){c=[...new Set(c)].sort((a,b)=>a-b);if(c.some(l=>c.includes(-l)))continue;M.set(c.join(","),c)}return [...M.values()].sort((a,b)=>a.join(",").localeCompare(b.join(",")))}
 function restrict(F,i,b){let l=(i+1)*(b?1:-1);return norm(F.filter(c=>!c.includes(l)).map(c=>c.filter(x=>x!==-l)))}
 const add=(a,b,k=1)=>a.map((x,i)=>mod(x+k*b[i])),dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0));
 function pair(F,n,A,E=[],target=[],first=null){
  let y=[],N=n;for(let i=0;i<n;i++)y.push(first!==null&&i<=first?[i,Number(i===first)]:[N++,0]);
  let G=F.concat(F.map(c=>c.map(l=>{let [i,f]=y[Math.abs(l)-1];return (i+1)*((l>0)!==Boolean(f)?1:-1)}))),R=[],t=[];
  for(let r of A){let a=seq(N).map(()=>0),c=0;for(let i=0;i<n;i++){let [j,f]=y[i];a[i]+=r[i];a[j]-=r[i]*(1-2*f);c-=r[i]*f}R.push(a.map(mod));t.push(mod(-c))}
  for(let i=0;i<E.length;i++){R.push(E[i].concat(seq(N-n).map(()=>0)).map(mod));t.push(target[i])}
  return {F:G,n:N,R,t}
 }
 function roots(F,n,k,p,b=[]){
  let A=seq(k).map(i=>seq(n).map(j=>p[n-1+i-j]??0)),out=[],den,kind;
  function push(s,obs,offset,w){out.push({...s,F:norm(s.F),obs:obs.map(mod),offset:mod(offset),w})}
  if(p.length<n+k-1){
   kind="coefficient";den=pow(3,2*k);
   for(let j=0;j<n;j++){let t=p.length-n+1+j;if(t<0||t>=k)continue;let s=pair(F,n,A.slice(0,t+1),[],[],j),last=s.R.pop(),rhs=s.t.pop();s.F=s.F.concat([[j+1]]);push(s,last.map(x=>-x),rhs,-6n*pow(3,t))}
  }else{
   kind="translation";let e=b.length;ck(e<k);den=pow(3,k-e-1);
   push({F,n,R:A.slice(0,e),t:b},A[e],0,1n);
   for(let j=0;j<n;j++){let s=pair(F,n,A,A.slice(0,e),b,j);s.F=s.F.concat([[j+1]]);push(s,A[e].concat(seq(s.n-n).map(()=>0)),0,-2n)}
  }
  return {out,den,kind}
 }
 // F3 column rank capacity and exact consistency, with actual residual CNF
 // disjoint free-clause capacity. Counts Boolean completions, not F3 points.
 function cap(F,cols,target,remaining,B){
  if(F.some(c=>!c.length))return 0n;
  let M=new Map(),free=new Set();
  function reduce(a){a=a.slice();for(let [i,v] of [...M].sort((a,b)=>a[0]-b[0])){B.pay(1+a.length);if(a[i])a=add(a,v,-a[i])}return a}
  for(let j of remaining){B.pay(1+target.length);let a=reduce(cols[j]),i=a.findIndex(x=>x);if(i<0)free.add(j);else M.set(i,a.map(x=>mod(x*a[i])))}
  if(reduce(target).some(x=>x))return 0n;
  let used=new Set(),z=1n;for(let c of F){B.pay(1+c.length);let I=c.map(l=>Math.abs(l)-1);if(I.every(i=>free.has(i)&&!used.has(i))){I.forEach(i=>used.add(i));z*=pow(2,I.length)-1n}}
  return z*pow(2,free.size-used.size)
 }
 // Exact same-source signed aggregation before any acquisition. All sector
 // occurrences remain in receipt. Distinct RHS/observables never merged.
 function coalesce(out,B){
  let M=new Map();for(let [i,s] of out.entries()){let k=JSON.stringify([s.n,s.F,s.R,s.t,s.obs,s.offset]);B.pay(1+k.length);let z=M.get(k);if(!z)M.set(k,z={...s,w:0n,occ:[]});z.w+=s.w;z.occ.push([i,String(s.w)])}
  return [...M.values()]
 }
 function histogram(s,K,B){
  let cols=seq(s.n).map(i=>s.R.map(r=>r[i])),zero=seq(s.R.length).map(()=>0),T=new Map(),lost=[0n,0n,0n],stats={expanded:0,dropped:0,merged:0,peak:1};
  function put(M,F,t,o,m,x){let k=JSON.stringify([F,t,o]);B.pay(1+k.length);let v=M.get(k);if(v){v.m+=m;stats.merged++}else M.set(k,{F,t,o,m,x})}
  put(T,s.F,zero,s.offset,1n,0n);
  for(let i=0;i<s.n;i++){
   let U=new Map(),rest=seq(s.n-i-1).map(j=>i+j+1);
   for(let z of T.values())for(let b of [0,1]){B.pay();stats.expanded++;put(U,restrict(z.F,i,b),add(z.t,cols[i],b),mod(z.o+b*s.obs[i]),z.m,z.x|(BigInt(b)<<BigInt(i)))}
   let C=[];for(let z of U.values()){
    let t=add(s.t,z.t,-1),total=cap(z.F,cols,t,rest,B);if(!total)continue;
    let ext=cols.map((c,j)=>c.concat([s.obs[j]])),H=seq(3).map(d=>{let v=cap(z.F,ext,t.concat([mod(d-z.o)]),rest,B);return v<total?v:total});
    let h=H.reduce((a,b)=>a+b,0n);if(!h)continue;let c=total<h?total:h;
    C.push({z,H,total:c,priority:z.m*c})
   }
   B.pay(1+C.length*Math.ceil(Math.log2(C.length+1)));
   C.sort((a,b)=>a.priority>b.priority?-1:a.priority<b.priority?1:0);T=new Map();
   for(let [j,x] of C.entries()){
    if(j<K)put(T,x.z.F,x.z.t,x.z.o,x.z.m,x.z.x);
    else{stats.dropped++;for(let d=0;d<3;d++)lost[d]+=x.z.m*x.H[d]}
   }stats.peak=Math.max(stats.peak,T.size)
  }
  let h=[0n,0n,0n],rep=[null,null,null];for(let z of T.values()){ck(!z.F.length&&z.t.every((x,i)=>x===s.t[i]));h[z.o]+=z.m;rep[z.o]=z.x}
  return {h,lost,stats,rep}
 }
 // Section95: adaptive refinement of actual signed debt. Existing Section60
// Python refine is the mathematical donor; this is a shared-budget JS arm.
// Partition cells preserve original assignment incidences. Exact local
// histograms and label capacities stay separate from unknown frontier mass.
function adaptiveObserve(F,n,k,p,b,limit,B,intrinsic=false,audit=null,bypass=false){
 let r=roots(F,n,k,p,b),S=coalesce(r.out,B),front=[],lo=[0n,0n,0n],hi=lo.slice(),stats={cells:0,splits:0,units:0,exact:0,rankBuilds:0,rankHits:0,peak:0,components:0,componentPoints:0,intrinsicComponents:0,intrinsicPoints:0,intrinsicFreeMax:0,balanced:0},L=BigInt(n+2*k-1);
 let found=null;
 function witness(x,kind){if(!bypass||found!==null)return;let bits=seq(n).map(i=>Number(x>>BigInt(i)&1n));B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));if(F.every(c=>c.some(l=>bits[Math.abs(l)-1]===Number(l>0))))found={status:'WITNESS',witness:String(x&((1n<<BigInt(n))-1n)),bypass:kind,stats};}
 function sums(h,w){let t=h.reduce((a,b)=>a+b,0n);return h.map(v=>w*(3n*v-t))}
 function account(c,sgn){for(let d=0;d<3;d++){lo[d]+=sgn*c.lo[d];hi[d]+=sgn*c.hi[d]}}
 function prepare(s){let cols=seq(s.n).map(i=>s.R.map(row=>row[i])),ext=cols.map((c,i)=>c.concat([s.obs[i]])),tables=new Map();
  return {...s,cols,ext,tables}}
 function rankTable(s,R,ext){
  let key=JSON.stringify([R,ext]);B.pay(1+key.length);
  if(s.tables.has(key)){stats.rankHits++;return s.tables.get(key)}
  stats.rankBuilds++;let C=ext?s.ext:s.cols,M=new Map(),free=new Set(),dim=s.t.length+Number(ext);
  function reduce(x){x=x.slice();for(let [i,v] of M){B.pay(1+x.length);if(x[i])x=add(x,v,-x[i])}return x}
  // Insert in discovery order; new pivot rows are zero at every older
  // pivot, so reduction in that same order is exact.
  for(let i of R){B.pay(1+dim);let v=reduce(C[i]),j=v.findIndex(a=>a);if(j<0)free.add(i);else M.set(j,v.map(a=>mod(a*v[j])))}
  let T={reduce,free};s.tables.set(key,T);return T
 }
 function capacity(s,F,R,t,ext=false){
  let T=rankTable(s,R,ext);if(T.reduce(t).some(x=>x))return 0n;
  let used=new Set(),v=1n;for(let c of F){B.pay(1+c.length);let I=c.map(l=>Math.abs(l)-1);if(I.every(i=>T.free.has(i)&&!used.has(i))){I.forEach(i=>used.add(i));v*=pow(2,I.length)-1n}}
  return v*pow(2,T.free.size-used.size)
 }
 function convolution(a,b){B.pay(9);return seq(3).map(i=>a.reduce((v,x,j)=>v+x*b[mod(i-j)],0n))}
 function exactComponents(s,F,R,t,o,prefix){
  let candidate=prefix;
  // Separate on the original row and clause supports; no split on the
  // observable, whose histogram combines by convolution.
  let parent=new Map(R.map(i=>[i,i]));
  function root(i){while(parent.get(i)!==i){B.pay();i=parent.get(i)}return i}
  function join(I){if(!I.length)return;let a=root(I[0]);for(let i of I.slice(1)){B.pay();parent.set(root(i),a)}}
  let rows=s.R.map((row,j)=>{B.pay(1+R.length);let I=R.filter(i=>row[i]);join(I);return {I,j}});
  for(let q of rows)if(!q.I.length&&t[q.j])return [0n,0n,0n];
  for(let c of F){B.pay(1+c.length);join(c.map(l=>Math.abs(l)-1))}
  let G=new Map();for(let i of R){B.pay();let a=root(i);if(!G.has(a))G.set(a,{I:[],F:[],rows:[]});G.get(a).I.push(i)}
  for(let c of F)G.get(root(Math.abs(c[0])-1)).F.push(c);
  for(let q of rows)if(q.I.length)G.get(root(q.I[0])).rows.push(q.j);
  // Large independent unconstrained components are exact at any width;
  // other components are deliberately limited to 5 original coordinates.
  if([...G.values()].some(g=>g.I.length>5&&(g.F.length||g.rows.length)))return null;
  let H=[0n,0n,0n];H[o]=1n;
  for(let g of G.values()){stats.components++;let h=[1n,0n,0n];
   if(!g.F.length&&!g.rows.length){for(let i of g.I){B.pay();let v=[1n,0n,0n];v[s.obs[i]]+=1n;h=convolution(h,v)}}
   else {let first=true;h=[0n,0n,0n];for(let x=0;x<2**g.I.length;x++){stats.componentPoints++;B.pay(1+g.I.length*(1+g.rows.length)+g.F.reduce((a,c)=>a+1+c.length,0));let v=new Map(g.I.map((i,j)=>[i,x>>j&1]));if(g.F.every(c=>c.some(l=>v.get(Math.abs(l)-1)===Number(l>0)))&&g.rows.every(j=>mod(g.I.reduce((a,i)=>a+s.R[j][i]*v.get(i),0))===t[j])){h[mod(g.I.reduce((a,i)=>a+s.obs[i]*v.get(i),0))]++;if(bypass&&first){for(let i of g.I)if(v.get(i))candidate|=1n<<BigInt(i);first=false}}}}
   H=convolution(H,h)
  }if(bypass&&H.some(x=>x>0n))witness(candidate,'exact sector representative');return H
 }
 // Section97: existing Python component_bounds/local donor, now on the
// actual JS signed observer. Normalize the augmented original row system,
// factor the row/clauses incidence, and enumerate free Boolean coordinates
// instead of ambient coordinates. No assumption that all charts split.
function intrinsicComponents(s,F,R,t,o,prefix){
 let candidate=prefix;
 let A=s.R.map((r,j)=>R.map(i=>r[i]).concat([t[j]])),n=R.length,p=0;
 B.pay(1+A.length*(n+1));
 for(let j=0;j<n&&p<A.length;j++){
  let z=-1;for(let i=p;i<A.length;i++){B.pay();if(A[i][j]){z=i;break}}
  if(z<0)continue;[A[p],A[z]]=[A[z],A[p]];let v=A[p][j];A[p]=A[p].map(x=>mod(x*v));B.pay(n+1);
  for(let i=0;i<A.length;i++)if(i!==p&&A[i][j]){B.pay(n+1);A[i]=add(A[i],A[p],-A[i][j])}
  p++;
 }
 if(A.slice(p).some(r=>r[n]))return [0n,0n,0n];
 A=A.slice(0,p);let parent=R.map((_,i)=>i),pos=new Map(R.map((i,j)=>[i,j]));
 function root(i){while(parent[i]!==i){B.pay();i=parent[i]}return i}
 function join(I){if(!I.length)return;let a=root(I[0]);for(let i of I.slice(1)){B.pay();parent[root(i)]=a}}
 let clauses=F.map(c=>c.map(l=>[pos.get(Math.abs(l)-1),Number(l>0)]));
 let supports=A.map(r=>{B.pay(n);return seq(n).filter(j=>r[j])});
 for(let I of supports)join(I);for(let c of clauses)join(c.map(x=>x[0]));
 let G=new Map();for(let i=0;i<n;i++){B.pay();let k=root(i);if(!G.has(k))G.set(k,{I:[],rows:[],F:[]});G.get(k).I.push(i)}
 for(let i=0;i<A.length;i++)G.get(root(supports[i][0])).rows.push(A[i]);
 for(let c of clauses)G.get(root(c[0][0])).F.push(c);
 let H=[0n,0n,0n];H[o]=1n;let unknown=false;
 for(let g of G.values()){
  let piv=g.rows.map(r=>r.findIndex(x=>x)),free=g.I.filter(i=>!piv.includes(i));
  if(!g.rows.length&&!g.F.length){let h=[1n,0n,0n];for(let i of g.I){let v=[1n,0n,0n];v[s.obs[R[i]]]+=1n;h=convolution(h,v)}H=convolution(H,h);continue}
  if(free.length>5){unknown=true;continue}
  let h=[0n,0n,0n],first=true;stats.intrinsicComponents++;stats.intrinsicFreeMax=Math.max(stats.intrinsicFreeMax,free.length);
  for(let a=0;a<2**free.length;a++){
   stats.intrinsicPoints++;B.pay(1+n+g.rows.length*(1+free.length)+g.F.reduce((q,c)=>q+1+c.length,0));
   let x=Array(n).fill(0);for(let j=0;j<free.length;j++)x[free[j]]=a>>j&1;
   for(let j=0;j<piv.length;j++){let r=g.rows[j];x[piv[j]]=mod(r[n]-free.reduce((q,i)=>q+r[i]*x[i],0))}
   if(g.I.some(i=>x[i]===2)||!g.F.every(c=>c.some(([i,b])=>x[i]===b)))continue;
   h[mod(g.I.reduce((q,i)=>q+s.obs[R[i]]*x[i],0))]++;if(bypass&&first){for(let i of g.I)if(x[i])candidate|=1n<<BigInt(R[i]);first=false}
  }
  if(h.every(x=>x===0n))return [0n,0n,0n];
  H=convolution(H,h);
 }
 if(!unknown){if(bypass&&H.some(x=>x>0n))witness(candidate,'intrinsic sector representative');return H}
 // An exactly balanced factor annihilates every nontrivial C3 character,
 // irrespective of the remaining histogram. Only the signed contrast is
 // zero; this must NEVER be used as a zero-count or empty-source result.
 if(H[0]===H[1]&&H[1]===H[2]){stats.balanced++;return "balanced"}
 return null
}

 function cell(s,F,R,t,o,prefix=0n){
  stats.cells++;B.pay(1+R.length+F.reduce((a,c)=>a+1+c.length,0));
  while(true){if(F.some(c=>!c.length))return null;let c=F.find(c=>c.length===1);if(!c)break;let i=Math.abs(c[0])-1,v=Number(c[0]>0);ck(R.includes(i));B.pay(1+R.length+F.reduce((a,c)=>a+1+c.length,0));F=restrict(F,i,v);R=R.filter(j=>j!==i);t=add(t,s.cols[i],-v);o=mod(o+v*s.obs[i]);if(bypass&&v)prefix|=1n<<BigInt(i);stats.units++}
  if(bypass){witness(prefix,'source projection after unit propagation');if(found)return null}
  let H=exactComponents(s,F,R,t,o,prefix);
  if(H===null&&intrinsic&&(intrinsic!=="gated"||R.length<=12||R.length-s.R.length<=5))H=intrinsicComponents(s,F,R,t,o,prefix);
  if(H==="balanced"){stats.exact++;return {lo:[0n,0n,0n],hi:[0n,0n,0n],done:true}}
  if(H!==null){stats.exact++;let v=sums(H,s.w);return {lo:v,hi:v.slice(),done:true}}
  let C=capacity(s,F,R,t);if(!C)return null;
  let E=seq(3).map(d=>{let q=capacity(s,F,R,t.concat([mod(d-o)]),true);return q<C?q:C});
  let a=[],b=[];
  for(let d=0;d<3;d++){let neg=E.reduce((a,b,j)=>a+(j===d?0n:b),0n);if(neg>C)neg=C;let u=2n*s.w*E[d],v=-s.w*neg;a.push((u<0n?u:0n)+(v<0n?v:0n));b.push((u>0n?u:0n)+(v>0n?v:0n))}
  return {s,F,R,t,o,prefix,lo:a,hi:b,done:a.every((v,i)=>v===b[i])}
 }
 function push(c){if(!c)return;account(c,1n);if(!c.done)front.push(c)}
 function visit(s,F,R,t,o,parent=null,branch=null,prefix=0n){let c=cell(s,F,R,t,o,prefix);if(audit&&s.occ.some(([i])=>i===1)){let id=audit.nodes.length;let z={id,parent,branch,state:c&&!c.done?'live':'closed',split:null,children:[]};audit.nodes.push(z);if(parent===null)audit.root=id;else audit.nodes[parent].children.push(id);if(c)c.auditId=id}return c}
 for(let s0 of S){if(s0.w===0n)continue;let s=prepare(s0);push(visit(s,s.F,seq(s.n),s.t,s.offset));if(found)return found}
 let low=lo.slice(),high=hi.slice();
 for(;;){
  stats.peak=Math.max(stats.peak,front.length);
  let a=lo.map((v,d)=>v>low[d]?v:low[d]),b=hi.map((v,d)=>v<high[d]?v:high[d]);
  low=a.map((v,d)=>{let t=-b.reduce((x,y,j)=>x+(d===j?0n:y),0n);return v>t?v:t});
  high=b.map((v,d)=>{let t=-a.reduce((x,y,j)=>x+(d===j?0n:y),0n);return v<t?v:t});
  ck(low.every((v,d)=>v<=high[d]),"intersection");
  let choose=seq(3).filter(d=>8n*L*low[d]>=-r.den);
  if(choose.length||stats.splits>=limit||!front.length)return {kind:r.kind,den:r.den,lower:low,upper:high,choose,stats};
  // Refine the actual debt blocking the strongest current child. If
  // that child is intrinsically below threshold, rotate to another
  // feasible child using the upper bound. No assumption gain >0.
  let possible=seq(3).filter(d=>8n*L*high[d]>=-r.den);ck(possible.length);
  let d=possible.reduce((a,j)=>low[j]>low[a]?j:a),best=-1,width=-1n;
  B.pay(front.length);
  for(let i=0;i<front.length;i++){let c=front[i],w=c.hi[d]-c.lo[d];if(w>width){width=w;best=i}}
  if(width===0n){best=front.reduce((i,c,j)=>c.hi.reduce((a,b,d)=>a+b-c.lo[d],0n)>front[i].hi.reduce((a,b,d)=>a+b-front[i].lo[d],0n)?j:i,0)}
  let c=front[best];front[best]=front.at(-1);front.pop();account(c,-1n);
  let freq=new Map(c.R.map(i=>[i,0]));for(let cl of c.F)for(let l of cl){B.pay();let i=Math.abs(l)-1;freq.set(i,freq.get(i)+1)}
  let i=c.R.reduce((a,j)=>freq.get(j)>freq.get(a)?j:a),R=c.R.filter(j=>j!==i);
  if(audit&&c.auditId!==undefined){let z=audit.nodes[c.auditId];z.state='split';z.split=i+1}
  for(let v of [0,1]){push(visit(c.s,restrict(c.F,i,v),R,add(c.t,c.s.cols[i],-v),mod(c.o+v*c.s.obs[i]),c.auditId??null,v,bypass?c.prefix|(BigInt(v)<<BigInt(i)):0n));if(found)return found}
  stats.splits++;
 }
}

 function observe(F,n,k,p,b,K,B){
  let r=roots(F,n,k,p,b),S=coalesce(r.out,B),lo=[0n,0n,0n],hi=lo.slice(),naive=lo.slice(),rows=[];
  for(let s of S){if(!s.w){rows.push({w:"0",occ:s.occ});continue}let H=histogram(s,K,B),h=H.h,e=H.lost,m=h.reduce((a,b)=>a+b,0n);
   for(let d=0;d<3;d++){let v=s.w*(3n*h[d]-m),a=2n*s.w*e[d],c=-s.w*e.reduce((t,x,j)=>t+(j===d?0n:x),0n);lo[d]+=v+(a<0n?a:0n)+(c<0n?c:0n);hi[d]+=v+(a>0n?a:0n)+(c>0n?c:0n);naive[d]+=v-(s.w<0n?-s.w:s.w)*2n*e.reduce((a,b)=>a+b,0n)}
   rows.push({w:String(s.w),occ:s.occ,h:h.map(String),lost:e.map(String),stats:H.stats})
  }
  // Actual zero-sum plane. Absolute threshold retained exactly.
  let lower=lo.map((v,d)=>{let t=-hi.reduce((a,b,j)=>a+(j===d?0n:b),0n);return v>t?v:t}),upper=hi.map((v,d)=>{let t=-lo.reduce((a,b,j)=>a+(j===d?0n:b),0n);return v<t?v:t}),L=BigInt(n+2*k-1);
  let choose=seq(3).filter(d=>8n*L*lower[d]>=-r.den),base=seq(3).filter(d=>8n*L*naive[d]>=-r.den);
  return {kind:r.kind,den:r.den,lower,upper,choose,base,rows}
 }
 // Independent literal original witness and ordered-pair formula.
 function values(F,n,k,p,b){
  let S=[];for(let x=0;x<2**n;x++){let z=seq(n).map(i=>x>>i&1);if(F.every(c=>c.some(l=>z[Math.abs(l)-1]===Number(l>0))))S.push(z)}
  function val(p,b){let A=seq(k).map(i=>seq(n).map(j=>p[n-1+i-j]??0));
   if(p.length<n+k-1){let v=BigInt(S.length)*pow(3,k);for(let x of S)for(let y of S){let j=x.findIndex((a,i)=>a!==y[i]);if(j<0)continue;let t=Math.min(k,Math.max(0,p.length-n+1+j));if(A.slice(0,t).every(r=>dot(r,x)===dot(r,y)))v-=pow(3,t)}return v}
   let H=new Map();for(let x of S){let v=A.map(r=>dot(r,x));if(b.every((a,i)=>a===v[i])){let key=v.join(",");H.set(key,(H.get(key)??0n)+1n)}}return [...H.values()].reduce((a,h)=>a+h*(2n-h),0n)
  }
  if(p.length<n+k-1){let v=seq(3).map(d=>{let q=p.concat([d]);return q.length===n+k-1?val(q,[])*pow(3,k):val(q,[])}),sum=v.reduce((a,b)=>a+b,0n);return {den:pow(3,2*k),v:v.map(x=>3n*x-sum)}}
  let v=seq(3).map(d=>val(p,b.concat([d]))),sum=v.reduce((a,b)=>a+b,0n);return {den:pow(3,k-b.length-1),v:v.map(x=>3n*x-sum)}
 }
 // Uniform finite k portfolio: no true model count, no correct k supplied.
// A failed sector or terminal recovery is refusal, not original UNSAT.
function repair(F,n,B,limit=4096){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(v,m)=>{if(!v)throw Error(m||"repair")};ck(Number.isSafeInteger(n)&&n>=1&&F.every(c=>c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)));
 let stats={flips:0,restarts:0,visits:0,checks:0,best:F.length},seed=100369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));
 const C=F.map(c=>[...new Set(c)]).filter(c=>!c.some(l=>c.includes(-l))),O=seq(n).map(()=>[]);if(C.some(c=>!c.length))return {status:"UNKNOWN",stats};
 for(let j=0;j<C.length;j++)for(let l of C[j])O[Math.abs(l)-1].push([j,Number(l>0)]);
 const valid=x=>{B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0));stats.checks++;return F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0)))};
 let best=null,remaining=limit;
 for(let r=0;remaining>0;r++){
  stats.restarts++;B.pay(1+n+C.reduce((s,c)=>s+1+c.length,0));
  let x=seq(n).map(i=>r===0?0:r===1?1:r===2?Number(O[i].filter(e=>e[1]).length*2>=O[i].length):rnd(2)),cnt=C.map(c=>c.reduce((s,l)=>s+Number(x[Math.abs(l)-1]===Number(l>0)),0)),bad=[],loc=C.map(()=>-1),weight=C.map(()=>1);
  function add(j){loc[j]=bad.length;bad.push(j)}
  function remove(j){let i=loc[j],k=bad.pop();if(i<bad.length){bad[i]=k;loc[k]=i}loc[j]=-1}
  cnt.forEach((v,j)=>{if(!v)add(j)});
  let last=seq(n).map(()=>-100000),run=Math.min(remaining,Math.max(32,8*n));
  for(let t=0;t<=run;t++){
   if(bad.length<stats.best||best===null){stats.best=bad.length;best=x.slice()}
   if(!bad.length){ck(valid(x),"original");return {status:"WITNESS",witness:String(x.reduce((s,v,i)=>s|(BigInt(v)<<BigInt(i)),0n)),stats}}
   if(t===run)break;
   let j=bad[rnd(bad.length)],I=C[j].map(l=>Math.abs(l)-1),scores=[];
   for(let i of I){let gain=0,br=0;for(let [k,v] of O[i]){B.pay();stats.visits++;if(x[i]===v&&cnt[k]===1){gain-=weight[k];br++}else if(x[i]!==v&&cnt[k]===0)gain+=weight[k]}scores.push({i,gain,br,age:last[i]})}
   B.pay(1+scores.length);let max=Math.max(...scores.map(z=>z.gain)),eligible=scores.filter(z=>z.gain===max),z=eligible.reduce((a,b)=>a.age<=b.age?a:b);
   if(max<=0&&rnd(5)===0)z=scores[rnd(scores.length)];
   if(max<=0){B.pay(bad.length);for(let k of bad)weight[k]++}
   let i=z.i;for(let [k,v] of O[i]){B.pay();stats.visits++;let old=cnt[k];cnt[k]+=x[i]===v?-1:1;if(!old&&cnt[k])remove(k);else if(old&&!cnt[k])add(k)}
   x[i]^=1;last[i]=t;stats.flips++;remaining--;
  }
 }
 return {status:"UNKNOWN",stats,best:best===null?null:String(best.reduce((s,v,i)=>s|(BigInt(v)<<BigInt(i)),0n))}
}
function portfolio(F,n,K,B,adaptive=false,bypass=false){
 ck(Number.isSafeInteger(n)&&n>=1&&Number.isSafeInteger(K)&&K>=1);
 const original=F;F=norm(F);let trials=[],steps=0;
 try{
  if(bypass){B.pay(1+n+original.reduce((s,c)=>s+1+c.length,0));if(original.every(c=>c.some(l=>l<0)))return {status:'WITNESS',witness:'0',bypass:'verified original zero word',trials,steps,work:B.cap-B.left}}
  if(bypass==='repair'&&n>=10){let allowance=Math.floor(B.left/3),R={left:allowance,pay(v=1){if(v>this.left)throw Error('repair allowance');B.pay(v);this.left-=v}};try{let z=repair(original,n,R);if(z.status==='WITNESS')return {...z,bypass:'source-local defect repair',trials,steps,work:B.cap-B.left}}catch(e){if(e.message!=='repair allowance')throw e}}
  for(let k=1;k<=n+1;k++){
   let p=[],b=[],L=n+2*k-1,stage="contrast",reason=null;
   for(let i=0;i<L;i++){
    let q=adaptive?adaptiveObserve(F,n,k,p,b,K,B,adaptive==="gated"?"gated":adaptive==="intrinsic",null,bypass):observe(F,n,k,p,b,K,B);
    if(q.status==="WITNESS"){let x=BigInt(q.witness);B.pay(1+n+original.reduce((a,c)=>a+1+c.length,0));ck(original.every(c=>c.some(l=>Number(x>>BigInt(Math.abs(l)-1)&1n)===Number(l>0))),"original bypass");return {...q,trials,steps,work:B.cap-B.left}}
    if(!q.choose.length){reason="weighted frontier";break}
    let d=q.choose.reduce((a,j)=>q.lower[j]>q.lower[a]?j:a);
    if(p.length<n+k-1)p.push(d);else b.push(d);steps++
   }
   if(reason){trials.push({k,stage,reason,depth:p.length+b.length});continue}
   stage="reopen";let A=seq(k).map(i=>seq(n).map(j=>p[n-1+i-j])),H=histogram({F,n,R:A,t:b,obs:seq(n).map(()=>0),offset:0},K,B);
   if(H.rep[0]!==null){
    let x=H.rep[0],bits=seq(n).map(i=>Number(x>>BigInt(i)&1n));
    B.pay(1+n+F.reduce((s,c)=>s+1+c.length,0)+n*k);
    ck(F.every(c=>c.some(l=>bits[Math.abs(l)-1]===Number(l>0)))&&A.every((r,i)=>dot(r,bits)===b[i]),"original seed reopening");
    trials.push({k,stage,lower:String(H.h[0]),upper:String(H.h[0]+H.lost[0])});
    return {status:"WITNESS",witness:String(x),seed:{p,b},trials,steps,work:B.cap-B.left}
   }
   trials.push({k,stage,reason:"no retained model",lower:String(H.h[0]),upper:String(H.h[0]+H.lost[0])});
  }
  return {status:"UNKNOWN",trials,steps,work:B.cap-B.left}
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"shared work",trials,steps,work:B.cap-B.left};throw e}
}

 return {roots,observe,adaptiveObserve,values,histogram,coalesce,portfolio,repair}
}
function campaign(K,Work,Refusal){
 let seed=940369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ck=(x,m)=>{if(!x)throw Error(m||"check")},checks=0,exact=0,promises=0,admit={},naive={},strict=0,dropped=0,descents=0,steps=0,refused=0;
 const seq=n=>Array.from({length:n},(_,i)=>i),B=()=>new Work(200000000);
 for(let n=1;n<=5;n++)for(let trial=0;trial<12;trial++){
  let F=seq(rnd(7)).map(()=>{let I=new Set(),s=1+rnd(Math.min(n,3));while(I.size<s)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)}),k=1+rnd(3),p=seq(n+k-1).map(()=>rnd(3)),b=seq(rnd(k)).map(()=>rnd(3)),L=BigInt(n+2*k-1);
  for(let [a,t] of [[p.slice(0,rnd(p.length)),[]],[p,b]]){
   let ref=K.values(F,n,k,a,t);promises++;
   for(let cap of [1,4,16,2048]){let q=K.observe(F,n,k,a,t,cap,B());ck(q.den===ref.den);
    for(let d=0;d<3;d++){ck(q.lower[d]<=ref.v[d]&&ref.v[d]<=q.upper[d],"actual contrast "+JSON.stringify([F,n,k,a,t,d,String(q.lower[d]),String(ref.v[d]),String(q.upper[d])])) ;checks++}
    for(let d of q.choose)ck(8n*L*ref.v[d]>=-ref.den,"strict admission");
    if(q.choose.length)admit[cap]=(admit[cap]??0)+1;if(q.base.length)naive[cap]=(naive[cap]??0)+1;if(q.choose.length&&!q.base.length)strict++;
    dropped+=q.rows.reduce((s,x)=>s+(x.stats?.dropped??0),0);
    if(cap===2048){ck(q.lower.every((x,d)=>x===ref.v[d]&&x===q.upper[d]),"exact");exact++}
   }
  }
  // Actual full seed descent on inhabited sources, choosing the correct
  // root k only in the independent fixture reference (portfolio in use).
  let m=0;for(let x=0;x<2**n;x++)if(F.every(c=>c.some(l=>Boolean(x>>(Math.abs(l)-1)&1)===(l>0))))m++;
  if(!m)continue;let j=1;while(3**j<2*m)j++;
  let a=[],t=[],ok=true;
  try{let meter=B();while(a.length<n+j-1||t.length<j){let q=K.observe(F,n,j,a,t,16,meter);if(!q.choose.length){ok=false;break}let d=q.choose[0];if(a.length<n+j-1)a.push(d);else t.push(d);steps++}
   if(ok){let A=seq(j).map(i=>seq(n).map(h=>a[n-1+i-h])),H=0;for(let x=0;x<2**n;x++){let z=seq(n).map(i=>x>>i&1);if(F.every(c=>c.some(l=>z[Math.abs(l)-1]===Number(l>0)))&&A.every((r,i)=>r.reduce((s,v,h)=>s+v*z[h],0)%3===t[i]))H++}ck(H===1,"terminal singleton");descents++}else refused++;
  }catch(e){if(e instanceof Refusal)refused++;else throw e}
 }
 return {checks,exact,promises,admit,naive,strict,dropped,descents,steps,refused}
}
module.exports=kernel();
if(require.main===module){const K=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(module.exports,K.Work,K.Refusal),null,2))}
