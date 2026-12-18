'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Local syndrome overlap forest/cycle acquisition.
function affineResidual(tables,r,m,rows,caps,pay,reserve,done){
 const mod=x=>(x%3+3)%3,ck=(b,s)=>{if(!b)throw Error(s)};
 const cap=caps.affineWidth??10;ck(Number.isSafeInteger(cap)&&cap>=0&&cap<=12,"affine width");
 let rank=0,ambient=0,saturated=0,nonlinear=0,free=0,observed=0,active=0,components=0,peak=0,trials=0;
 const stats=()=>({rank,ambient,saturated,nonlinear,free,observed,active,components,peak,trials});
 const finish=(status,extra={})=>done(status,{affine:stats(),...extra});
 // The homogeneous reachable image is centrally symmetric and spans the
 // original columns. Construct its literal subspace chart, not its hull alone.
 const equations=Array.from({length:r},()=>new Map()),blocks=[];reserve(r);
 for(const T of tables){
  const start=ambient, basis=[],states=[0],seen=new Set([0]);reserve(2);
  for(const v of T.vectors){
   pay(1+T.d);const t=T.step(0,v,1);if(seen.has(t))continue;
   const n=states.length;reserve(4*n+T.d);basis.push(v);
   for(let s=1;s<=2;s++)for(let j=0;j<n;j++){pay(1+T.d);const x=T.step(states[j],v,s);ck(!seen.has(x),"basis independence");seen.add(x);states.push(x)}
  }
  pay(T.N+states.length);let size=T.R.reduce((a,b)=>a+b,0);ck(states.reduce((a,t)=>a+T.R[t],0)===size,"local image inside span");
  const full=size===states.length;ambient+=basis.length;if(full)saturated++;else nonlinear++;
  for(let j=0;j<basis.length;j++)for(let l=0;l<T.d;l++){pay(1);if(basis[j][l]){reserve(1);equations[T.scope[l]].set(start+j,basis[j][l])}}
  blocks.push({T,start,states,d:basis.length,full});
 }
 // Sparse row echelon with fixed column order. All equations are homogeneous.
 const piv=Array(ambient).fill(null);reserve(ambient);
 const minKey=M=>{let k=Infinity;for(const j of M.keys()){pay(1);if(j<k)k=j}return k};
 function subtract(A,B,s){
  for(const [j,b] of B){pay(1);const t=mod((A.get(j)??0)-s*b);if(t){if(!A.has(j))reserve(1);A.set(j,t)}else A.delete(j)}
 }
 for(let M of equations){while(M.size){pay(1);let j=minKey(M),a=M.get(j);if(piv[j])subtract(M,piv[j],a);
   else{for(const [k,b] of M){pay(1);M.set(k,mod(a*b))}piv[j]=M;rank++;break}
 }}
 // Each local coordinate becomes an exact sparse linear form of free parameters.
 const forms=Array(ambient),freeIds=[];reserve(ambient);
 for(let i=ambient-1;i>=0;i--){pay(1);if(!piv[i]){reserve(2);forms[i]=new Map([[i,1]]);freeIds.push(i);free++;continue}
  const M=new Map();for(const [j,a] of piv[i])if(j!==i)subtract(M,forms[j],a);forms[i]=M;
 }
 // Demand quotient: the nonlinear consumers see only the row space of
 // their local coordinate forms. Choose independent observed linear forms.
 // Their values are unrestricted parameters BEFORE membership constraints;
 // solve their original free-coordinate preimages only after acquisition.
 const quotient=caps.observationQuotient!==false,obsPivot=Array(ambient).fill(null),obsForms=Array(ambient),obsIds=[];reserve(2*ambient);
 if(quotient){
  for(const B of blocks)if(!B.full)for(let j=B.start;j<B.start+B.d;j++){
   const M=new Map(forms[j]),out=new Map();pay(1+M.size);reserve(M.size);
   while(M.size){pay(1);const i=minKey(M),a=M.get(i);
    if(!obsPivot[i]){
     for(const [k,b] of M){pay(1);M.set(k,mod(a*b))}
     obsPivot[i]=M;obsIds.push(i);observed++;reserve(1);
     out.set(i,a);reserve(1);break;
    }
    out.set(i,a);reserve(1);subtract(M,obsPivot[i],a)
   }
   obsForms[j]=out;
  }
 }else observed=free;
 const demandForms=quotient?obsForms:forms,demandIds=quotient?obsIds:freeIds;
 // Only parameters actually observed by a nonfull local image are demanded.
 // Split their hypergraph into independent nonlinear residual components.
 const parent=Array(ambient).fill(-1),size=Array(ambient).fill(1),domains=new Uint8Array(ambient).fill(7);reserve(3*ambient);
 function find(i){while(parent[i]!==i){pay(1);parent[i]=parent[parent[i]];i=parent[i]}return i}
 function join(i,j){i=find(i);j=find(j);if(i===j)return;if(size[i]<size[j])[i,j]=[j,i];parent[j]=i;size[i]+=size[j]}
 const factors=[];
 const value=new Uint8Array(ambient);reserve(ambient);
 function target(B,F=demandForms,x=value){let t=0,p=1;for(let j=0;j<B.d;j++){let a=0;for(const [i,b] of F[B.start+j]){pay(1);a=mod(a+b*x[i])}pay(1);t+=p*a;p*=3}return B.states[t]}
 for(const B of blocks){if(B.full)continue;const S=new Set();for(let j=0;j<B.d;j++)for(const i of demandForms[B.start+j].keys()){pay(1);S.add(i)}
  const ids=[...S];reserve(ids.length+1);if(!ids.length){if(!B.T.R[0])return finish("EMPTY");continue}
  // Unary residuals become exact three-state masks, not graph edges.
  if(ids.length===1){const i=ids[0];let mask=0;for(let a=0;a<3;a++){value[i]=a;pay(1);if(B.T.R[target(B)])mask|=1<<a}value[i]=0;domains[i]&=mask;if(!domains[i])return finish("EMPTY");if(parent[i]<0){parent[i]=i;active++}continue}
  for(const i of ids){if(parent[i]<0){parent[i]=i;active++}join(ids[0],i)}factors.push({B,ids});
 }
 const by=new Map();for(let i of demandIds){pay(1);if(parent[i]<0)continue;const j=find(i);if(!by.has(j)){reserve(1);by.set(j,{ids:[],factors:[]})}reserve(1);by.get(j).ids.push(i)}
 for(const F of factors){pay(1);reserve(1);by.get(find(F.ids[0])).factors.push(F.B)}
 components=by.size;
 for(const {ids,factors:Fs} of by.values()){
  // Singleton-domain pins cost no exponential dimension.
  const varying=[];for(const i of ids){pay(1);let allowed=[];for(let a=0;a<3;a++)if(domains[i]>>a&1)allowed.push(a);ck(allowed.length>0,"domain");value[i]=allowed[0];if(allowed.length>1){reserve(allowed.length+1);varying.push([i,allowed])}}
  if(!Fs.length)continue;
  peak=Math.max(peak,varying.length);if(varying.length>cap)return finish("UNKNOWN",{reason:"nonlinear width"});
  const n=varying.reduce((a,[,v])=>a*v.length,1);let ok=false;
  for(let t=0;t<n;t++){trials++;pay(1+varying.length);let k=t;for(const [i,v] of varying){value[i]=v[k%v.length];k=Math.floor(k/v.length)}let valid=true;
   for(const B of Fs){pay(1);if(!B.T.R[target(B)]){valid=false;break}}if(valid){ok=true;break}}
  if(!ok)return finish("EMPTY");
 }
 // Reopen the actual free-coordinate assignment from observed values.
 // Each normalized observed pivot row has only larger nonpivot/pivot indices.
 let original=value;
 if(quotient){original=new Uint8Array(ambient);reserve(ambient);
  for(let i=ambient-1;i>=0;i--){pay(1);if(!obsPivot[i])continue;let a=value[i];for(const [j,b] of obsPivot[i])if(j!==i){pay(1);a=mod(a-b*original[j])}original[i]=a}
  for(const B of blocks)if(!B.full){pay(1);ck(target(B)===target(B,forms,original),"observation section")}
 }
 // Reverse local sections and replay the original signed source.
 reserve(m);const word=Array(m).fill(1);
 for(const B of blocks){let t=target(B,forms,original);ck(B.T.R[t],"local target");const T=B.T;
  for(let j=T.ids.length-1;j>=0;j--){pay(1+T.d);let s=T.hist[j][t];ck(s===1||s===2,"local section");word[T.ids[j]]=s;t=T.step(t,T.vectors[j],-s)}ck(t===0,"local origin");
 }
 for(const row of rows){pay(1+row.length);ck(mod(row.reduce((s,[j,a])=>s+a*word[j],0))===0,"original replay")}
 return finish("WITNESS",{word})
}

function overlapAcquire(m,rows,caps,partition=null){
 const mod=x=>(x%3+3)%3,ck=(b,s)=>{if(!b)throw Error(s)},stop={};
 ck(Number.isSafeInteger(m)&&m>=0&&Array.isArray(rows)&&["work","cells"].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0)&&(caps.goal??"witness")==="witness","parameters");
 const dmax=caps.overlapRank??4,cmax=caps.overlapCycles??3;
 ck(Number.isInteger(dmax)&&dmax>=1&&dmax<=5&&Number.isInteger(cmax)&&cmax>=0&&cmax<=12,"limits");
 let work=0,cells=0,blocks=0,cycles=0,peakCycles=0,trials=0,maxChart=0;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>caps.work-work)throw stop;work+=k};
 const reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>caps.cells-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,blocks,cycles,peakCycles,trials,maxChart,...extra});
 try{
  const r=rows.length;pay(1+m+r);reserve(m+r);
  const cols=Array.from({length:m},()=>[]);
  for(let i=0;i<r;i++){let last=-1;for(const [j,a] of rows[i]){pay(1);reserve(2);ck(Number.isSafeInteger(j)&&j>last&&j<m&&(a===1||a===2),"row");last=j;cols[j].push([i,a])}}
  // Exact support grouping is automatic; explicit source occurrence partitions are optional and checked.
  let groups=[];
  if(partition!==null){const seen=new Uint8Array(m);reserve(m);for(const ids of partition){ck(Array.isArray(ids)&&ids.length>0,"partition block");pay(1+ids.length);reserve(ids.length+1);for(const j of ids){ck(Number.isSafeInteger(j)&&j>=0&&j<m&&!seen[j],"partition occurrence");seen[j]=1}groups.push(ids.slice())}pay(m);ck(seen.every(Boolean),"complete partition")}
  else{
   const by=new Map();for(let j=0;j<m;j++){const scope=cols[j].map(t=>t[0]),key=scope.join(",");pay(1+key.length+scope.length);reserve(1+key.length+scope.length);if(!by.has(key))by.set(key,{scope,ids:[]});by.get(key).ids.push(j)}
   // Process maximal supports first. A smaller support may be absorbed into
   // a containing chart without changing its coordinate carrier or duplicating occurrences.
   const types=[...by.values()].sort((a,b)=>{pay(1);return b.scope.length-a.scope.length}),charts=[],index=new Map();
   for(const t of types){let candidates=null;
    for(let i of t.scope){pay(1);let a=index.get(i)??[];if(candidates===null||a.length<candidates.length)candidates=a}
    let parent=null;for(const g of candidates??charts.slice(0,1)){pay(1+t.scope.length*(g.scope.length+1));if(t.scope.every(i=>g.scope.includes(i))){parent=g;break}}
    if(parent){pay(t.ids.length);for(const j of t.ids)parent.ids.push(j)}else{charts.push(t);for(const i of t.scope){pay(1);reserve(1);if(!index.has(i))index.set(i,[]);index.get(i).push(t)}}}
   groups=charts.map(g=>g.ids)
  }
  blocks=groups.length;
  const tables=[];
  for(const ids of groups){
   const set=new Set();for(const j of ids)for(const [i] of cols[j]){pay(1);set.add(i)}
   const scope=[...set].sort((a,b)=>{pay(1);return a-b}),d=scope.length;if(d>dmax)return done("UNKNOWN",{reason:"local rank"});
   const N=3**d;maxChart=Math.max(maxChart,N);reserve(2*N+d+ids.length);const idx=new Map(scope.map((v,i)=>[v,i]));
   const step=(t,a,s)=>{let out=0,p=1;for(let l=0;l<d;l++){out+=p*mod(t%3+s*a[l]);t=Math.floor(t/3);p*=3}return out};
   let R=new Uint8Array(N);R[0]=1;const hist=[],vectors=[];
   for(const j of ids){pay(1+d+cols[j].length+N*(4*d+5));reserve(d+2*N);const a=Array(d).fill(0);for(const [i,v] of cols[j])a[idx.get(i)]=v;vectors.push(a);
    const next=new Uint8Array(N),choice=new Uint8Array(N);
    for(let t=0;t<N;t++){if(R[step(t,a,-1)])choice[t]=1;else if(R[step(t,a,1)])choice[t]=2;next[t]=Number(choice[t]!==0)}
    R=next;hist.push(choice)
   }
   tables.push({ids,scope,d,N,R,hist,vectors,step})
  }
  if(caps.affine===true)return affineResidual(tables,r,m,rows,caps,pay,reserve,done);
  // A bipartite incidence graph: block contribution factors, original row conservation factors.
  const V=blocks+r,adj=Array.from({length:V},()=>[]),edges=[];reserve(V);
  for(let b=0;b<blocks;b++)for(let l=0;l<tables[b].d;l++){const v=blocks+tables[b].scope[l],e=edges.length;pay(1);reserve(5);edges.push({b,v,l});adj[b].push(e);adj[v].push(e)}
  const other=(u,e)=>edges[e].b===u?edges[e].v:edges[e].b;
  // Iterative DFS forest; cut precisely the non-tree incidences. No recursion stack dependency.
  const par=Array(V).fill(-2),pe=Array(V).fill(-1),owner=Array(V).fill(-1),components=[],tree=new Uint8Array(edges.length);reserve(5*V+edges.length);
  for(let u=0;u<V;u++){pay(1);if(par[u]!==-2)continue;par[u]=-1;const c={order:[],cut:[],edges:[]},id=components.length;components.push(c);let stack=[u];while(stack.length){let x=stack.pop();owner[x]=id;c.order.push(x);for(let e of adj[x]){pay(1);let y=other(x,e);if(par[y]!==-2)continue;par[y]=x;pe[y]=e;tree[e]=1;stack.push(y)}}}
  for(let e=0;e<edges.length;e++){pay(1);const c=components[owner[edges[e].b]];c.edges.push(e);if(!tree[e]){c.cut.push(e);cycles++}}
  const children=Array.from({length:V},()=>[]);reserve(V+edges.length);for(let u=0;u<V;u++){pay(1);if(par[u]>=0)children[par[u]].push(u)}
  const digit=(t,l)=>Math.floor(t/3**l)%3,word=Array(m).fill(1);reserve(m+2*V+edges.length);
  const val=new Int8Array(edges.length).fill(-1),msg=Array(V),witness=Array(V);
  for(const {order,cut,edges:ce} of components){peakCycles=Math.max(peakCycles,cut.length);if(cut.length>cmax)return done("UNKNOWN",{reason:"cycle budget"});let solved=false;
  for(let trial=0;trial<3**cut.length;trial++){trials++;pay(1+order.length+ce.length);reserve(3*order.length+ce.length);
   for(let e of ce)val[e]=-1;let code=trial;for(let e of cut){val[e]=code%3;code=Math.floor(code/3)}
   let ok=true;
   for(let z=order.length-1;z>=0;z--){let u=order[z],p=pe[u],child=children[u];pay(1+adj[u].length);
    let M=new Uint8Array(3),W=Array(3).fill(null);reserve(6);
    if(u<blocks){const T=tables[u];
     // Each local syndrome is paid once per trial; keep a matching full local target.
     pay(T.N*(1+3*T.d));
     for(let t=0;t<T.N;t++){if(!T.R[t])continue;let valid=true;for(const e of adj[u]){let a=digit(t,edges[e].l);if(val[e]>=0&&val[e]!==a){valid=false;break}if(e!==p&&tree[e]&&!msg[other(u,e)][a]){valid=false;break}}
      if(valid){let a=p<0?0:digit(t,edges[p].l);M[a]=1;W[a]=t}
     }
    }else{
     // Row sum node: linear-size three-state convolution, even at high degree.
     let base=0;for(const e of adj[u])if(val[e]>=0)base=mod(base+val[e]);
     let S=new Uint8Array(3);S[base]=1;const hist=[];reserve(3);
     for(let v of child){pay(12);reserve(6);let next=new Uint8Array(3),pick=new Int8Array(3).fill(-1);for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(S[a]&&msg[v][b]){next[mod(a+b)]=1;pick[mod(a+b)]=b}S=next;hist.push(pick)}
     for(let a=0;a<3;a++)if(S[mod(-a)]&&(p>=0||a===0)){M[a]=1;W[a]={hist,target:mod(-a)}}
    }
    msg[u]=M;witness[u]=W;if(p<0&&!M[0]){ok=false;break}
   }
   if(!ok)continue;
   for(let u of order){pay(1+adj[u].length);let a=pe[u]<0?0:val[pe[u]],w=witness[u][a];ck(w!==null,"forest reopen");
    if(u<blocks){const T=tables[u];for(let v of children[u]){let e=pe[v];val[e]=digit(w,edges[e].l)}
     let t=w;for(let j=T.ids.length-1;j>=0;j--){pay(1+2*T.d);let s=T.hist[j][t];ck(s===1||s===2,"local section");word[T.ids[j]]=s;t=T.step(t,T.vectors[j],-s)}ck(t===0,"local origin");
    }else{let t=w.target;for(let j=children[u].length-1;j>=0;j--){pay(1);let v=children[u][j],b=w.hist[j][t];ck(b>=0,"row section");val[pe[v]]=b;t=mod(t-b)}}
   }
   solved=true;break
  }
  if(!solved)return done("EMPTY")
  }
  for(const row of rows){pay(1+row.length);ck(mod(row.reduce((s,[j,a])=>s+a*word[j],0))===0,"original replay")}
  return done("WITNESS",{word})
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function campaign(P,K,Span,C){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:3e7,cells:5e6,width:0,overlapCycles:4,goal:"witness"};
 const sparse=H=>H.map(row=>row.flatMap((a,j)=>a?[[j,a]]:[]));
 let seed=369108,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,refused=0;
 for(let m=0;m<=9;m++)for(let k=0;k<40;k++){let H=Array.from({length:rnd(6)},()=>Array.from({length:m},()=>rnd(3))),yes=false;for(let b=0;b<2**m;b++){points++;if(H.every(row=>mod(row.reduce((s,v,j)=>s+v*(1+((b>>j)&1)),0))===0))yes=true}
  const q=overlapAcquire(m,sparse(H),caps);if(q.status==="UNKNOWN")refused++;else ck(q.status===(yes?"WITNESS":"EMPTY"),"code oracle");cases++;
 }
 // Same AB, BC, CA incidence loop: every pair has nonempty sign projections, but one twist frustrates the global cycle.
 const loop=(n,twist)=>Array.from({length:n},(_,i)=>[[i,1],[(i+n-1)%n,(i===0&&twist)?1:2]].sort((a,b)=>a[0]-b[0]));
 let family=[];for(let n of [3,12,48,192,768])for(let t of [false,true]){let q=overlapAcquire(n,loop(n,t),caps);ck(q.status===(t?"EMPTY":"WITNESS")&&q.cycles===1,"cycle consistency");family.push({n,twist:t,status:q.status,work:q.work,cells:q.cells,cycles:q.cycles})}
 // Real Kernel-4 groups with two private and two cyclic shared coordinates.
 // Four identical-support occurrences span a rank-one local line; private rows force their sum to zero.
 // Extra direction with shared support makes nontrivial global transport while preserving original IDs.
 let local=[];for(let n of [3,8,32,128]){const H=Array.from({length:3*n},()=>[]);let m=0;
  for(let b=0;b<n;b++){for(let j=0;j<4;j++){let c=m++;for(let i of [b,(b+1)%n,n+2*b,n+2*b+1])H[i].push([c,1])}
   let c=m++;H[b].push([c,1]);H[(b+1)%n].push([c,2])}
  let q=overlapAcquire(m,H,caps);
  const partition=Array.from({length:n},(_,i)=>Array.from({length:5},(_,j)=>5*i+j)),p=overlapAcquire(m,H,caps,partition);
  ck(q.status==="WITNESS"&&q.maxChart===81&&q.cycles===1&&p.status==="WITNESS"&&p.cycles===1,"automatic Kernel4 cycle");local.push({n,m,work:q.work,cells:q.cells,cycles:q.cycles,maxChart:q.maxChart})
 }
 const many=Array.from({length:60},(_,i)=>loop(3,false)[i%3].map(([j,a])=>[3*Math.floor(i/3)+j,a]));
 let multi=overlapAcquire(60,many,{...caps,overlapCycles:1});ck(multi.status==="WITNESS"&&multi.cycles===20&&multi.peakCycles===1,"independent cycle cuts");
 for(let k of ["work","cells"])ck(overlapAcquire(3,loop(3,false),{...caps,[k]:0}).status==="UNKNOWN","budget");
 ck(overlapAcquire(3,loop(3,false),{...caps,overlapCycles:0}).status==="UNKNOWN","cycle refusal");
 // Existing Boolean source adapter; admitted result or paid fallback to §107.
 let cnfs=0;const F=Array.from({length:8},(_,i)=>[1,2,3].map((a,j)=>(i>>j&1)?-a:a));
 const receiver=(n,R,c)=>{let q=overlapAcquire(n,R,c);if(q.status!=="UNKNOWN")return q;let t=Span.spanAcquire(n,R,{...c,work:c.work-q.work,cells:c.cells-q.cells},P,K,C);return {...t,work:q.work+t.work,cells:q.cells+t.cells}};
 for(let mask=0;mask<256;mask++){let A=F.filter((_,i)=>mask>>i&1),S=K.compile(3,A),yes=false;for(let b=0;b<8;b++)if(K.originalWitness(S,[b&1,b>>1&1,b>>2&1]))yes=true;let q=P.projectiveSource(S,{...caps,width:10},{...K,hyperfabricAcquire:receiver});ck(q.status===(yes?"WITNESS":"EMPTY"),"CNF oracle");cnfs++}
 return {cases,points,refused,cnfs,family,local,multi:{cycles:multi.cycles,peakCycles:multi.peakCycles,trials:multi.trials,work:multi.work}}
}
function overlapSource(S,caps,P,K,Span,C){
 return P.projectiveSource(S,caps,{...K,hyperfabricAcquire:(n,R,c)=>{let q=overlapAcquire(n,R,c);if(q.status!=="UNKNOWN")return q;let t=Span.spanAcquire(n,R,{...c,work:c.work-q.work,cells:c.cells-q.cells},P,K,C);return {...t,work:q.work+t.work,cells:q.cells+t.cells}}})
}
function colouringSource(n,edges){
 const m=2*n+edges.length,rows=edges.map(([u,v],i)=>{if(!(Number.isInteger(u)&&Number.isInteger(v)&&u>=0&&u<v&&v<n))throw Error("edge");return [[2*u,1],[2*u+1,1],[2*v,2],[2*v+1,2],[2*n+i,2]]});
 return {m,rows,partition:[...Array.from({length:n},(_,i)=>[2*i,2*i+1]),...edges.map((_,i)=>[2*n+i])]}
}
function colouringCampaign(O,caps){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3;let graphs=0,yes=0,no=0,assignments=0,maxObserved=0;
 for(let n=1;n<=5;n++){
  let pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  for(let mask=0;mask<2**pairs.length;mask++){let E=pairs.filter((_,i)=>mask>>i&1),S=colouringSource(n,E),want=false;
   for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);assignments++;if(E.every(([u,v])=>x[u]!==x[v]))want=true}
   let q=O.overlapAcquire(S.m,S.rows,{...caps,affine:true,overlapRank:4,affineWidth:10},S.partition);
   ck(q.status===(want?"WITNESS":"EMPTY"),"colouring oracle");maxObserved=Math.max(maxObserved,q.affine.observed);
   if(want){let x=Array.from({length:n},(_,i)=>mod(q.word[2*i]+q.word[2*i+1]));ck(E.every(([u,v])=>x[u]!==x[v]),"original colours");yes++}else no++;graphs++
  }
 }
 return {graphs,yes,no,assignments,maxObserved};
}
function affineCampaign(P,K,Span,C,O){
 const ck=(b,s)=>{if(!b)throw Error(s)},mod=x=>(x%3+3)%3,caps={work:3e7,cells:5e6,width:10,overlapCycles:0,affine:true,affineWidth:10,goal:"witness"};
 let seed=369109,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n),cases=0,points=0,refused=0,mixed=0,empty=0;
 for(let m=0;m<=10;m++)for(let t=0;t<45;t++){
  const H=Array.from({length:rnd(7)},()=>Array.from({length:m},()=>rnd(3))),R=H.map(row=>row.flatMap((v,j)=>v?[[j,v]]:[]));let yes=false;
  for(let b=0;b<2**m;b++){points++;if(H.every(row=>mod(row.reduce((s,v,j)=>s+v*(1+((b>>j)&1)),0))===0))yes=true}
  const q=O.overlapAcquire(m,R,caps);if(q.status==="UNKNOWN")refused++;else{ck(q.status===(yes?"WITNESS":"EMPTY"),"code oracle");if(q.affine.saturated&&q.affine.nonlinear)mixed++;if(q.status==="EMPTY")empty++}cases++
 }
 // Connected circular ladder: every variable has three distinct incidences.
 // Its graph cycle rank grows, but affine transport reduces all signs to one parameter.
 function ladder(n,twist,duplicate=false){
  const rows=[];for(let i=0;i<n;i++)for(let k of [0,1]){let j=(i+1)%n+n*k,h=i+n*k;rows.push([[h,1],[j,2]].sort((a,b)=>a[0]-b[0]))}
  for(let i=0;i<n;i++)rows.push([[i,1],[i+n,i===0&&twist?1:2]]);
  return duplicate?rows.map(row=>row.flatMap(([j,a])=>[[2*j,a],[2*j+1,a]])):rows
 }
 const family=[];
 for(let n of [4,16,64,256])for(let twist of [false,true]){
  let R=ladder(n,twist),m=2*n,q=O.overlapAcquire(m,R,caps),old=O.overlapAcquire(m,R,{...caps,affine:false});
  ck(old.status==="UNKNOWN"&&q.status===(twist?"EMPTY":"WITNESS"),"high cycle "+JSON.stringify(q));family.push({m,twist,status:q.status,old:old.status,work:q.work,free:q.affine.free,active:q.affine.active,peak:q.affine.peak,trials:q.affine.trials})
 }
 let q=O.overlapAcquire(128,ladder(32,true,true),caps);ck(q.status==="WITNESS"&&q.affine.nonlinear===0&&q.affine.trials===0,"saturated counterpart");
 // Three nonzero distinct local sign parameters constrained by one sum.
 // Two free coordinates, genuinely nonlinear residual; zero-width must refuse.
 let R=[[[0,1],[1,1],[2,1]]],partition=[[0],[1],[2]];
 let a=O.overlapAcquire(3,R,{...caps,affineWidth:0},partition),b=O.overlapAcquire(3,R,caps,partition);
 ck(a.status==="UNKNOWN"&&b.status==="WITNESS"&&b.affine.peak===2,"nonlinear residual");
 // Homogeneous affine hull includes zero; original nonzero domain forbids it.
 ck(O.overlapAcquire(1,[[[0,1]]],caps).status==="EMPTY","zero forbidden");
 for(let key of ["work","cells"])ck(O.overlapAcquire(1,[],{...caps,[key]:0}).status==="UNKNOWN","cap");
 // Wide original nullspace, but only one observed linear form.
 let demand=[];
 for(let n of [4,16,64,256]){
  const m=1+2*n,R=[Array.from({length:m},(_,i)=>[i,1])],part=[[0],...Array.from({length:n},(_,i)=>[1+2*i,2+2*i])];
  const b=O.overlapAcquire(m,R,{...caps,affineWidth:0},part),a=O.overlapAcquire(m,R,{...caps,affineWidth:0,observationQuotient:false},part);
  ck(a.status==="UNKNOWN"&&b.status==="WITNESS"&&b.affine.free===n&&b.affine.observed===1&&b.affine.trials===0,"observed row quotient");
  demand.push({n,free:b.affine.free,observed:b.affine.observed,work:b.work,old:a.status,trials:b.affine.trials})
 }
 let cnfs=0,F=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
 for(let mask=0;mask<256;mask++){let S=K.compile(3,F.filter((_,i)=>mask>>i&1)),yes=false;for(let b=0;b<8;b++)if(K.originalWitness(S,[b&1,b>>1&1,b>>2&1]))yes=true;
  let q=O.overlapSource(S,caps,P,K,Span,C);ck(q.status===(yes?"WITNESS":"EMPTY"),"CNF");cnfs++}
 return {cases,points,refused,mixed,empty,cnfs,family,demand,colouring:colouringCampaign(O,caps),saturated:q.affine,nonlinear:{status:b.status,peak:b.affine.peak,trials:b.affine.trials}};
}
module.exports={overlapAcquire,overlapSource,campaign,affineCampaign,colouringSource,colouringCampaign};
if(require.main===module){
 const deps=[require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js'),require('./check_pnp_kernel_span_saturation_20261208.js'),require('./check_pnp_binary_cube_saturation_20261208.js')];
 console.log(JSON.stringify(process.argv.includes('--affine')?affineCampaign(...deps,module.exports):campaign(...deps),null,2));
}
