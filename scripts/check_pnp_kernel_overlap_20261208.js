'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Local syndrome overlap forest/cycle acquisition.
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
module.exports={overlapAcquire,overlapSource,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_projective_column_witness_20261208.js'),require('./check_pnp_f3_functional_motif_20261208.js'),require('./check_pnp_kernel_span_saturation_20261208.js'),require('./check_pnp_binary_cube_saturation_20261208.js')),null,2));
