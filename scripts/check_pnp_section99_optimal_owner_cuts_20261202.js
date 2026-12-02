// Section99: optimal nested moving-owner cuts of actual causal execution graph.
function kernel(){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"cut")};
 // Independent unit-capacity undirected max-flow; source-reachable side
 // is the inclusion-minimal minimum source side.
 function cut(g,c){
  let V=g.V,S=V,Z=V+1,A=seq(V+2).map(()=>[]),inf=g.edges.length+1;
  function arc(i,j,w){let a={to:j,rev:A[j].length,w},b={to:i,rev:A[i].length,w:0};A[i].push(a);A[j].push(b)}
  for(let [i,j] of g.edges){if(i!==j){arc(i,j,1);arc(j,i,1)}}
  for(let i=0;i<g.N;i++)if(i<c)arc(S,i,inf);else arc(i,Z,inf);
  let flow=0;
  for(;;){let p=Array(V+2).fill(null),Q=[S];p[S]=[-1,-1];for(let i=0;i<Q.length&&p[Z]===null;i++){let j=Q[i];for(let k=0;k<A[j].length;k++){let e=A[j][k];if(e.w>0&&p[e.to]===null){p[e.to]=[j,k];Q.push(e.to)}}}
   if(p[Z]===null){let side=p.slice(0,V).map(x=>x!==null),cost=g.edges.reduce((s,[i,j])=>s+Number(side[i]!==side[j]),0);ck(cost===flow,"cut/flow");return {flow,side}}
   let d=inf;for(let j=Z;j!==S;){let [i,k]=p[j];d=Math.min(d,A[i][k].w);j=i}for(let j=Z;j!==S;){let [i,k]=p[j],e=A[i][k];e.w-=d;A[j][e.rev].w+=d;j=i}flow+=d;
  }
 }
 function optimal(g){let C=[],prev=Array(g.V).fill(false),owner=Array(g.V).fill(g.N-1);
  for(let c=1;c<g.N;c++){let q=cut(g,c);ck(prev.every((v,i)=>!v||q.side[i]),"nested minimal cuts");for(let i=0;i<g.V;i++)if(q.side[i]&&!prev[i])owner[i]=c-1;prev=q.side;C.push(q.flow)}
  ck(seq(g.N).every(i=>owner[i]===i),"anchors");let loads=seq(g.N-1).map(()=>0);for(let [i,j] of g.edges)for(let c=Math.min(owner[i],owner[j]);c<Math.max(owner[i],owner[j]);c++)loads[c]++;
  ck(C.every((x,i)=>x===loads[i]),"simultaneous optimum");return {owner,loads:C}
 }
 function build(tape,M,N,T,x){
  let z=tape.run(M,i=>x>>i&1,N,T),H=T+1,v=Array(H).fill(2),ids=new Map(),vertices=[],edges=[],compressed=[],last=new Map();
  function id(t,h){let k=t*H+h;if(!ids.has(k)){ids.set(k,N+vertices.length);vertices.push([t,h])}return ids.get(k)}
  // Expanded graph: exact Section98 routed message endpoints.
  for(let t=0;t<T;t++){
   if(t<z.rows.length-1){let a=z.rows[t],b=z.rows[t+1],h=a[1],p=a[2],read=b[2]>p,i=id(t,h),j=id(t+1,b[1]);
    edges.push([i,j]);compressed.push([i,j]);
    if(read){edges.push([p,i]);compressed.push([p,i])}
    if(v[h]!==2&&last.has(h))compressed.push([last.get(h),i]);
    let [s,w,d]=M.step(a[3],v[h],read?x>>p&1:2);v[h]=w;if(w===2)last.delete(h);else last.set(h,i)
   }
   for(let h=0;h<H;h++)if(v[h]!==2)edges.push([id(t,h),id(t+1,h)])
  }
  // The final head arrival may share a live-memory vertex; it is free
  // except for its head edge, but include the dependency if it exists.
  let a=z.rows.at(-1),h=a[1],t=a[0];if(t>0&&v[h]!==2&&last.has(h)){let i=id(t,h);if(last.get(h)!==i)compressed.push([last.get(h),i])}
  // All other persistence chains between visits have unanchored degree-2
  // interiors and free tails. Removing them preserves every cut optimum.
  let G={N,V:N+vertices.length,edges},C={N,V:G.V,edges:compressed};
  return {G,C,vertices,H,reject:a[3]===-2,steps:t}
 }
 function schedule(g,o,T){let P=seq(T+1).map(()=>seq(g.H).map(()=>0));for(let i=0;i<g.vertices.length;i++){let [t,h]=g.vertices[i];P[t][h]=o[g.G.N+i]}return P}
 function brute(g,c){ck(g.V-g.N<=18);let best=Infinity;for(let x=0;x<2**(g.V-g.N);x++){let f=i=>i<g.N?i<c:!!(x>>(i-g.N)&1);best=Math.min(best,g.edges.reduce((s,[i,j])=>s+Number(f(i)!==f(j)),0))}return best}
 // Grid minor of a copied input and full nonblank overwriting sweeps.
 function grid(N,k){let edges=[],id=(r,i)=>N+r*N+i;for(let i=0;i<N;i++)edges.push([i,id(0,i)]);for(let r=0;r<=k;r++)for(let i=0;i<N;i++){if(i+1<N)edges.push([id(r,i),id(r,i+1)]);if(r<k)edges.push([id(r,i),id(r+1,i)])}return {N,V:N+(k+1)*N,edges,id}}
 return {cut,optimal,build,schedule,brute,grid}
}
function campaign(K,tape,moving,sweep){
 const seq=n=>Array.from({length:n},(_,i)=>i),ck=(x,m)=>{if(!x)throw Error(m||"check")};let seed=990370,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let generic=0,brute=0,words=0,cutChecks=0,compressed=0,ownership=0,gridChecks=0,controls=[],maxEdges=0;
 for(let n=2;n<=6;n++)for(let t=0;t<60;t++){let V=n+rnd(7),edges=seq(rnd(24)).map(()=>[rnd(V),rnd(V)]),G={N:n,V,edges},O=K.optimal(G);generic++;for(let c=1;c<n;c++){ck(O.loads[c-1]===K.brute(G,c));brute++}}
 function test(N,T,M,q,name){
  let rows=[];for(let x=0;x<2**N;x++){let g=K.build(tape,M,N,T,x),a=K.optimal(g.G),b=K.optimal(g.C);ck(a.loads.every((v,i)=>v===b.loads[i]),"compressed graph");compressed+=a.loads.length;cutChecks+=a.loads.length;
   let P=K.schedule(g,a.owner,T),r=moving.compile(N,T,M,q,P).source(tape,x);ck(r.reject===g.reject&&a.loads.every((v,i)=>r.labels[i+1].length===v),"actual schedule load");ownership+=a.loads.length;words++;maxEdges=Math.max(maxEdges,g.G.edges.length);
   rows.push({max:Math.max(...a.loads),sum:a.loads.reduce((s,v)=>s+v,0),events:g.steps,edges:g.C.edges.length});
  }
  if(name!=="random")controls.push({name,N,T,max:Math.max(...rows.map(r=>r.max)),min:Math.min(...rows.map(r=>r.max)),maxSum:Math.max(...rows.map(r=>r.sum)),maxCompressed:Math.max(...rows.map(r=>r.edges))})
 }
 for(let N of [2,3,4])for(let t=0;t<8;t++){let q=3,T=N+4,R=seq(q).map(()=>!!rnd(2)),A=seq(q).map(()=>seq(3).map(()=>seq(3).map(()=>[rnd(q+2)-2,rnd(3),rnd(3)-1])));test(N,T,{read:s=>R[s],step:(s,v,x)=>A[s][v][x]},q,"random")}
 for(let N of [4,8]){test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,2,0]},2,"stationary parity");
 test(N,N+1,{read:()=>true,step:(s,v,x)=>x===2?[s?-2:-1,v,0]:[s^x,x,0]},2,"stationary written parity");
 for(let k of [1,2,3]){let q=2,rules=seq(k).map(()=>seq(N).map(()=>seq(q).map(s=>seq(2).map(v=>[s,v])))),C=sweep.compile(N,q,rules,[true,true]);test(N,N*(k+1),C.machine(),N+N*k*q,"reject-all sweep")}
 }
 let grids=[];for(let N of [8,16,32,64])for(let k of [1,2,4,8].filter(k=>2*k<=N)){let g=K.grid(N,k),O=K.optimal(g);for(let c=k;c<=N-k;c++){ck(O.loads[c-1]>=k,"grid lower");gridChecks++}grids.push({N,k,center:O.loads[N/2-1],minCentral:Math.min(...O.loads.slice(k-1,N-k+1)),max:Math.max(...O.loads)})}
 return {generic,brute,words,cutChecks,compressed,ownership,gridChecks,maxEdges,controls,grids}
}
module.exports=kernel();
module.exports.campaign=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(module.exports,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_section98_moving_owner_hitting_20261202.js'),require('./check_pnp_section97_sweep_hitting_20261202.js')),null,2));
