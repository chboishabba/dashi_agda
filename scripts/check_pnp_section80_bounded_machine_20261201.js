// Section80: quadratic stored-symbol path representative and bounded-window replay.
// Input is one-way consume/no-read, same transition conventions as Section65.
function campaign(tape){
 const ck=(p,m)=>{if(!p)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i);
 // Exact length reachability with retained predecessors (finite test producer).
 function paths(D,start,N){
  let P=[Array(D.length).fill(null)];P[0][start]=[-1,-1];
  for(let t=1;t<=N;t++){let a=Array(D.length).fill(null);
   for(let q=0;q<D.length;q++)if(P[t-1][q])for(let b=0;b<2;b++){let r=D[q][b];if(a[r]===null)a[r]=[q,b]}
   P.push(a)}
  return target=>{if(!P[N][target])return null;let w=[],q=target;
   for(let t=N;t>0;t--){let [p,b]=P[t][q];w.push(b);q=p}ck(q===start);return w.reverse()};
 }
 function run(D,q,w){for(let b of w)q=D[q][b];return q}
 // Shortest directed path with prescribed length residue.
 function residue(D,start,target,l,r){
  const id=(q,k)=>q*l+k,P=Array(D.length*l).fill(null),Q=[id(start,0)];P[Q[0]]=[-1,-1];
  const goal=id(target,r);
  for(let i=0;i<Q.length&&!P[goal];i++){
   const a=Q[i],q=Math.floor(a/l),k=a%l;
   for(let b=0;b<2;b++){let z=id(D[q][b],(k+1)%l);if(!P[z]){P[z]=[a,b];Q.push(z)}}
  }
  ck(P[goal],"residue path");let w=[],a=goal;
  while(P[a][0]>=0){let [p,b]=P[a];w.push(b);a=p}
  return w.reverse();
 }
 function compress(D,start,w){
  const N=w.length,K=D.length;
  if(N<K)return {u:w,v:[],m:0,w:[]};
  let q=start,seen=new Map([[q,0]]),i,j;
  for(j=1;j<=K;j++){q=D[q][w[j-1]];if(seen.has(q)){i=seen.get(q);break}seen.set(q,j)}
  ck(i!==undefined,"cycle");const v=w.slice(i,j),l=v.length,end=run(D,start,w);
  const u=residue(D,start,q,l,i%l),z=residue(D,q,end,l,(N-j)%l);
  ck(u.length<=i&&z.length<=N-j&&run(D,q,v)===q,"compression");
  const m=(N-u.length-z.length)/l;ck(Number.isInteger(m)&&m>=1);
  ck(u.length+v.length+z.length<=2*K*K+K);
  return {u,v,m,w:z};
 }
 function at(r,i){if(i<r.u.length)return r.u[i];i-=r.u.length;if(i<r.m*r.v.length)return r.v[i%r.v.length];return r.w[i-r.m*r.v.length]}
 // B2 gate compiler, constants/inputs free; explicit Boolean address circuit.
 function circuit(r,N){
  const n=Math.log2(N);ck(Number.isInteger(n),"power of two");
  const G=[],zero=n,one=n+1;
  const gate=(o,a,b=a)=>{G.push([o,a,b]);return n+2+G.length-1};
  const and=(a,b)=>gate("and",a,b),or=(a,b)=>gate("or",a,b),not=a=>gate("not",a);
  const fold=(xs,f,e)=>xs.reduce(f,e);
  const inv=seq(n).map(not);
  const eq=i=>fold(seq(n).map(j=>i>>j&1?j:inv[j]),and,one);
  function lt(c){if(c<=0)return zero;if(c>=N)return one;let e=one,z=zero;
   for(let j=n-1;j>=0;j--){if(c>>j&1){z=or(z,and(e,inv[j]));e=and(e,j)}else e=and(e,inv[j])}return z}
  const terms=[];r.u.forEach((b,i)=>{if(b)terms.push(eq(i))});
  const stop=r.u.length+r.m*r.v.length;
  r.w.forEach((b,i)=>{if(b)terms.push(eq(stop+i))});
  if(r.v.length&&r.m){
   const l=r.v.length;let R=seq(l).map(j=>j===0?one:zero);
   for(let j=n-1;j>=0;j--){let S=seq(l).map(()=>zero);for(let a=0;a<l;a++)for(let b=0;b<2;b++){
     const k=(2*a+b)%l;S[k]=or(S[k],and(R[a],b?j:inv[j]))}R=S}
   const phase=fold(R.filter((_,i)=>r.v[(i-r.u.length%l+l)%l]),or,zero);
   terms.push(and(and(not(lt(r.u.length)),lt(stop)),phase));
  }
  const out=fold(terms,or,zero);
  function evalAt(i){const V=seq(n).map(j=>i>>j&1);V.push(0,1);for(const [o,a,b] of G)V.push(o==="and"?V[a]&V[b]:o==="or"?V[a]|V[b]:1-V[a]);return V[out]}
  return {gates:G.length,evalAt};
 }
 // Finite normalized macro configuration graph. State includes entire bounded work window.
 // Exit and infinite nonreading loops go to sink; early halts absorb remaining input.
 function macro(M,S,Q){
  const A=-1,R=-2,X=-3,term=q=>q<0,ident=c=>JSON.stringify(c);
  function step(c,s){let [q,h,v]=c;let [r,w,d]=M.step(q,v[h],s);ck(r>=-2&&r<Q&&[0,1,2].includes(w)&&[-1,0,1].includes(d),"machine");
   let t=v.slice();t[h]=w;h=Math.max(0,h+d);return h>=S?[X]:r<0?[r]:[r,h,t]}
  function closure(c,end=false){let seen=new Set();while(!term(c[0])&&(end||!M.read(c[0]))){
   let id=ident(c);if(seen.has(id))return [X];seen.add(id);c=step(c,2)}return c}
  const C=[],index=new Map(),D=[];
  function intern(c){let id=ident(c);if(!index.has(id)){index.set(id,C.length);C.push(c)}return index.get(id)}
  const start=intern(closure([0,0,Array(S).fill(2)]));
  for(let i=0;i<C.length;i++){let c=C[i];D.push([0,1].map(b=>intern(term(c[0])?c:closure(step(c,b)))))}
  const terminal=C.map(c=>closure(c,true)[0]);ck(C.length<=Q*S*3**S+3);
  return {D,start,terminal};
 }
 let seed=80369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const graphs=[];for(let z=0;z<16;z++)graphs.push(seq(2).map(i=>seq(2).map(j=>z>>(2*i+j)&1)));
 for(let k of [3,4,6,8])for(let t=0;t<12;t++)graphs.push(seq(k).map(()=>[rand(k),rand(k)]));
 let targetChecks=0,reps=0,addresses=0,maxStored=0,maxGates=0,originalRuns=0,originalRejects=0,macroReps=0,sinks=0;
 function check(D,start,N,target,w){
  targetChecks++;if(!w)return null;
  let r=compress(D,start,w),C=circuit(r,N);
  ck(r.u.length+r.m*r.v.length+r.w.length===N,"length");
  let q=start,x=0;for(let i=0;i<N;i++){let b=at(r,i);ck(C.evalAt(i)===b,"compiled address");q=D[q][b];if(N<=16)x|=b<<i;addresses++}
  ck(q===target,"terminal");reps++;maxStored=Math.max(maxStored,r.u.length+r.v.length+r.w.length);maxGates=Math.max(maxGates,C.gates);return x;
 }
 for(const D of graphs)for(const N of [1,2,4,8,16,32,128]){let P=paths(D,0,N);
  // Independent forward reachability, exact length.
  let R=new Set([0]);for(let i=0;i<N;i++)R=new Set([...R].flatMap(q=>D[q]));
  for(let t=0;t<D.length;t++){let w=P(t);ck(Boolean(w)===R.has(t));check(D,0,N,t,w)}}
 const machines=[
  {S:1,Q:2,read:q=>true,step:(q,v,x)=>x===2?[q===0?-1:-2,v,0]:[q^x,x,0]},
  {S:2,Q:3,read:q=>q!==1,step:(q,v,x)=>q===1?[2,v,-1]:x===2?[q===0?-2:-1,v,0]:q===0?[1,x,1]:[x?-2:0,v,0]},
  {S:1,Q:1,read:q=>true,step:(q,v,x)=>x===1?[-2,v,0]:x===2?[-1,v,0]:[0,v,0]},
  {S:1,Q:1,read:q=>false,step:(q,v,x)=>[0,v,0]},
  {S:1,Q:1,read:q=>true,step:(q,v,x)=>[0,v,1]},
  {S:1,Q:1,read:q=>true,step:(q,v,x)=>x===2?[-2,v,0]:[0,v,0]}
 ];
 for(let t=0;t<16;t++){const Q=3,S=2,read=seq(Q).map(()=>!!rand(2)),A=seq(Q).map(()=>seq(3).map(()=>seq(3).map(()=>[rand(Q+2)-2,rand(3),rand(3)-1])));machines.push({Q,S,read:q=>read[q],step:(q,v,x)=>A[q][v][x]})}
 for(const M of machines){const {D,start,terminal}=macro(M,M.S,M.Q);
  for(const N of [1,2,4,8]){const T=(N+1)*(M.Q*M.S*3**M.S+3)+1,P=paths(D,start,N);
   for(let x=0;x<1<<N;x++){let q=run(D,start,seq(N).map(i=>x>>i&1)),r=tape.run(M,x,N,T),last=r.rows.at(-1);
    let expected=r.rows.some(z=>z[1]>=M.S)||last[3]>=0?-3:last[3];
    ck(terminal[q]===expected,"macro vs original");originalRuns++;if(expected===-2)originalRejects++;if(expected===-3)sinks++}
   for(let t=0;t<D.length;t++)if(terminal[t]===-2&&P(t)){let x=check(D,start,N,t,P(t)),r=tape.run(M,x,N,T);
    ck(r.rows.at(-1)[3]===-2&&!r.rows.some(z=>z[1]>=M.S),"original rejected representative");macroReps++}
  }
 }
 return {status:"PASS",graphs:graphs.length,machines:machines.length,targetChecks,reps,addresses,maxStored,maxGates,originalRuns,originalRejects,macroReps,sinks};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true)),null,2));}
