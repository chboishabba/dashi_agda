// Actual Section88 tape graph: one-sided low-degree terminal certificate and Section95 plateau.
function polynomialCover(g,d,B){
 const ck=(x,m)=>{if(!x)throw Error(m||"cover")},bit=i=>1n<<BigInt(i),pivot=x=>x.toString(2).length-1;
 ck(g.status==="EXACT"&&g.r===g.N&&g.allowed.every(x=>x===1)&&g.N<=64&&d>=0&&d<=3);
 const N=g.N,mon=[],degrees=[];
 function terms(start,left,x){if(!left){B.pay();mon.push(x);return}for(let i=start;i<=N-left;i++)terms(i+1,left-1,x|bit(i))}
 for(let k=0;k<=Math.min(d,N);k++){let s=mon.length;terms(0,k,0n);while(degrees.length<mon.length)degrees.push(k);B.pay(mon.length-s)}
 const index=new Map(mon.map((x,i)=>[x,i])),D=mon.length,trans=[];
 for(let i=0;i<N;i++){let T=[];for(let j=0;j<D;j++){B.pay();if(mon[j]&bit(i))T.push([j,index.get(mon[j]^bit(i))])}trans.push(T)}
 let stats={rows:0,xors:0,maps:0,peakRank:0,terminal:0};
 function insert(M,x){stats.rows++;while(x){B.pay(1+Math.ceil(D/32));let p=pivot(x);if(!M.has(p)){M.set(p,x);stats.peakRank=Math.max(stats.peakRank,M.size);return}x^=M.get(p);stats.xors++}}
 function set1(x,i){stats.maps++;let y=x;for(let [j,k] of trans[i]){B.pay();if(x&bit(k))y|=bit(j);else y&=~bit(j)}return y}
 const states=new Map([[g.root,new Map([[0,1n]])]]),A=new Map();
 for(let j=0;j<g.nodes.length;j++){const z=g.nodes[j],M=states.get(j);if(!M)continue;states.delete(j);B.pay();
  if(z.q<0||z.t===g.T){if(z.q===-2)continue;stats.terminal++;
   // Unread coordinates: both possible values, through the SAME linear
   // embedding. Closure spans all suffix completions, not a sampled subset.
   for(let i=z.p;i<N;i++)for(let x of [...M.values()])insert(M,set1(x,i));
   for(let x of M.values())insert(A,x);
  }else for(let e of z.edges){B.pay();ck(e.to!==null&&e.to>j);let Q=states.get(e.to);if(!Q)states.set(e.to,Q=new Map());for(let x of M.values())insert(Q,e.position!==null&&e.input===1?set1(x,e.position):x)}
 }
 function parity(x){let r=0;while(x){B.pay();x&=x-1n;r^=1}return r}
 function evalLift(x){let y=0n;for(let j=0;j<D;j++){B.pay();if((mon[j]&x)===mon[j])y|=bit(j)}return y}
 if(A.size===D)return {status:"UNKNOWN",rank:A.size,dimension:D,stats,mon,evalLift};
 const j=mon.findIndex((_,i)=>!A.has(i)),order=[...A.keys()].sort((a,b)=>a-b);
 let c=bit(j);for(let i of order)if(parity(A.get(i)&c))c^=bit(i);
 ck(c&&[...A.values()].every(x=>!parity(x&c)),"annihilator");
 // Lowest-degree nonzero coefficient (mon is degree ordered).
 let p=mon.findIndex((_,i)=>!!(c&bit(i))),word=mon[p];
 ck(parity(evalLift(word)&c)===1,"minimal monomial");
 return {status:"WITNESS",rank:A.size,dimension:D,degree:degrees[p],word,coefficient:c,terms:mon.filter((_,i)=>!!(c&bit(i))),stats,mon,evalLift};
}
function campaign(K,G,tape,S,poly){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),par=x=>{let b=0;while(x){x&=x-1n;b^=1}return b},bit=i=>1n<<BigInt(i);
 const table=(n,read,step)=>seq(n).map(q=>({read:read(q),rows:seq(3).map(v=>seq(3).map(x=>step(q,v,x)))}));
 let fixtures=0,original=0,rankChecks=0,zeroChecks=0,replays=0,refusals=0,controls=[],seed=960370;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 function test(N,T,A,name){let B=new K.Work(400000000),g=G.tapeGraph(A,N,T,seq(N).map(()=>0),seq(N).map(()=>1),N,B);ck(g.status==="EXACT");let M=G.machine(A),truth=seq(2**N).map(x=>{original++;return tape.run(M,i=>x>>i&1,N,T).rows.at(-1)[3]===-2}),rows=[];
  for(let d=0;d<=3;d++){let q=poly(g,d,B),basis=new Map();for(let x=0;x<truth.length;x++)if(!truth[x]){
   // Independent enumeration builds evaluation vectors directly from monomials.
   let v=q.mon.reduce((a,m,j)=>(m&BigInt(x))===m?a|bit(j):a,0n);
   if(q.status==="WITNESS"){ck(!par(v&q.coefficient),"nonreject annihilation");zeroChecks++}
   while(v){let j=v.toString(2).length-1;if(!basis.has(j)){basis.set(j,v);break}v^=basis.get(j)}
  }
  ck(q.rank===basis.size&&((q.status==="UNKNOWN")===(q.rank===q.dimension)),"source rank");rankChecks++;
  if(q.status==="WITNESS"){ck(truth[Number(q.word)]);ck(G.reopenTape(g,q.word,B).terminal===-2);ck(tape.run(M,i=>Number(q.word>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2);replays++}else refusals++;
  rows.push({d,status:q.status,rank:q.rank,dimension:q.dimension,word:q.word===undefined?null:String(q.word),degree:q.degree??null,terms:q.terms?.map(String)??null})
  }fixtures++;if(name!=="random")controls.push({name,N,T,rows,graph:g.nodes.length})
 }
 for(let N of [4,6,8])test(N,2,table(3,()=>true,(q,v,x)=>q===0?[x?2:1,2,0]:[q===2&&x?-2:-1,2,0]),"quadratic full affine hull");
 // Reject only zero word: exact rejection degree N, but zero word simple.
 for(let N of [4,6,8])test(N,N,table(N,()=>true,(q,v,x)=>[x?-1:q===N-1?-2:q+1,2,0]),"low-complexity reject without degree-three annihilator");
 // Nonuniform early termination, cubic necessary to exclude a word with first three 1.
 for(let N of [4,6,8])test(N,3,table(3,()=>true,(q,v,x)=>[!x?-1:q===2?-2:q+1,2,0]),"early-stop cubic");
 for(let N of [4,6,8])test(N,N,table(N,()=>true,(q,v,x)=>[q===0&&x?-2:q>0&&x?-1:q===N-1?-2:q+1,2,0]),"high-degree rejection with linear one-sided certificate");
 for(let t=0;t<40;t++){let q=2+rnd(5),N=2+rnd(5),T=2*N+4,R=seq(q).map(()=>!!rnd(2));test(N,T,table(q,i=>R[i],()=>[rnd(q+2)-2,rnd(3),rnd(3)-1]),"random")}
 const F=[[1,5,-7],[-3,-6,2],[2,-7,5],[6,2,5],[7,-1,6],[3,-6,-4],[-2,-3,5],[2,-4,3],[5,4,3],[7,-4,6],[-6,4,-1],[5,-6,-7],[3,5,-4],[5,-3,2],[4,-3,1],[-5,1,-3],[-1,7,3],[4,7,-6]],n=7,k=4,p=[2,1,1,0,1,2,2,0,2,0],b=[];
 let H=new Map(),models=0;for(let x=0;x<128;x++)if(K.valid(F,BigInt(x))){models++;let h=seq(k).map(i=>seq(n).reduce((a,j)=>a+p[n-1+i-j]*(x>>j&1),0)%3).join("");H.set(h,(H.get(h)||0)+1)}
 let potentialNumerator=[...H.values()].reduce((a,h)=>a+h*(2-h),0),profile=[],exact=S.values(F,n,k,p,b);ck(potentialNumerator>0&&2*models<=3**k&&3**k<6*models);
 for(let cap of [0,1,2,4,8,16]){let B=new K.Work(20000000),q=S.adaptiveObserve(F,n,k,p,b,cap,B);ck(q.lower.every((x,i)=>x<=exact.v[i]&&exact.v[i]<=q.upper[i]));profile.push({cap,width:String(q.upper.reduce((a,x,i)=>a+x-q.lower[i],0n)),choose:q.choose,splits:q.stats.splits,work:B.cap-B.left})}
 ck(profile[0].width===profile[1].width&&profile[1].splits===1&&!profile[1].choose.length&&profile.at(-1).choose.length);
 const F2=[[-2,-7,5],[4,3,-2],[4,3,-5],[3,-4,-5],[-6,3,-7],[-1,5,4],[-1,4,-6],[-8,6,1],[8,-6,-7],[-8,5,-4],[-7,2,-3],[8,3,-4],[3,4,-1],[7,-4,6],[6,-4,-5],[4,-1,-5],[3,-7,1],[7,-8,-3],[7,-8,-1],[1,-3,-7]],n2=8,k2=4,p2=[1,0,1,2,1,1],b2=[],L=BigInt(n2+2*k2-1);
 const points=seq(2**n2).filter(x=>K.valid(F2,BigInt(x))),history=p2.map((d,i)=>{let q=S.values(F2,n2,k2,p2.slice(0,i),[]);ck(8n*L*q.v[d]>=-q.den,"admitted root path");return {d,v:String(q.v[d]),den:String(q.den)}});
 let V=0,count=0;
 for(let a=0;a<3**(n2+k2-1-p2.length);a++){let c=a,seed=p2.slice();while(seed.length<n2+k2-1){seed.push(c%3);c=Math.floor(c/3)}
  let H=new Map();for(let x of points){let t=seq(k2).map(i=>seq(n2).reduce((s,j)=>s+seed[n2-1+i-j]*(x>>j&1),0)%3).join("");H.set(t,(H.get(t)||0)+1)}
  V+=[...H.values()].reduce((s,h)=>s+h*(2-h),0);count++}
 ck(V>0&&2*points.length<=3**k2&&3**k2<6*points.length);
 let ref=S.values(F2,n2,k2,p2,b2),profile2=[];
 for(let cap of [0,1,2,4,8,16,32,64]){let B=new K.Work(20000000),q=S.adaptiveObserve(F2,n2,k2,p2,b2,cap,B);ck(q.lower.every((x,i)=>x<=ref.v[i]&&ref.v[i]<=q.upper[i]));profile2.push({cap,width:String(q.upper.reduce((a,x,i)=>a+x-q.lower[i],0n)),choose:q.choose,splits:q.stats.splits,work:B.cap-B.left})}
 ck(profile2[0].width===profile2[1].width&&profile2[1].splits===1&&!profile2[1].choose.length);
 let reachablePlateau={F:F2,n:n2,k:k2,p:p2,b:b2,models:points.length,history,potentialNumerator:V,potentialDenominator:count*3**k2,contrast:ref.v.map(String),contrastDenominator:String(ref.den),profile:profile2};
 return {fixtures,original,rankChecks,zeroChecks,replays,refusals,controls,reachablePlateau,plateau:{F,n,k,p,b,models,potentialNumerator,potentialDenominator:81,contrast:exact.v.map(String),contrastDenominator:String(exact.den),profile}}
}
module.exports={polynomialCover,campaign};
if(require.main===module){const K=require('./check_pnp_mixed_source_certificate_20261129.js'),G=require('./check_pnp_section88_graph_consumers_20261201.js')(require('./modular_hyperfabric_wire.js'),K.Work,K.Refusal);console.log(JSON.stringify(campaign(K,G,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_section94_weighted_sector_20261202.js'),polynomialCover),null,2))}
