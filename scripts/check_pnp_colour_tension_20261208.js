// Johl Brown / DASHI: graph colouring -> nowhere-zero F3 tension -> original signed syndrome. Classical chromatic/tension correspondence; source rank convention inherited.
function tension(){
 const ck=(p,m)=>{if(!p)throw Error(m)},mod=x=>(x%3+3)%3;
 function chart(n,E,preferredRoots=[]){
  ck(Number.isSafeInteger(n)&&n>=1&&E.every(e=>Array.isArray(e)&&e.length===2&&e.every(v=>Number.isSafeInteger(v)&&v>=0&&v<n)&&e[0]!==e[1]),"graph");
  ck(Array.isArray(preferredRoots)&&preferredRoots.every(v=>Number.isSafeInteger(v)&&v>=0&&v<n),"root inventory");
  const adj=Array.from({length:n},()=>[]);E.forEach(([u,v],i)=>{adj[u].push([v,i,1]);adj[v].push([u,i,-1])});
  const root=Array(n).fill(-1),P=Array.from({length:n},()=>new Map()),tree=[],roots=[];
  for(let s of [...preferredRoots,...Array.from({length:n},(_,i)=>i)])if(root[s]<0){root[s]=s;roots.push(s);let Q=[s];for(let j=0;j<Q.length;j++){let u=Q[j];for(let [v,i,d] of adj[u])if(root[v]<0){root[v]=s;P[v]=new Map(P[u]);P[v].set(i,d);tree.push(i);Q.push(v)}}}
  const ts=new Set(tree),chords=E.map((_,i)=>i).filter(i=>!ts.has(i));
  const C=chords.map(i=>{let [u,v]=E[i],r=Array(E.length).fill(0);r[i]=1;for(let [j,d] of P[v])r[j]=mod(r[j]-d);for(let [j,d] of P[u])r[j]=mod(r[j]+d);return r});
  const diff=x=>E.map(([u,v])=>mod(x[v]-x[u]));
  const lift=(y,a=roots.map(()=>0))=>{let base=new Map(roots.map((r,i)=>[r,a[i]]));return P.map((p,v)=>mod(base.get(root[v])+[...p].reduce((s,[i,d])=>s+d*y[i],0)))};
  const valid=x=>x.length===n&&x.every(a=>[0,1,2].includes(a))&&E.every(([u,v])=>x[u]!==x[v]);
  const consistent=y=>y.length===E.length&&y.every(a=>[1,2].includes(a))&&C.every(r=>mod(r.reduce((s,a,i)=>s+a*y[i],0))===0);
  // Binary edge bits b=0,1 encode y=1+b. Existing F3 normal_fold:
  // columns have one final observer coordinate, here identically zero.
  const cols=E.map((_,i)=>[...C.map(r=>r[i]),0]),target=C.map(r=>mod(-r.reduce((a,b)=>a+b,0)));
  return {n,E,root,roots,tree,chords,P,C,cols,target,diff,lift,valid,consistent};
 }
 function count(T,cap,mode="auto"){
  ck(Number.isSafeInteger(cap)&&cap>=0,"cap");let work=0,peak=0,model=null,N=0n;const pay=k=>{if(k>cap-work)throw 0;work+=k};
  if(mode==="auto")mode=Math.log(2)*T.tree.length<=Math.log(3)*T.chords.length?"tree":"syndrome";
  try{
   pay(1+T.n+T.E.length+T.chords.length*T.E.length);
   if(mode==="tree"){
    let y=Array(T.E.length).fill(0);const rec=j=>{pay(1);if(j===T.tree.length){pay(1+T.n+T.E.length+T.P.reduce((s,p)=>s+p.size,0));let x=T.lift(y);if(T.valid(x)){N++;model??=x;}return}
     for(let a of [1,2]){y[T.tree[j]]=a;rec(j+1)}};
    rec(0);peak=1;
   }else if(mode==="syndrome"){
    const r=T.chords.length,z=Array(r).fill(0).join(","),m=T.E.length;
    let S=new Map([[z,{count:1n,word:0n}]]);peak=1;
    for(let i=0;i<m;i++){let Q=new Map();for(let [k,a] of S){let v=r?k.split(",").map(Number):[];for(let b=0;b<2;b++){pay(1+r);let t=v.map((x,j)=>mod(x+b*T.C[j][i])).join(","),q=Q.get(t);if(q)q.count+=a.count;else Q.set(t,{count:a.count,word:a.word+(BigInt(b)<<BigInt(i))})}}S=Q;peak=Math.max(peak,S.size)}
    let a=S.get(T.target.join(","));if(a){N=a.count;let y=T.E.map((_,i)=>1+Number(a.word>>BigInt(i)&1n));ck(T.consistent(y),"syndrome witness");model=T.lift(y)}
   }else throw Error("mode");
   if(model)ck(T.valid(model),"original witness");
   return {status:N?"WITNESS":"EMPTY",count:String(N*3n**BigInt(T.roots.length)),tensions:String(N),model,work,peak,mode};
  }catch(e){if(e!==0)throw e;return {status:"UNKNOWN",work,peak,mode}}
 }

 // Exact finite character sum, in the original balanced-ternary rank order.
 // y_e in {-1,+1}: omega^a+omega^-a is 2 at a=0 and -1 elsewhere.
 // No floating point, and the zero dual address is the centered rank.
 function fullSupportDual(C,m,cap,sourceSize=0,trackWeights=false){
  ck(Number.isSafeInteger(cap)&&cap>=0,"cap");let work=0,states=0n,anchor=null;const pay=k=>{if(k>cap-work)throw 0;work+=k};
  try{
   const r=C.length;
   ck(Number.isSafeInteger(m)&&m>=0&&Number.isSafeInteger(sourceSize)&&sourceSize>=0,"dimensions");
   pay(1+sourceSize+m+r*m);ck(C.every(row=>Array.isArray(row)&&row.length===m&&row.every(a=>[0,1,2].includes(a))),"field rows");
   const d=Array(r).fill(0),phase=Array.from({length:m},(_,i)=>mod(-C.reduce((s,row)=>s+row[i],0)));
   let z=phase.filter(a=>a===0).length,total=0n;const D=3n**BigInt(r),a=(D-1n)/2n,weights=trackWeights?Array(m+1).fill(0n):null;
   // The chart is a rank bijection, not modular integer arithmetic on ranks.
   while(true){
    pay(1+m);if(weights){pay(1);weights[m-z]++;}total+=(m-z)%2?- (1n<<BigInt(z)):(1n<<BigInt(z));
    if(states===a){ck(phase.every(v=>v===0),"centered zero character");anchor=String(states)}
    states++;let i=0;
    while(i<r){
     pay(1+m);for(let e=0;e<m;e++){if(phase[e]===0)z--;phase[e]=mod(phase[e]+C[i][e]);if(phase[e]===0)z++;}
     d[i]++;if(d[i]<3)break;d[i]=0;i++;
    }
    if(i===r)break;
   }
   ck(states===D&&total>=0n&&total%D===0n,"exact Fourier integer count");
   const N=total/D;return {status:"COUNT",count:String(N),states:String(states),anchor,work,...(weights?{weights:weights.map(String)}:{})};
  }catch(e){if(e!==0)throw e;return {status:"UNKNOWN",states:String(states),work};}
 }
 function dualCount(T,cap){
  const r=fullSupportDual(T.C,T.E.length,cap,T.n);
  return r.status==="COUNT"?{...r,tensions:r.count,count:String(BigInt(r.count)*3n**BigInt(T.roots.length))}:r;
 }
 function treeSystem(T){
  const d=T.tree.length,idx=new Map(T.tree.map((e,j)=>[e,j])),zero=Array(d).fill(0),key=e=>e.join(",");
  const mono=(i,k)=>{let e=zero.slice();e[i]=k;return key(e)},F=[];
  for(let i=0;i<d;i++)F.push(new Map([[mono(i,3),1],[mono(i,1),2]]));
  for(let [u,v] of T.E){
   let a=Array(d).fill(0);for(let [i,s] of T.P[v])a[idx.get(i)]=mod(a[idx.get(i)]+s);for(let [i,s] of T.P[u])a[idx.get(i)]=mod(a[idx.get(i)]-s);
   let p=new Map([[key(zero),2]]);for(let i=0;i<d;i++)if(a[i]){p.set(mono(i,2),1);for(let j=i+1;j<d;j++)if(a[j]){let e=zero.slice();e[i]=e[j]=1;p.set(key(e),mod(2*a[i]*a[j]))}}F.push(p)
  }return F
 }

 // Literal proof transport. Each source variable has a homogeneous
 // linear image, so one strict mulX becomes a sum of strict mulX rows.
 // All mapped source axioms are either exact edge axioms or linear
 // combinations of cubic field axioms (characteristic three).
 function transport(A,T,B,proof,direction){
  const d=T.tree.length;ck(d>0&&proof.status==="EMPTY","refutation transport");
  const treeToVertex=direction==="tree-to-vertex";ck(treeToVertex||direction==="vertex-to-tree","direction");
  const ns=treeToVertex?d:T.n,nt=treeToVertex?T.n:d,Fs=treeToVertex?treeSystem(T):A.graph(T.n,T.E),Ft=treeToVertex?A.graph(T.n,T.E):treeSystem(T);
  A.replay(ns,Fs,B,proof);
  const index=new Map(T.tree.map((e,j)=>[e,j])),linear=treeToVertex?T.tree.map(e=>{let [u,v]=T.E[e];return [[v,1],[u,2]]}):T.P.map(p=>[...p].map(([i,s])=>[index.get(i),mod(s)]));
  const exp=k=>k.split(",").map(Number),key=e=>e.join(","),zero=Array(nt).fill(0).join(","),deg=p=>[...p.keys()].reduce((a,k)=>Math.max(a,exp(k).reduce((x,y)=>x+y,0)),0);
  function add(p,q,c=1){let z=new Map(p);for(let [k,a] of q){let v=mod((z.get(k)||0)+c*a);if(v)z.set(k,v);else z.delete(k)}return z}
  const scale=(p,c)=>add(new Map(),p,c);
  function mul(p,i){return new Map([...p].map(([k,a])=>{let e=exp(k);e[i]++;return [key(e),a]}))}
  function lm(p,L){let q=new Map();for(let [j,c] of L)q=add(q,mul(p,j),c);return q}
  function subst(p){let q=new Map();for(let [k,a] of p){let z=new Map([[zero,a]]),e=exp(k);for(let i=0;i<ns;i++)for(let j=0;j<e[i];j++)z=lm(z,linear[i]);q=add(q,z)}return q}
  const lines=[],ids=[],ax=new Map();let peak=0;
  function row(rule,p,parents=[],extra=null){ck(deg(p)<=B,"transport strict degree");peak=Math.max(peak,deg(p));let i=lines.length;lines.push({rule,p,parents,extra});return i}
  function axiom(i){if(!ax.has(i))ax.set(i,row("ax",Ft[i],[],i));return ax.get(i)}
  const sm=(i,c)=>c===1?i:row("scale",scale(lines[i].p,c),[i],c);
  const plus=(i,j)=>row("add",add(lines[i].p,lines[j].p),[i,j]);
  function sum(rows,fallback){if(!rows.length)return sm(fallback,0);return rows.slice(1).reduce(plus,rows[0])}
  for(let i=0;i<proof.lines.length;i++){
   let p=proof.lines[i],j;
   if(p.rule==="ax"){
    let a=p.extra,k=treeToVertex?d:T.n,k2=treeToVertex?T.n:d;
    if(a>=k)j=axiom(k2+a-k);
    else j=sum(linear[a].map(([v,c])=>sm(axiom(v),c)),axiom(0));
   }else if(p.rule==="scale")j=sm(ids[p.parents[0]],p.extra);
   else if(p.rule==="add")j=plus(ids[p.parents[0]],ids[p.parents[1]]);
   else if(p.rule==="mul"){
    let h=ids[p.parents[0]];j=sum(linear[p.extra].map(([v,c])=>sm(row("mul",mul(lines[h].p,v),[h],v),c)),h);
   }else throw Error("unexpected proof rule");
   let want=subst(p.p),got=lines[j].p;ck(want.size===got.size&&[...want].every(([k,v])=>got.get(k)===v),"literal polynomial substitution");ids.push(j)
  }
  const result={status:"EMPTY",root:ids[proof.root],lines,basis:[],peak,occ:lines.reduce((a,l)=>a+l.p.size,0)};
  A.replay(nt,Ft,B,result);let trim=A.trim(result);A.replay(nt,Ft,B,trim);return {sourceLines:proof.lines.length,transportedLines:lines.length,retainedLines:trim.lines.length,retainedOccurrences:trim.retainedOccurrences,peak}
 }
 function campaign(A){
  let graphs=0,points=0,reopens=0,dpChecks=0,rankChecks=0,dualChecks=0;
  for(let n=1;n<=5;n++){let pairs=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)pairs.push([u,v]);
   for(let mask=0;mask<2**pairs.length;mask++){let E=pairs.filter((_,i)=>mask>>i&1),T=chart(n,E),N=0;for(let k=0;k<3**n;k++){let j=k,x=Array.from({length:n},()=>{let a=j%3;j=Math.floor(j/3);return a}),y=T.diff(x),a=T.roots.map(i=>x[i]);ck(T.lift(y,a).every((v,i)=>v===x[i]),"ranked gradient reconstruction");ck(T.consistent(y)===T.valid(x),"exact proper colour");if(T.valid(x)){N++;reopens++;}points++}
    for(let mode of ["tree","syndrome"]){let r=count(T,3000000,mode);ck(r.status!=="UNKNOWN"&&BigInt(r.count)===BigInt(N),"exact count");dpChecks++}let dual=dualCount(T,3000000);ck(dual.status==="COUNT"&&BigInt(dual.count)===BigInt(N),"dual character parity");dualChecks++;graphs++;
   }}
  // Actual E8 address convention, centered digit 1, LST first.
  for(let n=0;n<=8;n++)for(let i=0;i<3**n;i++){let k=i,t=Array.from({length:n},()=>{let a=k%3-1;k=Math.floor(k/3);return a});ck(t.reduce((s,a,j)=>s+(a+1)*3**j,0)===i,"rank roundtrip");rankChecks++}
  let grids=[];for(let depth of [3,4]){let size=3**depth,anchor=(size-1)/2,grid=[];
   for(let i=0;i<size;i++)for(let j=0;j<depth;j++)if(Math.floor(i/3**j)%3<2)grid.push([i,i+3**j]);
   let G=chart(size,grid,[anchor]),x=Array.from({length:size},(_,i)=>mod(Array.from({length:depth},(_,j)=>Math.floor(i/3**j)%3).reduce((s,a)=>s+a,0)));
   ck(G.roots.length===1&&G.roots[0]===anchor&&G.valid(x)&&G.consistent(G.diff(x)),"original centered grid colouring");
   ck(G.lift(G.diff(x),[x[anchor]]).every((v,i)=>v===x[i]),"centered anchor readback");
   grids.push({depth,vertices:size,edges:grid.length,anchor,cycleRank:G.chords.length});
  }
  let e4=[];for(let u=0;u<5;u++)for(let v=u+1;v<5;v++)e4.push([u,v]);let four=dualCount(chart(5,e4.slice(0,8)),100000);ck(four.status==="COUNT"&&four.states==="81"&&four.anchor==="40","four dual trit anchor");
  let c5=Array.from({length:5},(_,i)=>[i,(i+1)%5]),gm=[...c5,...c5.flatMap(([i,j])=>[[i,j+5],[j,i+5]]),...Array.from({length:5},(_,i)=>[i+5,10])],T=chart(11,gm),res=count(T,3000000,"tree");ck(res.status==="EMPTY","GM");
  const rows=[];let treeProof;for(let B of [2,3,4]){let F=treeSystem(T),r=A.saturate(T.tree.length,F,B,5000000);A.replay(T.tree.length,F,B,A.trim(r));rows.push({B,status:r.status,rank:r.rank,work:r.work,lines:r.lines.length,retained:A.trim(r).lines.length});if(r.status==="EMPTY")treeProof=A.trim(r)}
  ck(rows[1].status==="NO_REFUTATION_AT_CAP"&&rows[2].status==="EMPTY","strict degree invariance");
  let original=A.trim(A.saturate(T.n,A.graph(T.n,T.E),4,3000000)),transported={toVertex:transport(A,T,4,treeProof,"tree-to-vertex"),toTree:transport(A,T,4,original,"vertex-to-tree")};let dual=dualCount(T,5000000);ck(dual.status==="COUNT"&&dual.count==="0","GM dual exact");ck(count(T,0).status==="UNKNOWN"&&dualCount(T,0).status==="UNKNOWN","cap");
  return {graphs,points,reopens,dpChecks,dualChecks,rankChecks,grids,fourDual:four,GM:{tree:res,rows,dual,transported},status:"PASS"};
 }
 return {chart,count,dualCount,fullSupportDual,treeSystem,transport,campaign};
}
if(typeof module!=="undefined"){module.exports=tension();if(require.main===module)console.log(JSON.stringify(module.exports.campaign(require('./check_pnp_strict_pc3_echelon_20261208.js')),null,2));}
