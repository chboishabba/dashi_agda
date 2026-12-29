// Johl Brown / DASHI: functional Boolean-to-F3 affine motif compiler, with binary coordinate guards; original signed source and unique reopening.
function motifs(){
 const ck=(b,m)=>{if(!b)throw Error(m)},mod=x=>(x%3+3)%3;
 function compile(n,F,cap=1000000){
  ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(F)&&Number.isSafeInteger(cap)&&cap>=0,"source");
  let v=n,rows=[],gates=[],source=[],work=0;const stop={};const pay=k=>{if(k>cap-work)throw stop;work+=k};
  // Expression [constant, variable, coefficient]; variable -1 is constant.
  const falseLit=l=>l>0?[1,l-1,2]:[0,-l-1,1], variable=i=>[0,i,1];
  function equation(terms,target){
   pay(1+terms.length);let m=new Map(),t=target;
   for(let [c,[a,i,b]] of terms){t=mod(t-c*a);if(i>=0){let x=mod((m.get(i)||0)+c*b);if(x)m.set(i,x);else m.delete(i)}}
   rows.push({terms:[...m].sort((a,b)=>a[0]-b[0]),target:t});
  }
  function gate(a,b){
   pay(4);let z=v++,w=v++,s=v++;
   equation([[1,a],[1,b],[-1,variable(z)],[-2,variable(w)]],0);
   equation([[1,variable(z)],[1,variable(w)],[1,variable(s)]],1);
   gates.push({a,b,z,w,s});return variable(w)
  }
  try{
   pay(n+F.length+1);
   for(let C of F){ck(Array.isArray(C),"clause");pay(C.length+1);for(let l of C)ck(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n,"literal");
    source.push(C.slice());let e=[1,-1,0];if(C.length){e=falseLit(C[0]);for(let l of C.slice(1))e=gate(e,falseLit(l))}
    equation([[1,e]],0);
   }
   return {status:"SYSTEM",n,variables:v,rows,gates,source,work}
  }catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",work}}
 }
 const value=(e,x)=>mod(e[0]+(e[1]<0?0:e[2]*x[e[1]]));
 function lift(S,bits){
  ck(S.status==="SYSTEM"&&bits.length===S.n&&bits.every(b=>b===0||b===1),"original bits");
  let x=bits.slice();for(let g of S.gates){let a=value(g.a,x),b=value(g.b,x);x[g.z]=a^b;x[g.w]=a*b;x[g.s]=1-x[g.z]-x[g.w]}
  return x;
 }
 function accepts(S,x){return S.status==="SYSTEM"&&x.length===S.variables&&x.every(b=>b===0||b===1)&&S.rows.every(r=>mod(r.terms.reduce((s,[i,a])=>s+a*x[i],0))===r.target)}
 // Independent final verification of the retained literal source.
 function originalWitness(S,bits){
  return Array.isArray(S.source)&&bits.length===S.n&&bits.every(b=>b===0||b===1)&&S.source.every(C=>C.some(l=>bits[Math.abs(l)-1]===Number(l>0)))
 }
 function dense(S,cap){
  ck(S.status==="SYSTEM"&&Number.isSafeInteger(cap)&&cap>=0,"dense");
  let reserve=BigInt(S.variables)*(BigInt(S.rows.length)+1n);if(reserve>BigInt(cap))return {status:"UNKNOWN"};
  return {status:"CHART",cols:Array.from({length:S.variables},(_,i)=>[...S.rows.map(r=>r.terms.find(([j])=>j===i)?.[1]??0),0]),target:S.rows.map(r=>r.target),cells:Number(reserve)}
 }

 // Homogeneous full-support code: y=h*(1+b); h=1 or 2.
 function codeRows(S,cellCap){
  ck(S.status==="SYSTEM"&&Number.isSafeInteger(cellCap)&&cellCap>=0,"code source");
  const m=S.variables+1,r=S.rows.length;
  if(BigInt(m+1)*BigInt(r+1)>BigInt(cellCap))return null;
  return {m,H:S.rows.map(row=>{let v=Array(m).fill(0),t=row.target;
   for(let [i,a] of row.terms){v[i]=a;t+=a}v[m-1]=mod(-t);return v;})}
 }
 function codeLift(S,x,h){
  ck(accepts(S,x)&&(h===1||h===2),"admitted Boolean lift");
  return [...x.map(b=>mod(h*(1+b))),h]
 }
 function codeReopen(S,y){
  ck(y.length===S.variables+1&&y.every(v=>v===1||v===2),"full support");
  let h=y[y.length-1],x=y.slice(0,-1).map(v=>mod(h*v)-1);
  ck(accepts(S,x),"original affine source");return x
 }
 function rowBasis(H,m,cap){
  const r=H.length,reserve=8n*BigInt(r+1)*BigInt(m+1)*BigInt(Math.min(r,m)+1);
  if(reserve>BigInt(cap))return null;
  let A=H.map(a=>a.slice()),p=0;
  for(let j=0;j<m;j++){let i=p;while(i<r&&!A[i][j])i++;if(i===r)continue;
   [A[p],A[i]]=[A[i],A[p]];let v=A[p][j];A[p]=A[p].map(x=>mod(x*v));
   for(let k=0;k<r;k++)if(k!==p&&A[k][j]){let a=A[k][j];A[k]=A[k].map((x,l)=>mod(x-a*A[p][l]))}p++;
  }return {basis:A.slice(0,p),reserve:Number(reserve)}
 }
 function codeAcquire(S,K,caps){
  ck(caps&&["cells","algebra","dual"].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0),"caps");
  let C=codeRows(S,caps.cells),algebra=0,dual=0,calls=0;
  const result=(status,more={})=>({status,algebra,dual,calls,...more});
  if(!C)return result("UNKNOWN",{reason:"cells"});
  let {m,H}=C;
  function query(rows){
   if(BigInt(m+1)*BigInt(rows.length+1)>BigInt(caps.cells))return null;
   let a=rowBasis(rows,m,caps.algebra-algebra);if(!a)return null;
   algebra+=a.reserve;let r=K.fullSupportDual(a.basis,m,caps.dual-dual,0,true);dual+=r.work;calls++;
   if(r.status!=="COUNT")return null;
   let z=BigInt(r.count);ck(z%2n===0n,"global sign multiplicity");return z/2n
  }
  let N=query(H);if(N===null)return result("UNKNOWN");if(!N)return result("EMPTY",{count:"0"});
  let original=N,bits=[];
  for(let i=0;i<S.n;i++){let row=Array(m).fill(0);row[i]=1;row[m-1]=2;
   let z=query([...H,row]);if(z===null)return result("UNKNOWN");
   ck(z>=0n&&z<=N,"conditional count");
   let b=Number(z===0n);bits.push(b);if(b)row[m-1]=1;else N=z;H.push(row)
  }
  ck(N===1n,"unique full source");let x=lift(S,bits),y=codeLift(S,x,1);
  ck(codeReopen(S,y).every((b,i)=>b===x[i])&&originalWitness(S,bits),"code and original reopen");
  return result("WITNESS",{count:String(original),model:bits,word:y});
 }
 function codeCampaign(K,V,golay){
  let count=0,points=0,codeWords=0,dualCalls=0,dualWork=0,algebra=0;
  const cases=[[0,[]],[0,[[]]],[2,[[1,2]]],[2,[[1],[-1]]],[3,[[1,-2,3]]]];
  const C=Array.from({length:4},(_,i)=>[1,2].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<16;mask++)cases.push([2,C.filter((_,i)=>mask>>i&1)]);
  for(let [n,F] of cases){let S=compile(n,F),C=codeRows(S,100000),expected=0;
   for(let k=0;k<2**n;k++){let b=Array.from({length:n},(_,i)=>k>>i&1);points++;if(!V.valid(F,BigInt(k)))continue;expected++;
    let x=lift(S,b);for(let h of [1,2]){let y=codeLift(S,x,h);ck(C.H.every(r=>mod(r.reduce((s,a,i)=>s+a*y[i],0))===0),"homogeneous code");ck(codeReopen(S,y).every((a,i)=>a===x[i]),"sign reopen");codeWords++}
   }
   let a=codeAcquire(S,K,{cells:100000,algebra:100000000,dual:150000000});
   ck(a.status===(expected?"WITNESS":"EMPTY")&&BigInt(a.count)===BigInt(expected),"full support acquisition "+JSON.stringify({n,F,expected,a}));
   if(a.model)ck(V.valid(F,a.model.reduce((s,b,i)=>s+(BigInt(b)<<BigInt(i)),0n)),"original reopened witness");dualCalls+=a.calls;dualWork+=a.dual;algebra+=a.algebra;count++;
  }
  let r=K.fullSupportDual(golay,12,1000000,0,true);
  ck(r.status==="COUNT"&&r.count==="24"&&r.weights.map(Number).join(",")==="1,0,0,0,0,0,264,0,0,440,0,0,24","original Golay coefficient");
  ck(codeAcquire(compile(2,[[1,2]]),K,{cells:0,algebra:0,dual:0}).status==="UNKNOWN","cap");
  return {cases:count,points,codeWords,dualCalls,dualWork,algebra,Golay:r,status:"PASS"}
 }

 // Primal hyperplane complement, preserving the original code coordinates.
 // All free coordinates are nonzero because they are actual source columns.

 // Situated residual consumer. Every recursive context has its own
 // local ordered coordinates. Cache words are in that order, never
 // in the original global IDs. Identical blocks share acquisition.
 function situatedReceiver(pay,goal,stats,remaining,K){
  const memo=new Map();
  function normalize(rows){
   const groups=new Map();
   for(let [a,mask] of rows){
    pay(1+a.length);
    if(!a.length){if(mask&1)return null;continue}
    let lead=a[0][1],b=a.map(([i,v])=>[i,mod(v*lead)]),f=0;
    for(let t=0;t<3;t++)if(mask>>t&1)f|=1<<mod(lead*t);
    if(b.length===1)f&=6;
    if(!f)continue;
    let key=b.map(([i,v])=>i+":"+v).join(","),g=groups.get(key);
    if(g)g.f|=f;else groups.set(key,{a:b,f,key});
   }
   let out=[...groups.values()];pay(1+out.length);
   // Charge the actual comparison calls, including their string lengths.
   out.sort((a,b)=>{pay(1+a.key.length+b.key.length);return a.key<b.key?-1:a.key>b.key?1:0});
   for(let {a,f} of out)if(f===7||(f===6&&a.length===1))return null;
   return out
  }
  function restrict(rows,i,v){
   return rows.map(({a,f:mask})=>{pay(1+a.length);let f=0,c=0,b=[];
    for(let [j,s] of a){if(j===i)c=s;else b.push([j>i?j-1:j,s])}
    for(let t=0;t<3;t++)if(mask>>t&1)f|=1<<mod(t-c*v);
    return [b,f]})
  }
  const zero=()=>({N:0n,word:null});
  function solve(input,n){
   pay(1+n);stats.calls++;
   let rows=normalize(input);if(rows===null){stats.pruned++;return zero()}
   let key=n+":"+rows.map(({key,f})=>key+":"+f).join(";");pay(1+key.length);
   stats.keySlots+=key.length;
   if(memo.has(key)){stats.hits++;return memo.get(key)}
   stats.states++;
   const publish=q=>{pay(1+(q.word?.length??0));memo.set(key,q);return q};
   if(!rows.length)return publish({N:goal==="count"?2n**BigInt(n):1n,word:Array(n).fill(1)});
   for(let {a,f} of rows){
    pay(1);if(a.length===1){let i=a[0][0],v=f===2?2:1;stats.forced++;
     let q=solve(restrict(rows,i,v),n-1);if(!q.N)return publish(zero());
     let word=q.word.slice();word.splice(i,0,v);return publish({N:q.N,word})
    }
   }
   // Existing binary implication chart, for witness mode only. Each
   // forbidden pair assignment contributes one literal 2-CNF clause.
   if(goal==="witness"&&K&&rows.every(r=>r.a.length<=2)){
    let F=[];for(let {a,f} of rows){pay(5);
     let [[i,u],[j,v]]=a;
     for(let x of [1,2])for(let y of [1,2])if(f>>mod(u*x+v*y)&1)F.push([x===1?i+1:-i-1,y===1?j+1:-j-1])
    }
    const budget=remaining(),B=new K.Work(budget);let I;
    try{I=K.implicationChart(n,F,B)}catch(e){if(e instanceof K.Refusal||e instanceof RangeError){pay(budget-B.left);pay(remaining()+1)}throw e}
    pay(budget-B.left);stats.binary++;
    if(I.bad)return publish(zero());
    ck(I.binary,"situated binary chart");pay(1+n+F.length*3);ck(K.valid(F,I.x),"situated SCC witness");
    const word=Array.from({length:n},(_,i)=>1+Number((I.x>>BigInt(i))&1n));return publish({N:1n,word})
   }
   let parent=Array.from({length:n},(_,i)=>i),root=i=>{while(parent[i]!==i){pay(1);i=parent[i]}return i};
   let degree=Array(n).fill(0);
   for(let {a} of rows){pay(1+a.length);let r=root(a[0][0]);for(let [i] of a){parent[root(i)]=r;degree[i]++}}
   let parts=new Map();for(let i=0;i<n;i++){let p=root(i);if(!parts.has(p))parts.set(p,{ids:[],rows:[]});parts.get(p).ids.push(i)}
   for(let row of rows){pay(1);parts.get(root(row.a[0][0])).rows.push(row)}
   if(parts.size>1){stats.splits++;let N=1n,word=Array(n).fill(0);
    for(let {ids,rows:rs} of parts.values()){
     pay(1+ids.length);let ix=new Map(ids.map((i,j)=>[i,j]));
     let q=solve(rs.map(({a,f})=>{pay(1+a.length);return [a.map(([i,v])=>[ix.get(i),v]),f]}),ids.length);
     if(!q.N)return publish(zero());if(goal==="count")N*=q.N;
     ids.forEach((i,j)=>word[i]=q.word[j])
    }return publish({N,word})
   }
   let i=0;for(let j=1;j<n;j++)if(degree[j]>degree[i])i=j;
   let N=0n,word=null;stats.branches++;
   for(let v of [1,2]){
    let q=solve(restrict(rows,i,v),n-1);
    if(q.N){N+=q.N;if(!word){word=q.word.slice();word.splice(i,0,v)}if(goal==="witness")break}
   }return publish({N,word})
  }
  return function rootSolve(input,n){
   // Only the homogeneous root has this symmetry. Restrict one
   // actual sign, then double the count, not an arbitrary residual.
   if(n===0||!input.length)return solve(input,n);
   const degree=Array(n).fill(0);pay(1+n);
   for(let [a,f] of input){ck(f===1,"homogeneous root");pay(1+a.length);for(let [i] of a)degree[i]++}
   let i=0;for(let j=1;j<n;j++)if(degree[j]>degree[i])i=j;
   let q=solve(restrict(input.map(([a,f])=>({a,f})),i,1),n-1);
   if(!q.N)return q;let word=q.word.slice();word.splice(i,0,1);pay(1+n);
   return {N:goal==="count"?2n*q.N:1n,word}
  }
 }
 function fullSupportPrimal(H,m,caps){
  ck(Number.isSafeInteger(m)&&m>=0&&Array.isArray(H)&&caps&&["cells","algebra","work"].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0),"primal parameters");
  let work=0,algebra=0,dimension=0,merges=0,duplicates=0,components=0,states=0,hits=0,maxComponent=0,leaves=0,frontier=0,rankWidth=0,keySlots=0,peakKey=0,pruned=0,chartSelected=null,charts=0;
  const situated={calls:0,states:0,hits:0,keySlots:0,pruned:0,forced:0,splits:0,branches:0,binary:0};
  const keyMode=caps.keyMode??'raw',goal=caps.goal??'count';ck(['raw','rank','consumer','situated'].includes(keyMode)&&['count','witness'].includes(goal),'mode');
  const stop={},pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>caps.work-work)throw stop;work+=k};
  const done=(status,extra={})=>({status,work,algebra,dimension,merges,duplicates,components,states,hits,maxComponent,leaves,frontier,keyMode,goal,rankWidth,keySlots,peakKey,pruned,chartSelected,charts,situated,...extra});
  try{
   if(BigInt(m+1)*BigInt(H.length+1)>BigInt(caps.cells))return done("UNKNOWN",{reason:"cells"});
   pay(1+H.length*(m+1));ck(H.every(a=>Array.isArray(a)&&a.length===m&&a.every(v=>[0,1,2].includes(v))),"source rows");
   const chartOrder=caps.chartOrder??"source";ck(["source","reverse","degree","auto"].includes(chartOrder),"chart order");
   const natural=Array.from({length:m},(_,i)=>i);
   function buildChart(order,name){
    // Matrix inventory and linear algebra are reserved separately.
    if(name!=="source")pay((m+1)*(H.length+1));
    let R=rowBasis(name==="source"?H:H.map(a=>order.map(j=>a[j])),m,caps.algebra-algebra);
    if(!R)return null;algebra+=R.reserve;
    const piv=R.basis.map(a=>a.findIndex(v=>v!==0)),P=new Set(piv),free=natural.filter(i=>!P.has(i)),d=free.length;
    if(BigInt(m+1)*BigInt(d+1)>BigInt(caps.cells))return null;
    pay((m+1)*(d+1));let fidx=new Map(free.map((v,i)=>[v,i])),pidx=new Map(piv.map((v,i)=>[v,i])),G=Array(m);
    for(let j=0;j<m;j++)G[order[j]]=free.map((v,i)=>fidx.has(j)?Number(fidx.get(j)===i):mod(-R.basis[pidx.get(j)][v]));
    let score=0;
    if(chartOrder==="auto"){pay((m+1)*(d+1));for(let a of G){let k=a.filter(Boolean).length;if(!k){score=-1;break}if(k>2)score+=k;}}
    return {G,d,score,name};
   }
   let candidates=[];
   if(chartOrder==="source"||chartOrder==="auto")candidates.push(buildChart(natural,"source"));
   if(chartOrder==="reverse"||chartOrder==="auto")candidates.push(buildChart(natural.slice().reverse(),"reverse"));
   if(chartOrder==="degree"){
    pay((m+1)*(H.length+1)+m*m);let deg=natural.map(j=>H.reduce((s,a)=>s+Number(a[j]!==0),0));
    candidates.push(buildChart(natural.slice().sort((i,j)=>deg[j]-deg[i]||i-j),"degree"));
   }
   let admitted=candidates.filter(Boolean);if(!admitted.length)return done("UNKNOWN",{reason:"chart budget"});
   let selectedChart=admitted.reduce((a,b)=>b.score<a.score?b:a),{G,d}=selectedChart;dimension=d;
   chartSelected=selectedChart.name;charts=admitted.length;
   let A=G.map(a=>a.slice()),active=Array.from({length:d},(_,i)=>i),history=[];
   // Normalize projectively (nonzero scalar multiples impose identical
   // nonvanishing conditions). Keep G unchanged for original publication.
   while(true){
    let seen=new Set(),B=[],pair=null;
    for(let a of A){
     pay(1+2*d);let ids=active.filter(i=>a[i]!==0);
     if(!ids.length)return done("EMPTY",{count:"0",reason:"zero form"});
     if(ids.length===1)continue;
     let scale=a[ids[0]],b=a.map(v=>mod(v*scale)),key=b.join(",");
     if(seen.has(key)){duplicates++;continue}seen.add(key);B.push(b);
     if(!pair&&ids.length===2)pair=[ids[0],ids[1],b[ids[1]]];
    }
    A=B;if(!pair)break;
    const [i,j,s]=pair; // x_i=s*x_j, hence x_j=s*x_i
    pay(1+active.length+A.length*(d+1));history.push([j,i,s]);merges++;
    active=active.filter(v=>v!==j);
    A=A.map(a=>{let b=a.slice();b[i]=mod(b[i]+s*b[j]);b[j]=0;return b});
   }
   // Connected components of the residual support hypergraph.
   pay((d+1)*(A.length+1));const parent=Array.from({length:d},(_,i)=>i),root=i=>{while(parent[i]!==i){pay(1);i=parent[i]}return i};
   let sparse=A.map(a=>active.filter(i=>a[i]).map(i=>[i,a[i]]));
   for(let a of sparse){let r=root(a[0][0]);for(let [i] of a){pay(1);parent[root(i)]=r}}
   let groups=new Map();for(let i of active){let r=root(i);if(!groups.has(r))groups.set(r,{vars:[],rows:[]});groups.get(r).vars.push(i)}
   for(let a of sparse)groups.get(root(a[0][0])).rows.push(a);
   components=groups.size;let count=1n,x=Array(d).fill(0);
   const solveSituated=keyMode==="situated"?situatedReceiver(pay,goal,situated,()=>caps.work-work,caps.binaryKernel):null;
   for(let {vars,rows} of groups.values()){
    maxComponent=Math.max(maxComponent,vars.length);
    if(solveSituated){
     pay(1+vars.length);
     let index=new Map(vars.map((v,i)=>[v,i]));
     let q=solveSituated(rows.map(a=>{pay(1+a.length);return [a.map(([i,v])=>[index.get(i),v]),1]}),vars.length);
     states=situated.states;hits=situated.hits;keySlots=situated.keySlots;pruned=situated.pruned;
     if(!q.N)return done("EMPTY",{count:"0",reason:"situated component"});
     if(goal==="count")count*=q.N;vars.forEach((i,j)=>x[i]=q.word[j]);continue
    }
    // Global negation acts freely on each nonempty independent component.
    // Fix the first sign, count the half, and multiply by two.
    const inc=new Map(vars.map(i=>[i,0]));for(let a of rows)for(let [i] of a){pay(1);inc.set(i,inc.get(i)+1)}
    // Compare source order and degree order by the actual crossing
    // residual inventory. Unstarted rows have fixed zero sum.
    pay(1+2*vars.length*vars.length);
    const orders=[vars.slice().sort((a,b)=>a-b),vars.slice().sort((a,b)=>inc.get(b)-inc.get(a)||a-b)];
    function plan(order){
     const p=new Map(order.map((i,j)=>[i,j])),first=[],last=[];
     for(let a of rows){let lo=order.length,hi=-1;for(let [i] of a){pay(1);let j=p.get(i);lo=Math.min(lo,j);hi=Math.max(hi,j)}first.push(lo);last.push(hi)}
     const live=order.map((_,j)=>{pay(1+rows.length);return last.map((v,k)=>first[k]<j&&v>=j?k:-1).filter(k=>k>=0)});
     return {order,first,last,live,width:live.reduce((s,a)=>Math.max(s,a.length),0),volume:live.reduce((s,a)=>s+a.length,0)};
    }
    const plans=orders.map(plan),best=caps.sourceOrder?plans[0]:plans.reduce((a,b)=>b.width<a.width||b.width===a.width&&b.volume<a.volume?b:a);
    vars=best.order;frontier=Math.max(frontier,best.width);
    let pos=new Map(vars.map((i,j)=>[i,j])),touch=vars.map(()=>[]),last=best.last,live=best.live;
    for(let k=0;k<rows.length;k++)for(let [i,v] of rows[k]){pay(1);touch[pos.get(i)].push([k,v])}
    // Rank observer: choose actual independent crossing rows. Equality
    // on these coordinates implies equality on all crossing partial sums.
    // Consumer observer: combine projectively equal remaining forms by
    // their forbidden-value masks, including not-yet-started forms.
    let selected=[],suffixGroups=[];
    if(keyMode==="rank"){
     for(let j=0;j<vars.length;j++){
      let basis=new Map(),keep=[];
      for(let k of live[j]){
       pay(1+j+rows[k].length);let a=Array(j).fill(0);
       for(let [i,v] of rows[k])if(pos.get(i)<j)a[pos.get(i)]=v;
       for(let p=0;p<j;p++){pay(1);if(!a[p])continue;
        if(basis.has(p)){pay(j);let b=basis.get(p),s=a[p];a=a.map((v,i)=>mod(v-s*b[i]))}
        else{pay(j);let s=a[p];basis.set(p,a.map(v=>mod(v*s)));keep.push(k);break}
       }
      }selected.push(keep);rankWidth=Math.max(rankWidth,keep.length);
     }
    }
    if(keyMode==="consumer"){
     for(let j=0;j<vars.length;j++){
      let groups=new Map();
      for(let k=0;k<rows.length;k++){
       pay(1+rows[k].length);if(last[k]<j)continue;
       let tail=rows[k].filter(([i])=>pos.get(i)>=j).map(([i,v])=>[pos.get(i),v]).sort((a,b)=>a[0]-b[0]);
       let s=tail[0][1],key=tail.map(([i,v])=>i+":"+mod(s*v)).join(",");
       if(!groups.has(key))groups.set(key,{arity:tail.length,members:[]});
       groups.get(key).members.push([k,s]);
      }suffixGroups.push([...groups.values()]);
     }
    }
    let memo=new Map(),sums=Array(rows.length).fill(0);
    function search(j){
     pay(1);if(j===vars.length){leaves++;return {N:1n,word:[]}}
     let coords;
     if(keyMode==="consumer"){
      coords=[];
      for(let g of suffixGroups[j]){
       pay(1+g.members.length);let mask=0;
       for(let [k,s] of g.members)mask|=1<<mod(-s*sums[k]);
       if(g.arity===1)mask&=6; // zero cannot be a nonzero sign
       if(mask===(g.arity===1?6:7)){pruned++;return {N:0n,word:null}}
       coords.push(mask);
      }
     }else{let ids=keyMode==="rank"?selected[j]:live[j];pay(1+ids.length);coords=ids.map(k=>sums[k])}
     keySlots+=coords.length;peakKey=Math.max(peakKey,coords.length);
     let key=j+":"+coords.join(",");
     if(memo.has(key)){hits++;return memo.get(key)}states++;
     let N=0n,word=null;
     for(let bit of j===0?[0]:[0,1]){
      const v=1+bit; // original active sign fibre, not the support mask
      pay(1+2*touch[j].length);let ok=true;
      for(let [k,a] of touch[j]){sums[k]=mod(sums[k]+a*v);if(last[k]===j&&sums[k]===0)ok=false}
      if(ok){let q=search(j+1);if(q.N){N+=q.N;if(!word){pay(1+q.word.length);word=[v,...q.word]}}}
      for(let [k,a] of touch[j])sums[k]=mod(sums[k]-a*v);
      if(goal==='witness'&&N)break;
     }
     let q={N,word};memo.set(key,q);return q
    }
    let q=search(0);if(!q.N)return done("EMPTY",{count:"0",reason:"component"});
    if(goal==='count')count*=2n*q.N;vars.forEach((i,j)=>x[i]=q.word[j]);
   }
   for(let [j,i,s] of history.reverse()){pay(1);x[j]=mod(s*x[i])}
   pay(1+(m+1)*(d+1)+(m+1)*(H.length+1));
   const y=G.map(a=>mod(a.reduce((s,v,i)=>s+v*x[i],0)));
   ck(x.every(v=>v===1||v===2)&&y.every(v=>v===1||v===2)&&H.every(a=>mod(a.reduce((s,v,i)=>s+v*y[i],0))===0),"original full support replay");
   return done("WITNESS",{...(goal==="count"?{count:String(count)}:{}),word:y});
  }catch(e){if(e!==stop&&!(e instanceof RangeError))throw e;return done("UNKNOWN",{reason:"resource"})}
 }
 function primalAcquire(S,caps){
  let C=codeRows(S,caps.cells);if(!C)return {status:"UNKNOWN",reason:"source cells"};
  let q=fullSupportPrimal(C.H,C.m,caps);
  if(q.status==="UNKNOWN")return q;
  if(q.status==="EMPTY")return q;
  let count=q.goal==="count"?BigInt(q.count):null;if(count!==null)ck(count%2n===0n,"sign multiplicity");
  let x=codeReopen(S,q.word),bits=x.slice(0,S.n);ck(lift(S,bits).every((v,i)=>v===x[i])&&originalWitness(S,bits),"functional and original reopening");
  return {...q,...(count===null?{}:{count:String(count/2n),codeCount:q.count}),model:bits}
 }
 function primalCampaign(K,V,golay){
  let cases=0,points=0,work=0,algebra=0,merges=0,hits=0,positive=0,negative=0,maxComponent=0,codeCases=0;
  let caps={cells:100000,algebra:100000000,work:20000000};
  function test(n,F){
   let S=compile(n,F),N=0n;for(let j=0;j<2**n;j++){N+=BigInt(V.valid(F,BigInt(j)));points++}
   let q=primalAcquire(S,caps);ck(q.status===(N?"WITNESS":"EMPTY")&&BigInt(q.count)===N,"primal source parity "+JSON.stringify({F,q}));
   if(q.model)ck(V.valid(F,q.model.reduce((s,b,i)=>s+(BigInt(b)<<BigInt(i)),0n)),"original witness");
   work+=q.work;algebra+=q.algebra;merges+=q.merges;hits+=q.hits;maxComponent=Math.max(maxComponent,q.maxComponent);positive+=Number(!!N);negative+=Number(!N);cases++;return q
  }
  let baseline=[];for(let [n,F] of [[0,[]],[0,[[]]],[2,[[1,2]]],[2,[[1],[-1]]],[3,[[1,-2,3]]]])baseline.push(test(n,F));
  let C=Array.from({length:4},(_,i)=>[1,2].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<16;mask++)baseline.push(test(2,C.filter((_,i)=>mask>>i&1)));
  let comparison={cases:baseline.length,work:baseline.reduce((s,q)=>s+q.work,0),algebra:baseline.reduce((s,q)=>s+q.algebra,0),merges:baseline.reduce((s,q)=>s+q.merges,0),states:baseline.reduce((s,q)=>s+q.states,0)};
  C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++)test(3,C.filter((_,i)=>mask>>i&1));
  let seed=369101,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  for(let n=1;n<=5;n++)for(let t=0;t<32;t++)test(n,Array.from({length:rnd(6)},()=>Array.from({length:rnd(4)},()=> (rnd(2)?1:-1)*(rnd(n)+1))));
  // Arbitrary small codes, including zero columns, duplicate rows,
  // empty matrix and the zero-length carrier. Independent exact dual.
  for(let m=0;m<=6;m++)for(let t=0;t<40;t++){
   let H=Array.from({length:rnd(5)},()=>Array.from({length:m},()=>rnd(3))),q=fullSupportPrimal(H,m,caps),z=K.fullSupportDual(H,m,1000000);
   ck(q.status!=="UNKNOWN"&&z.status==="COUNT"&&q.count===z.count,"generic code parity");codeCases++
  }
  let G=fullSupportPrimal(golay,12,caps);ck(G.count==="24","original Golay");
  let chain=[];for(let m of [8,16,32,64,128]){
   let H=Array.from({length:m-1},(_,i)=>Array.from({length:m},(_,j)=>j===i?1:j===i+1?2:0)),q=fullSupportPrimal(H,m,caps);ck(q.count==="2","equality chain");chain.push({m,...q,word:undefined})
  }
  // Parity-check rows x_i+x_j-x_aux=0: full support forces all
  // original signs equal, but the free dimension is still large.
  let forced=[];for(let d of [4,8,16,32,64]){
   let m=2*d-1,H=Array.from({length:d-1},(_,i)=>Array.from({length:m},(_,j)=>j===i||j===i+1?1:j===d+i?2:0));
   let q=fullSupportPrimal(H,m,caps);ck(q.count==="2"&&q.merges===d-1,"signed collapse");forced.push({d,...q,word:undefined})
  }
  let interacting=[];for(let d of [4,8,16,32,64,128]){
   let r=d-2,m=d+r,H=Array.from({length:r},(_,i)=>Array.from({length:m},(_,j)=>j===i?2:j>=r+i&&j<=r+i+2?1:0));
   let q=fullSupportPrimal(H,m,caps),a=0n,b=1n;for(let i=0;i<d+1;i++)[a,b]=[b,a+b];
   ck(q.count===String(2n*a)&&q.frontier<=2,"NAE path exact");
   interacting.push({d,...q,word:undefined})
  }
  let contrad=fullSupportPrimal([[1,0,2,2],[0,1,2,1]],4,caps);ck(contrad.status==="EMPTY","opposite signed constraint");
  let duplicate=fullSupportPrimal([[1,0,2,2],[0,1,1,1]],4,caps);ck(duplicate.count==="2"&&duplicate.duplicates>0,"projective duplicate");
  let independent=fullSupportPrimal([],64,caps);ck(independent.count===String(2n**64n)&&independent.components===64,"independent factorization");
  for(let k of ["cells","algebra","work"]){let z=fullSupportPrimal([[1,1,2]],3,{...caps,[k]:0});ck(z.status==="UNKNOWN","refusal "+k)}
  let retained=[[1]],source=compile(1,retained);retained[0][0]=-1;ck(originalWitness(source,[1])&&!originalWitness(source,[0]),"immutable original inventory");
  return {cases,points,positive,negative,codeCases,work,algebra,merges,hits,maxComponent,comparison,Golay:G,chain,forced,interacting,contrad,duplicate,independent:{...independent,word:undefined},refusals:3,sourceReadback:1,status:"PASS"}
 }

 function observerCampaign(K,V){
  let caps={cells:200000,algebra:100000000,work:20000000},cases=0,points=0,rank=0,consumer=0,raw=0,rankSlots=0,rawSlots=0,consumerSlots=0,prunes=0,rankWork=0,consumerWork=0,rawWork=0;
  function compare(H,m,expected){
   let a=fullSupportPrimal(H,m,{...caps,keyMode:"raw",sourceOrder:true}),b=fullSupportPrimal(H,m,{...caps,keyMode:"rank",sourceOrder:true}),q=fullSupportPrimal(H,m,{...caps,keyMode:"consumer",sourceOrder:true});
   ck([a,b,q].every(r=>r.status!=="UNKNOWN"&&BigInt(r.count)===expected),"observer parity "+JSON.stringify({H,m,a,b,q}));
   ck(a.states===b.states&&a.hits===b.hits,"rank observer exact state identity");
   cases++;raw+=a.states;rank+=b.states;consumer+=q.states;rawSlots+=a.keySlots;rankSlots+=b.keySlots;consumerSlots+=q.keySlots;prunes+=q.pruned;rawWork+=a.work;rankWork+=b.work;consumerWork+=q.work;
   return [a,b,q]
  }
  let seed=369102,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  for(let m=0;m<=8;m++)for(let t=0;t<40;t++){
   let H=Array.from({length:rnd(6)},()=>Array.from({length:m},()=>rnd(3))),N=0n;
   for(let i=0;i<2**m;i++){let y=Array.from({length:m},(_,j)=>1+(i>>j&1));if(H.every(a=>mod(a.reduce((s,v,j)=>s+v*y[j],0))===0))N++;points++}
   compare(H,m,N)
  }
  let formulas=0;let C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),S=compile(3,F),H=codeRows(S,caps.cells),N=0n;
   for(let x=0;x<8;x++)N+=BigInt(V.valid(F,BigInt(x)));
   compare(H.H,H.m,2n*N);let a=primalAcquire(S,{...caps,keyMode:"consumer"});ck(BigInt(a.count)===N,"original source consumer");formulas++
  }
  // Common suffix z. Every pair of prefix signs plus z must be NAE.
  // With fixed z this is independent sets of a path. Exactly 2 F_(d+2).
  let family=[];
  for(let d of [4,8,12,16]){
   let r=d-1,m=r+d+1,H=Array.from({length:r},(_,i)=>Array.from({length:m},(_,j)=>j===i?2:j===r+i||j===r+i+1||j===m-1?1:0));
   let a=0n,b=1n;for(let i=0;i<d+2;i++)[a,b]=[b,a+b];
   let q=compare(H,m,2n*a);family.push({d,raw:q[0],rank:q[1],consumer:q[2]});
  }
  return {cases,points,formulas,raw,rank,consumer,rawSlots,rankSlots,consumerSlots,prunes,rawWork,rankWork,consumerWork,family,status:"PASS"}
 }

 function witnessCampaign(V){
  const caps={cells:200000,algebra:100000000,work:20000000,keyMode:"consumer",goal:"witness"};
  let cases=0,positive=0,negative=0,states=0,countStates=0,work=0,countWork=0,refused=0;
  let C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),S=compile(3,F),expected=Array.from({length:8},(_,x)=>V.valid(F,BigInt(x))).some(Boolean);
   let a=primalAcquire(S,caps),b=primalAcquire(S,{...caps,goal:"count"});
   ck(a.status===(expected?"WITNESS":"EMPTY")&&a.status===b.status,"decision parity");
   if(expected)ck(a.count===undefined&&V.valid(F,a.model.reduce((s,v,i)=>s+(BigInt(v)<<BigInt(i)),0n)),"decision original witness");
   else ck(a.count==="0","exact exhaustive zero");
   states+=a.states;countStates+=b.states;work+=a.work;countWork+=b.work;positive+=Number(expected);negative+=Number(!expected);cases++;
  }
  for(let k of ["work","algebra","cells"]){let a=primalAcquire(compile(3,[[1,2,3]]),{...caps,[k]:0});ck(a.status==="UNKNOWN","decision refusal");refused++}
  return {cases,positive,negative,states,countStates,work,countWork,refused,status:"PASS"}
 }

 function chartCampaign(V){
  let caps={cells:200000,algebra:100000000,work:20000000,keyMode:"consumer",goal:"witness"},cases=0,autoSource=0,autoReverse=0,sourceWork=0,autoWork=0,sourceStates=0,autoStates=0,sourceAlgebra=0,autoAlgebra=0;
  let C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),S=compile(3,F),yes=Array.from({length:8},(_,x)=>V.valid(F,BigInt(x))).some(Boolean);
   let [a,b,c,d]=["source","reverse","degree","auto"].map(chartOrder=>primalAcquire(S,{...caps,chartOrder}));
   ck([a,b,c,d].every(r=>r.status===(yes?"WITNESS":"EMPTY")),"chart decision parity");
   if(yes)for(let q of [a,b,c,d])ck(V.valid(F,q.model.reduce((s,v,i)=>s+(BigInt(v)<<BigInt(i)),0n)),"chart original reopen");
   autoSource+=Number(d.chartSelected==="source");autoReverse+=Number(d.chartSelected==="reverse");sourceWork+=a.work;autoWork+=d.work;sourceStates+=a.states;autoStates+=d.states;sourceAlgebra+=a.algebra;autoAlgebra+=d.algebra;cases++;
  }
  let counts=0;
  for(let mask=0;mask<16;mask++){
   let F=C.slice(0,4).filter((_,i)=>mask>>i&1),S=compile(3,F),N=Array.from({length:8},(_,x)=>Number(V.valid(F,BigInt(x)))).reduce((s,a)=>s+a,0);
   for(let chartOrder of ["source","reverse","degree","auto"])ck(BigInt(primalAcquire(S,{...caps,goal:"count",chartOrder}).count)===BigInt(N),"chart count parity");
   counts++;
  }
  return {cases,counts,autoSource,autoReverse,sourceWork,autoWork,sourceStates,autoStates,sourceAlgebra,autoAlgebra,status:"PASS"}
 }

 function situatedCampaign(V){
  let caps={cells:200000,algebra:100000000,work:40000000},cases=0,points=0,oldStates=0,newStates=0,oldWork=0,newWork=0,hits=0,splits=0,forced=0,binary=0,witnessStates=0,witnessWork=0;
  function compare(H,m,N){
   let a=fullSupportPrimal(H,m,{...caps,keyMode:"consumer"}),b=fullSupportPrimal(H,m,{...caps,keyMode:"situated"});
   ck(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN"&&BigInt(a.count)===N&&BigInt(b.count)===N,"situated parity "+JSON.stringify({H,m,a,b}));
   let w=fullSupportPrimal(H,m,{...caps,keyMode:"situated",goal:"witness",binaryKernel:V});
   ck(w.status===(N?"WITNESS":"EMPTY")&&(!N||w.count===undefined),"situated witness");
   cases++;oldStates+=a.states;newStates+=b.states;oldWork+=a.work;newWork+=b.work;hits+=b.situated.hits;splits+=b.situated.splits;forced+=b.situated.forced;binary+=w.situated.binary;witnessStates+=w.states;witnessWork+=w.work;
   return [a,b,w]
  }
  let seed=369103,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  for(let m=0;m<=8;m++)for(let k=0;k<40;k++){
   let H=Array.from({length:rnd(6)},()=>Array.from({length:m},()=>rnd(3))),N=0n;
   for(let i=0;i<2**m;i++){let y=Array.from({length:m},(_,j)=>1+(i>>j&1));if(H.every(a=>mod(a.reduce((s,v,j)=>s+v*y[j],0))===0))N++;points++}
   compare(H,m,N)
  }
  let C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),S=compile(3,F),H=codeRows(S,caps.cells),N=0n;for(let x=0;x<8;x++)N+=BigInt(V.valid(F,BigInt(x)));
   compare(H.H,H.m,2n*N);let q=primalAcquire(S,{...caps,keyMode:"situated",goal:"witness"});
   ck(q.status===(N?"WITNESS":"EMPTY")&&(!N||originalWitness(S,q.model)),"source witness")
  }
  // Each NAE triple contains a common hub. Once fixed, the residual
  // splits into identical two-coordinate blocks with 3 choices each.
  let family=[];
  for(let k of [2,4,8,16,32,64]){
   let m=3*k+1,H=Array.from({length:k},(_,i)=>Array.from({length:m},(_,j)=>j===i?2:j===k+2*i||j===k+2*i+1||j===m-1?1:0));
   let b=fullSupportPrimal(H,m,{...caps,keyMode:"situated"});ck(b.count===String(2n*3n**BigInt(k)),"hub count");
   let a=fullSupportPrimal(H,m,{...caps,keyMode:"consumer"});ck(a.status==="UNKNOWN"||a.count===b.count,"hub comparison");
   let w=fullSupportPrimal(H,m,{...caps,keyMode:'situated',goal:'witness',binaryKernel:V});ck(w.status==='WITNESS'&&w.situated.binary===1,'hub SCC route');family.push({k,old:{status:a.status,states:a.states,work:a.work},situated:{states:b.states,work:b.work,algebra:b.algebra,...b.situated},witness:{states:w.states,work:w.work,binary:w.situated.binary}})
  }
  // All four signed triples on three active signs: no full-support word.
  // After fixing one sign the original SCC must reject the binary residual.
  let bad=Array.from({length:4},(_,i)=>Array.from({length:7},(_,j)=>j===i?2:j===4?1+(i&1):j===5?1+((i>>1)&1):j===6?1:0));
  let neg=fullSupportPrimal(bad,7,{...caps,keyMode:"situated",goal:"witness",binaryKernel:V});
  ck(neg.status==="EMPTY"&&neg.situated.binary===1,"original SCC negative control");
  let refused=0;for(let k of ["cells","algebra","work"]){let q=fullSupportPrimal(bad,7,{...caps,keyMode:"situated",goal:"witness",binaryKernel:V,[k]:0});ck(q.status==="UNKNOWN","cap "+k);refused++}
  return {cases,points,oldStates,newStates,oldWork,newWork,hits,splits,forced,binary,witnessStates,witnessWork,family,negativeSCC:neg.status,refused,status:"PASS"}
 }

 // Recursive local synthesis on original sparse homogeneous equations.
 // Each complete joint boundary is retained, not merely pair projections.
 // A table is indexed by actual active sign coordinates in sorted order.
 function hyperfabricAcquire(m,rows,caps){
  ck(Number.isSafeInteger(m)&&m>=0&&caps&&["work","cells","width"].every(k=>Number.isSafeInteger(caps[k])&&caps[k]>=0)&&caps.width<=20,"hyperfabric caps");
  const goal=caps.goal??"witness",rowMode=caps.rowMode??"direct";ck((goal==="witness"||goal==="count")&&["direct","chain","tree"].includes(rowMode),"goal/mode");
  const originalM=m,originalRows=rows;let aux=0;
  let work=0,cells=0,bitReserve=0n,peak=0,joins=0,hits=0,initialHits=0,steps=0,serial=0,tableID=0;
  const stop={},pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>caps.work-work)throw stop;work+=k},reserve=k=>{if(k>caps.cells-cells)throw stop;cells+=k};
  const result=(status,extra={})=>({status,work,cells,bitReserve:String(bitReserve),peak,joins,hits,initialHits,steps,goal,rowMode,aux,...extra});
  try{
   pay(1+m+rows.length);
   const domains=Array(m).fill(2);
   if(rowMode!=="direct"){
    let lowered=[];
    for(let row of rows){
     pay(1+row.length);let last=-1;
     for(let [i,a] of row){ck(Number.isSafeInteger(i)&&i>last&&i<originalM&&(a===1||a===2),"original sparse row");last=i}
     if(row.length<=3){lowered.push(row);continue}
     // Each introduced coordinate is the unique prefix sum in F3.
     // 0 is admissible for these auxiliary sums, not original signs.
     const addRow=a=>{pay(1+a.length);lowered.push(a.sort((x,y)=>x[0]-y[0]))};
     if(rowMode==="tree"){
      // Prior syntheses become child coordinates of the next local cell.
      // Use intervals, not expanded Cartesian products or copied slices.
      function tree(lo,hi){
       pay(1);if(hi-lo===1)return row[lo];
       let mid=lo+Math.floor((hi-lo)/2),a=tree(lo,mid),b=tree(mid,hi),v=m++;
       domains.push(3);aux++;addRow([a,b,[v,2]]);return [v,1]
      }
      let mid=Math.floor(row.length/2);addRow([tree(0,mid),tree(mid,row.length)]);
     }else{
      let prev=m++;domains.push(3);aux++;addRow([row[0],row[1],[prev,2]]);
      for(let j=2;j<row.length-2;j++){let next=m++;domains.push(3);aux++;addRow([row[j],[prev,1],[next,2]]);prev=next}
      addRow([row[row.length-2],row[row.length-1],[prev,1]]);
     }
    }
    rows=lowered
   }
   pay(1+m+rows.length);
   const radix=ids=>ids.map(i=>domains[i]),volume=ds=>ds.reduce((a,b)=>a*b,1);
   function digits(k,ds){let a=[];for(let d of ds){pay(1);a.push(k%d);k=Math.floor(k/d)}return a}
   function value(d,b){return b+(d===2?1:0)}
   let adj=Array.from({length:m},()=>new Set()),live=Array(m).fill(true),versions=Array(m).fill(0),factors=new Map(),history=[],heap=[],initial=new Map(),cache=new Map(),total=1n;
   // Reserve schoolbook bit operations separately from item work.
   function mul(a,b){if(goal==="witness")return a&&b?1n:0n;bitReserve+=BigInt(2*m+1)**2n;return a*b}
   function plus(a,b){if(goal==="witness")return a||b?1n:0n;bitReserve+=BigInt(2*m+1);return a+b}
   // Maintain exact pair-incidence multiplicity, rather than recompute
   // the whole hub neighbourhood after every local synthesis.
   const neighbours=Array.from({length:m},()=>new Map());
   function change(scope,delta){
    for(let i of scope)for(let j of scope)if(i!==j){pay(1);let a=neighbours[i],v=(a.get(j)??0)+delta;ck(v>=0,"incidence");if(v)a.set(j,v);else a.delete(j)}
   }
   function insert(scope,table){let id=serial++;factors.set(id,{scope,table});for(let i of scope){pay(1);adj[i].add(id)}change(scope,1)}
   function remove(id){let f=factors.get(id);for(let i of f.scope){pay(1);adj[i].delete(id)}change(f.scope,-1);factors.delete(id)}
   function boundary(i){pay(1+neighbours[i].size);return [i,...neighbours[i].keys()].sort((a,b)=>{pay(1);return a-b})}
   const less=(a,b)=>{pay(1);return a.w<b.w||a.w===b.w&&a.i<b.i};
   function push(q){let j=heap.length;heap.push(q);while(j){let p=(j-1)>>1;if(!less(q,heap[p]))break;heap[j]=heap[p];j=p;heap[j]=q}}
   function pop(){let q=heap[0],v=heap.pop();if(heap.length){let j=0;heap[0]=v;while(2*j+1<heap.length){let k=2*j+1;if(k+1<heap.length&&less(heap[k+1],heap[k]))k++;if(!less(heap[k],v))break;heap[j]=heap[k];j=k;heap[j]=v}}return q}
   function schedule(i){pay(1);if(live[i])push({i,w:neighbours[i].size,version:++versions[i]})}
   function get(table,positions,bits){let k=0,mul=1;for(let p=0;p<positions.length;p++){pay(1);k+=bits[positions[p]]*mul;mul*=table.ds[p]}return table.val[k]}
   for(let row of rows){
    ck(Array.isArray(row),"row");pay(1+row.length);let last=-1;
    for(let [i,a] of row){ck(Number.isSafeInteger(i)&&i>last&&i<m&&(a===1||a===2),"sparse row");last=i}
    if(!row.length)continue;
    // A row and a nonzero scalar multiple are the same relation.
    let a=row[0][1],coeff=row.map(([,v])=>mod(a*v)),ds=radix(row.map(([i])=>i)),key=ds.join("")+"/"+coeff.join("");
    if(coeff.length>caps.width+1||coeff.length>20)throw stop;
    let t=initial.get(key);if(t){initialHits++}else{
     let size=volume(ds);reserve(size);let val=[];
     for(let b=0;b<size;b++){pay(1+coeff.length);let bs=digits(b,ds);val.push(mod(coeff.reduce((s,v,j)=>s+v*value(ds[j],bs[j]),0))===0?1n:0n)}
     t={id:tableID++,val,ds};initial.set(key,t)
    }
    pay(t.val.length);if(t.val.every(v=>v===0n))return result("EMPTY",{count:"0"});
    insert(row.map(([i])=>i),t)
   }
   for(let i=0;i<m;i++)schedule(i);
   while(steps<m){
    pay(1);let q;do{pay(1);ck(heap.length,"live heap");q=pop()}while(!live[q.i]||q.version!==versions[q.i]);
    let i=q.i,U=boundary(i),W=U.filter(j=>j!==i),w=W.length;peak=Math.max(peak,w);
    if(w>caps.width||U.length>20)throw stop;
    let active=[...adj[i]].map(id=>({id,...factors.get(id)})),loc=new Map(U.map((v,j)=>[v,j])),pivot=loc.get(i);
    let pieces=active.map(f=>{pay(1+f.scope.length);let pos=f.scope.map(j=>loc.get(j));return {pos,table:f.table,key:pos.join(",")+":"+f.table.id}});
    pieces.sort((a,b)=>{pay(1+a.key.length+b.key.length);return a.key<b.key?-1:a.key>b.key?1:0});
    let ds=radix(W),key=radix(U).join("")+"/"+pivot+"/"+pieces.map(f=>f.key).join(";");pay(1+key.length);
    let syn=cache.get(key);
    if(syn)hits++;else{
     joins++;let size=volume(ds);reserve(2*size);let val=[],pick=[];
     for(let b=0;b<size;b++){
      pay(1+w);let bits=digits(b,ds),N=0n,chosen=-1;bits.splice(pivot,0,0);
      for(let s=0;s<domains[i];s++){
       let z=1n;bits[pivot]=s;
       for(let f of pieces){pay(1);z=mul(z,get(f.table,f.pos,bits));if(!z)break}
       if(z){if(chosen<0)chosen=s;N=plus(N,z);if(goal==="witness")break}
      }
      val.push(N);pick.push(chosen)
     }
     syn={table:{id:tableID++,val,ds},pick};cache.set(key,syn)
    }
    pay(syn.table.val.length);if(syn.table.val.every(v=>v===0n))return result("EMPTY",{count:"0"});
    pay(1+W.length);history.push({i,W,pick:syn.pick});for(let f of active)remove(f.id);live[i]=false;steps++;
    if(W.length)insert(W,syn.table);else total=mul(total,syn.table.val[0]);
    // Only the joint boundary can have changed its incidence.
    for(let j of W)schedule(j)
   }
   let word=Array(m).fill(-1);
   for(let {i,W,pick} of history.reverse()){
    let b=0,rad=1;for(let j=0;j<W.length;j++){pay(1);let v=W[j],d=domains[v];ck(word[v]>=0,"reopen boundary");b+=(word[v]-(d===2?1:0))*rad;rad*=d}
    ck(pick[b]>=0,"inhabited synthesis");word[i]=value(domains[i],pick[b])
   }
   for(let row of rows){pay(1+row.length);ck(mod(row.reduce((s,[i,a])=>s+a*word[i],0))===0,"original homogeneous replay")}
   for(let row of originalRows){pay(1+row.length);ck(mod(row.reduce((s,[i,a])=>s+a*word[i],0))===0,"original row replay")}
   return result("WITNESS",{...(goal==="count"?{count:String(total)}:{}),word:word.slice(0,originalM)})
  }catch(e){if(e!==stop&&!(e instanceof RangeError))throw e;return result("UNKNOWN",{reason:"resource"})}
 }
 function hyperfabricSource(S,caps){
  ck(S.status==="SYSTEM","original source");
  // Construct sparse homogenized rows directly from literal occurrences.
  let rows=[],sourceWork=1+S.variables+S.rows.length;
  for(let row of S.rows){
   sourceWork+=1+row.terms.length;
   if(sourceWork>caps.work)return {status:"UNKNOWN",reason:"source"};
   let a=row.terms.map(t=>t.slice()),h=mod(-row.target-a.reduce((s,[,v])=>s+v,0));
   if(h)a.push([S.variables,h]);rows.push(a)
  }
  if(sourceWork>caps.work)return {status:"UNKNOWN",reason:"source"};
  let q=hyperfabricAcquire(S.variables+1,rows,{...caps,work:caps.work-sourceWork});
  if(q.work!==undefined)q.work+=sourceWork;
  if(q.status!=="WITNESS")return q;
  // Reserve final source verification and deterministic functional reopening.
  let replay=1+S.variables+S.gates.length*12+S.source.reduce((s,a)=>s+1+a.length,0)+S.rows.reduce((s,a)=>s+1+a.terms.length,0);
  if(replay>caps.work-q.work)return {...q,status:"UNKNOWN",reason:"replay",word:undefined,count:undefined};
  q.work+=replay;
  let x=codeReopen(S,q.word),bits=x.slice(0,S.n);ck(originalWitness(S,bits)&&lift(S,bits).every((v,i)=>v===x[i]),"original hyperfabric witness");
  if(q.goal==="count"){let N=BigInt(q.count);ck(N%2n===0n,"reference multiplicity");q.codeCount=q.count;q.count=String(N/2n)}
  return {...q,model:bits}
 }
 function hyperfabricCampaign(V){
  let caps={work:50000000,cells:2000000,width:12,goal:"count"},cases=0,points=0,counts=0,witnesses=0,work=0,hits=0,peak=0,recursiveCodes=0;
  let seed=369104,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  for(let m=0;m<=8;m++)for(let k=0;k<40;k++){
   let H=Array.from({length:rnd(6)},()=>Array.from({length:m},()=>rnd(3))),N=0n;
   for(let b=0;b<2**m;b++){let y=Array.from({length:m},(_,j)=>1+(b>>j&1));if(H.every(a=>mod(a.reduce((s,v,j)=>s+v*y[j],0))===0))N++;points++}
   let R=H.map(a=>a.flatMap((v,i)=>v?[[i,v]]:[])),q=hyperfabricAcquire(m,R,caps),w=hyperfabricAcquire(m,R,{...caps,goal:"witness"});
   ck(q.status!=="UNKNOWN"&&BigInt(q.count)===N&&w.status===(N?"WITNESS":"EMPTY"),"generic local synthesis");
   for(let rowMode of ["chain","tree"]){
    let t=hyperfabricAcquire(m,R,{...caps,rowMode}),u=hyperfabricAcquire(m,R,{...caps,rowMode,goal:"witness"});
    ck(t.status!=="UNKNOWN"&&BigInt(t.count)===N&&u.status===(N?"WITNESS":"EMPTY"),"mixed radix generic source");
    recursiveCodes++
   }
   cases++;work+=q.work;hits+=q.hits;peak=Math.max(peak,q.peak)
  }
  let C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),S=compile(3,F),N=0n;for(let b=0;b<8;b++)N+=BigInt(V.valid(F,BigInt(b)));
   let q=hyperfabricSource(S,caps),w=hyperfabricSource(S,{...caps,goal:"witness"});
   ck(q.status!=="UNKNOWN"&&BigInt(q.count)===N&&w.status===(N?"WITNESS":"EMPTY"),"original local synthesis "+JSON.stringify({mask,q,w}));
   if(N)ck(originalWitness(S,q.model)&&originalWitness(S,w.model),"original replay");
   counts++;witnesses++;work+=q.work;hits+=q.hits;peak=Math.max(peak,q.peak)
  }
  let family=[];
  for(let k of [2,4,8,16,32,64,128,256]){
   let m=3*k+1,R=Array.from({length:k},(_,i)=>[[i,2],[k+2*i,1],[k+2*i+1,1],[m-1,1]]);
   let q=hyperfabricAcquire(m,R,caps),w=hyperfabricAcquire(m,R,{...caps,goal:"witness"});
   ck(q.status==="WITNESS"&&q.count===String(2n*3n**BigInt(k))&&w.status==="WITNESS","hub synthesis");
   family.push({k,count:{...q,word:undefined},witness:{...w,word:undefined}})
  }
  let wide=[];
  for(let n of [4,8,16,32,64,128,256]){
   let R=[Array.from({length:n},(_,i)=>[i,1])],expected=(2n**BigInt(n)+2n*(-1n)**BigInt(n))/3n;
   let q=hyperfabricAcquire(n,R,{...caps,rowMode:"chain",width:3}),w=hyperfabricAcquire(n,R,{...caps,rowMode:"chain",goal:"witness",width:3}),old=hyperfabricAcquire(n,R,{...caps,width:3});
   ck(q.status==="WITNESS"&&q.count===String(expected)&&w.status==="WITNESS"&&(n===4||old.status==="UNKNOWN"),"wide ternary chain");
   let t=hyperfabricAcquire(n,R,{...caps,rowMode:"tree",width:3}),tw=hyperfabricAcquire(n,R,{...caps,rowMode:"tree",goal:"witness",width:3});ck(t.status==="WITNESS"&&t.count===q.count&&tw.status==="WITNESS","balanced synthesis tree");wide.push({n,count:{...q,word:undefined},witness:{...w,word:undefined},tree:{...t,word:undefined},treeWitness:{...tw,word:undefined},direct:old.status})
  }
  let chained=0;
  for(let mask=0;mask<256;mask++){
   let F=C.filter((_,i)=>mask>>i&1),S=compile(3,F),N=0n;for(let b=0;b<8;b++)N+=BigInt(V.valid(F,BigInt(b)));
   for(let rowMode of ["chain","tree"]){let q=hyperfabricSource(S,{...caps,rowMode});ck(q.status!=="UNKNOWN"&&BigInt(q.count)===N,"recursive original source");chained++}
  }
  const P=[[2,0,2,1,1,2],[2,1,1,2,0,2],[2,2,0,2,1,1],[2,2,1,1,2,0],[2,1,2,0,2,1],[0,1,1,1,1,1]];
  const G=P.map((a,i)=>[...Array.from({length:6},(_,j)=>Number(i===j)),...a]),R=G.map(a=>a.flatMap((v,i)=>v?[[i,v]]:[]));
  let golay={};
  for(let rowMode of ["direct","chain","tree"]){let q=hyperfabricAcquire(12,R,{...caps,rowMode});ck(q.count==="24","actual Golay source");golay[rowMode]={work:q.work,joins:q.joins,peak:q.peak}}
  // Every triple is locally valid, but four contradictory signed triples
  // give no full-support assignment. Width refusal is never negative.
  const bad=Array.from({length:4},(_,i)=>[[i,2],[4,1+(i&1)],[5,1+((i>>1)&1)],[6,1]]);
  for(let rowMode of ["direct","chain","tree"]){let q=hyperfabricAcquire(7,bad,{...caps,rowMode});ck(q.status==="EMPTY","joint contradiction")}
  for(let k of ["cells","width","work"]){let q=hyperfabricAcquire(3,[[[0,1],[1,1],[2,1]]],{...caps,[k]:0});ck(q.status==="UNKNOWN","local admission")}
  return {cases,points,counts,witnesses,work,hits,peak,family,wide,chained,recursiveCodes,golay,status:"PASS"}
 }
 function campaign(K){
  let local=0,localModels=0,formulas=0,pins=0,lifts=0,full=0,fullPoints=0,refusals=0;
  for(let k=0;k<32;k++){let [a,b,z,w,s]=Array.from({length:5},(_,i)=>k>>i&1);let h=mod(a+b-z-2*w)===0&&mod(z+w+s-1)===0;ck(h===(z===(a^b)&&w===a*b&&s===1-z-w),"local unique");local++;localModels+=Number(h)}
  function check(n,F,enumerate){
   let S=compile(n,F);ck(S.status==="SYSTEM","compile");let N=0;
   for(let k=0;k<2**n;k++){let b=Array.from({length:n},(_,i)=>k>>i&1),x=lift(S,b),yes=K.valid(F,BigInt(k));ck(accepts(S,x)===yes,"actual source parity");pins++;N+=Number(yes);lifts+=Number(yes)}
   if(enumerate&&S.variables<=18){let M=0;for(let k=0;k<2**S.variables;k++){let x=Array.from({length:S.variables},(_,i)=>k>>i&1);if(accepts(S,x)){M++;ck(x.every((a,i)=>a===lift(S,x.slice(0,n))[i]),"unique reopen")}fullPoints++}ck(N===M,"parsimonious");full++}
   formulas++;
  }
  let C=Array.from({length:8},(_,i)=>[1,2,3].map((a,j)=>(i>>j&1)?-a:a));for(let i=0;i<256;i++)check(3,C.filter((_,j)=>i>>j&1),false);
  let seed=369100,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  for(let n=0;n<=4;n++)for(let i=0;i<32;i++)check(n,Array.from({length:rnd(4)},()=>Array.from({length:n?rnd(4):0},()=> (rnd(2)?1:-1)*(rnd(n)+1))),true);
  let S=compile(3,[[1,-2,3]]);ck(compile(3,[[1,-2,3]],0).status==="UNKNOWN","source cap");ck(dense(S,0).status==="UNKNOWN","matrix cap");refusals+=2;
  // Exact no-linear-quotient control on the entire three-coordinate motif.
  let support=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let w=0;w<3;w++){let z=mod(a+b-2*w),s=mod(1-z-w);if([a,b,w,z,s].every(x=>x<2))support.push([a,b,w])}
  ck(support.length===4,"27-carrier");let periods=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let w=0;w<3;w++)if(support.every(x=>support.some(y=>y.every((v,i)=>v===mod(x[i]+[a,b,w][i])))))periods++;
  ck(periods===1,"no nonzero period");
  return {local,localModels,formulas,pins,lifts,full,fullPoints,refusals,motif:{ambient:27,support:support.length,periods},status:"PASS"}
 }
 return {compile,lift,accepts,dense,campaign,codeRows,codeLift,codeReopen,codeAcquire,codeCampaign,fullSupportPrimal,primalAcquire,primalCampaign,originalWitness,observerCampaign,witnessCampaign,chartCampaign,situatedCampaign,hyperfabricAcquire,hyperfabricSource,hyperfabricCampaign}
}
if(typeof module!=="undefined"){module.exports=motifs();if(require.main===module){const V=require('./check_pnp_mixed_source_certificate_20261129.js');const G=[[1,0,0,0,0,0,2,0,2,1,1,2],[0,1,0,0,0,0,2,1,1,2,0,2],[0,0,1,0,0,0,2,2,0,2,1,1],[0,0,0,1,0,0,2,2,1,1,2,0],[0,0,0,0,1,0,2,1,2,0,2,1],[0,0,0,0,0,1,0,1,1,1,1,1]];console.log(JSON.stringify({motif:module.exports.campaign(V),code:module.exports.codeCampaign(require('./check_pnp_colour_tension_20261208.js'),V,G),primal:module.exports.primalCampaign(require('./check_pnp_colour_tension_20261208.js'),V,G),observer:module.exports.observerCampaign(require('./check_pnp_colour_tension_20261208.js'),V),witness:module.exports.witnessCampaign(V),charts:module.exports.chartCampaign(V),situated:module.exports.situatedCampaign(V),hyperfabric:module.exports.hyperfabricCampaign(V)},null,2));}}
