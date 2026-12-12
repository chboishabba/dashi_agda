'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Exact relative Gram consequence and original CNF weld.
function relativeGramAcquire(n,input,caps,P,K,deps=null){
 const mod=x=>(x%3+3)%3,stop={},ck=(b,m)=>{if(!b)throw Error(m)},limit=caps.work??3e7,mem=caps.cells??5e6;
 ck([n,limit,mem].every(Number.isSafeInteger)&&n>=0&&Number.isSafeInteger(n*n)&&limit>=0&&mem>=0,"limits");
 let work=0,cells=0,rounds=0,merges=0,columns=0,rank=0,gramRank=0,gramFree=0,closureCalls=0;
 const pay=k=>{if(!Number.isSafeInteger(k)||k<0||k>limit-work)throw stop;work+=k},reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw stop;cells+=k};
 const done=(status,extra={})=>({status,work,cells,rounds,merges,columns,rank,gramRank,gramFree,closureCalls,...extra});
 try{
  function put(A,i,b){pay(1);let a=mod((A.get(i)??0)+b);if(a){if(!A.has(i))reserve(1);A.set(i,a)}else A.delete(i)}
  function echelon(d){const R=new Map();
   function reduce(A,b){for(const [j,row] of [...R].sort((a,b)=>{pay(1);return a[0]-b[0]})){pay(1);let a=A.get(j)??0;if(a){for(const [i,c] of row.A)put(A,i,-a*c);b=mod(b-a*row.b)}}return b}
   function insert(A,b){b=reduce(A,b);if(!A.size)return !b;
    let j=Infinity;for(let i of A.keys()){pay(1);j=Math.min(i,j)}let a=A.get(j);for(const [i,c] of A){pay(1);A.set(i,mod(a*c))}R.set(j,{A,b:mod(a*b)});reserve(1);return true}
   function section(fill=0){reserve(d);let x=Array.from({length:d},(_,i)=>{pay(1);return typeof fill==='function'?fill(i):fill});for(const [j,row] of [...R].sort((a,b)=>{pay(1);return b[0]-a[0]})){let b=row.b;for(const [i,c] of row.A){pay(1);if(i!==j)b=mod(b-c*x[i])}x[j]=b}return x}
   return {R,reduce,insert,section}
  }
  let d=n,rows=[],owner=Array.from({length:n},(_,i)=>[i,1]);reserve(2*n);pay(1+n+input.length);
  for(const row of input){const A=new Map();for(const [i,a] of row){ck(Number.isInteger(i)&&i>=0&&i<n&&Number.isSafeInteger(a),"row");put(A,i,mod(a))}rows.push([...A].sort((a,b)=>a[0]-b[0]));reserve(A.size)}
  function finish(x,route){let y=owner.map(([i,a])=>{pay(1);return mod(a*x[i])});reserve(n);ck(y.every(a=>a!==0),"support");for(const row of input){let z=0;for(const [i,a] of row){pay(1);z=mod(z+mod(a)*y[i])}ck(z===0,"original row replay")}return done("WITNESS",{word:y,route})}
  while(true){rounds++;
   const E=echelon(d);for(const row of rows){reserve(row.length);E.insert(new Map(row),0)}
   rank=E.R.size;
   const forms=Array(d),free=[];reserve(d);for(let i=0;i<d;i++){pay(1);if(!E.R.has(i)){forms[i]=new Map([[free.length,1]]);reserve(1);free.push(i)}}
   const k=free.length;
   for(let i=d-1;i>=0;i--){pay(1);if(forms[i])continue;let A=new Map();for(let [j,b] of E.R.get(i).A){pay(1);if(j!==i)for(let [v,c] of forms[j])put(A,v,-b*c)}forms[i]=A}
   if(d===0)return finish([],"empty");
   if(forms.some(A=>!A.size))return done("EMPTY",{reason:"zero coordinate"});
   // Symmetric Gram variables indexed by unordered pair of free coordinates.
   function pair(A,B){let z=new Map();for(const [i,a] of A)for(const [j,b] of B){pay(1);put(z,Math.min(i,j)*k+Math.max(i,j),a*b)}return z}
   const G=echelon(k*k);
   for(const A of forms)if(!G.insert(pair(A,A),1))return done("EMPTY",{reason:"inconsistent diagonal lift"});
   gramRank=G.R.size;let g;
   function evalPair(A,B){let z=0;for(let [i,a] of A)for(let [j,b] of B){pay(1);z=mod(z+a*b*g[Math.min(i,j)*k+Math.max(i,j)])}return z}
   // No rank-one assumption: any complete nonzero column of this matrix
   // satisfies the original Hx=0. Replay original rows before acceptance.
   for(const fill of [0,1,2,i=>((i%k+Math.floor(i/k))%2?2:1)]){g=G.section(fill);for(let j=0;j<d;j++){columns++;let x=[];for(let i=0;i<d;i++){pay(1);let a=evalPair(forms[i],forms[j]);if(!a)break;x.push(a)}if(x.length===d)return finish(x,"gram-column")}}
   // A fixed off-diagonal entry is a necessary relative sign, not a
   // free Gram approximation. If forced zero, no full-support witness.
   const par=Array.from({length:d},(_,i)=>i),sign=Array(d).fill(1);reserve(2*d);
   function find(i){let a=1;while(par[i]!==i){pay(1);a=mod(a*sign[i]);i=par[i]}return [i,a]}
   let joined=0;
   for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){pay(1);let A=pair(forms[i],forms[j]),b=G.reduce(A,0);if(A.size)continue;const v=mod(-b);if(!v)return done("EMPTY",{reason:"forced zero relative sign"});
    const [u,a]=find(i),[w,c]=find(j);if(u===w){if(mod(a*c)!==v)return done("EMPTY",{reason:"relative cycle"});continue}par[w]=u;sign[w]=mod(v*a*c);joined++}
   if(!joined){
    // Exact rank-one closure in the affine Gram chart. Only the actual
    // upper triangular entries are variables, not unused lower entries.
    const max=caps.gramClosure??0,keys=[],freeG=[];
    ck(Number.isSafeInteger(max)&&max>=0&&max<=12,"Gram closure cap");
    for(let i=0;i<k;i++)for(let j=i;j<k;j++){pay(1);const key=i*k+j;keys.push(key);if(!G.R.has(key))freeG.push(key)}
    gramFree=freeG.length;
    if(deps&&gramFree<=max){
     closureCalls++;
     const t=gramFree,formsG=new Map();reserve(keys.length*(t+2));
     for(let i=0;i<t;i++){let v=Array(t+1).fill(0);v[i+1]=1;formsG.set(freeG[i],v)}
     for(let h=keys.length-1;h>=0;h--){const j=keys[h];pay(1);if(formsG.has(j))continue;const v=Array(t+1).fill(0),row=G.R.get(j);v[0]=row.b;
      for(const [z,a] of row.A){if(z===j)continue;const w=formsG.get(z);ck(!!w,"Gram chart order");for(let i=0;i<=t;i++){pay(1);v[i]=mod(v[i]-a*w[i])}}formsG.set(j,v)}
     const polys=[];
     // Y00=1 because coordinate 0 is an actual free sign coordinate.
     // Yij = Yi0 Y0j makes Y the outer product of its first column.
     for(let i=1;i<k;i++)for(let j=i;j<k;j++){pay(1);const u=formsG.get(i),v=formsG.get(j),w=formsG.get(i*k+j),l=[],q=[];
      let c=mod(w[0]-u[0]*v[0]);for(let a=0;a<t;a++){pay(1);const b=mod(w[a+1]-u[0]*v[a+1]-u[a+1]*v[0]);if(b)l.push([a,b]);
       for(let b=a;b<t;b++){pay(1);const z=mod(-u[a+1]*v[b+1]-(a===b?0:u[b+1]*v[a+1]));if(z)q.push([a,b,z])}}
      reserve(1+2*l.length+3*q.length);if(c||l.length||q.length)polys.push({c,l,q})
     }
     const a=deps.R.rowSpanAcquire(t,polys,{...caps,directions:[],work:limit-work,cells:mem-cells},P,K,deps.Q);
     pay(a.work);reserve(a.cells);
     if(a.status==="EMPTY")return done("EMPTY",{reason:"exact Gram rank-one closure",route:"gram-rank-one"});
     if(a.status==="WITNESS"){const y=Array.from({length:k},(_,i)=>{const f=formsG.get(i);let v=f[0];for(let j=0;j<t;j++){pay(1);v=mod(v+f[j+1]*mod(a.word[j]))}return v});
      // Verify actual original rows, not just matrix feasibility.
      const x=forms.map(A=>{let v=0;for(const [i,b] of A){pay(1);v=mod(v+b*y[i])}return v});return finish(x,"gram-rank-one")}
    }
    if(caps.delegate===false)return done("UNKNOWN",{reason:"unresolved relative Gram"});
    const q=P.projectiveAcquire(d,rows,{...caps,work:limit-work,cells:mem-cells,width:caps.width??8,goal:"witness"},K.hyperfabricAcquire);
    pay(q.work);reserve(q.cells);if(q.status==="WITNESS")return finish(q.word,"signed-residual");
    return done(q.status,{reason:"signed residual"})
   }
   const ids=new Map(),map=[];for(let i=0;i<d;i++){pay(1);let [u,a]=find(i);if(!ids.has(u))ids.set(u,ids.size);map.push([ids.get(u),a])}reserve(2*d);
   owner=owner.map(([i,a])=>{pay(1);return [map[i][0],mod(a*map[i][1])]});
   rows=rows.map(row=>{let A=new Map();for(let [i,a] of row)put(A,map[i][0],mod(a*map[i][1]));return [...A].sort((a,b)=>a[0]-b[0])}).filter(row=>row.length);
   ck(ids.size===d-joined,"strict descent");d=ids.size;merges+=joined;
  }
 }catch(e){if(e!==stop)throw e;return done("UNKNOWN",{reason:"budget"})}
}

function cnfAcquire(n,F,caps,P,K,Q,R){
 const limit=caps.work??3e7,mem=caps.cells??5e6,mod=x=>(x%3+3)%3;let S=K.compile(n,F,limit);
 if(S.status!=="SYSTEM")return {status:"UNKNOWN",work:S.work,cells:0,reason:"compile"};
 let rows=[],work=S.work,cells=0;for(const r of S.rows){let h=mod(-r.target-r.terms.reduce((s,[,a])=>s+a,0));let a=r.terms.map(x=>x.slice());if(h)a.push([S.variables,h]);work+=1+a.length;cells+=1+2*a.length;rows.push(a)}
 if(work>limit||cells>mem)return {status:"UNKNOWN",work:Math.min(work,limit),cells:Math.min(cells,mem),reason:"inventory"};
 let q=relativeGramAcquire(S.variables+1,rows,{...caps,work:limit-work,cells:mem-cells,delegate:false},P,K,{Q,R});work+=q.work;cells+=q.cells;
 let stats=q,route=q.route??"gram-negative";
 if(q.status==="UNKNOWN"&&caps.quadratic!==false){
  const m=S.variables+1,inventory=rows.map(l=>({c:0,l,q:[]}));for(let i=0;i<m;i++)inventory.push({c:-1,l:[],q:[[i,i,1]]});
  const cost=m+rows.reduce((s,r)=>s+1+r.length,0);if(cost>limit-work||cost*3>mem-cells)return {status:"UNKNOWN",work,cells,reason:"quadratic inventory",gram:stats};
  work+=cost;cells+=3*cost;
  q=R.rowSpanAcquire(m,inventory,{...caps,work:limit-work,cells:mem-cells},P,K,Q);work+=q.work;cells+=q.cells;route="quadratic";
 }
 if(q.status==="UNKNOWN"&&caps.finalSigned===true){
  const a=K.hyperfabricSource(S,{...caps,work:limit-work,cells:mem-cells,goal:"witness"});work+=a.work??0;cells+=a.cells??0;
  if(a.status==="WITNESS")q={...a,word:a.word};else q=a;
  route="original-signed-fallback";
 }
 if(q.status!=="WITNESS")return {status:q.status,work,cells,route,gram:stats,reason:q.reason};
 const replay=1+S.variables+S.gates.length*12+F.reduce((a,b)=>a+1+b.length,0)+S.rows.reduce((s,r)=>s+1+r.terms.length,0);
 if(replay>limit-work||S.variables>mem-cells)return {status:"UNKNOWN",work,cells,reason:"replay",gram:stats};
 work+=replay;cells+=S.variables;let x=K.codeReopen(S,q.word.map(mod)),bits=x.slice(0,n);
 if(!K.originalWitness(S,bits)||!K.lift(S,bits).every((a,i)=>a===x[i]))throw Error("literal replay");
 return {status:"WITNESS",work,cells,route,gram:stats,model:bits}
}

function campaign(P,K,Q,R){
 const ck=(b,m)=>{if(!b)throw Error(m)},caps={work:3e7,cells:5e6,width:8,coarse:4};
 let seed=369117,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 let systems=0,points=0,yes=0,no=0,unknown=0,merges=0,gramColumn=0;
 for(let n=1;n<=7;n++)for(let t=0;t<50;t++){let rows=Array.from({length:rnd(6)},()=>Array.from({length:n},(_,i)=>[i,rnd(3)]).filter(x=>x[1]));
  let want=false;for(let j=0;j<2**n;j++){let x=Array.from({length:n},(_,i)=>1+(j>>i&1));points++;if(rows.every(r=>r.reduce((a,[i,b])=>a+b*x[i],0)%3===0))want=true}
  let a=relativeGramAcquire(n,rows,{...caps,delegate:false},P,K);if(a.status==="UNKNOWN")unknown++;else{ck(a.status===(want?"WITNESS":"EMPTY"),"gram oracle");if(want)yes++;else no++}merges+=a.merges;if(a.route==="gram-column")gramColumn++;systems++
 }
 let cnfs=0,cnfPoints=0,cnfRoutes={},gramOnly=0,oldRefused=0,improved=0,refused=0,equalCapRefused=0,equalCapImproved=0;
 const C=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>i>>j&1?-v:v));
 for(let mask=0;mask<256;mask++){let F=C.filter((_,i)=>mask>>i&1),S=K.compile(3,F),want=false;for(let j=0;j<8;j++){cnfPoints++;if(K.originalWitness(S,[j&1,j>>1&1,j>>2&1]))want=true}
  const a=cnfAcquire(3,F,caps,P,K,Q,R);if(a.status==="UNKNOWN")refused++;else ck(a.status===(want?"WITNESS":"EMPTY"),"literal CNF");cnfRoutes[a.route]=(cnfRoutes[a.route]??0)+1;if(a.gram.status!=="UNKNOWN")gramOnly++;
  const old=K.hyperfabricSource(S,{...caps,width:0,goal:"witness"});if(old.status==="UNKNOWN"){oldRefused++;if(a.status!=="UNKNOWN")improved++}const same=K.hyperfabricSource(S,{...caps,goal:"witness"});if(same.status==="UNKNOWN"){equalCapRefused++;if(a.status!=="UNKNOWN")equalCapImproved++}cnfs++;
 }
 const zero=relativeGramAcquire(1,[],{...caps,work:0},P,K);ck(zero.status==="UNKNOWN","budget");
 return {systems,points,yes,no,unknown,merges,gramColumn,cnfs,cnfPoints,cnfRoutes,gramOnly,oldRefused,improved,refused,equalCapRefused,equalCapImproved}
}
function cohort(P,K,Q,R,G,A,M,H,T,finalSigned=false){
 const ck=(b,m)=>{if(!b)throw Error(m)},calls=[],stats={cases:0,positive:0,negative:0,unknown:0,gram:0,quadratic:0,points:0,work:0,previousWitness:0,previousEmpty:0,previousUnknown:0,capMatchWitness:0,capMatchEmpty:0,capMatchUnknown:0,rankOneRefused:0,fallback:0,maxVariables:0};
 const wrapped={...M,affineFlatSolve(n,F,limit,...args){
  const q=M.affineFlatSolve(n,F,limit,...args);
  let yes=false;for(let t=0;t<2**n;t++){stats.points++;if(F.every(c=>c.some(l=>Boolean(t>>Math.abs(l)-1&1)===(l>0))))yes=true}
  const caps={work:limit,cells:5e6,width:8,coarse:4,gramClosure:3,finalSigned},a=G.cnfAcquire(n,F,caps,P,K,Q,R);
  stats.cases++;stats.work+=a.work;stats.maxVariables=Math.max(stats.maxVariables,n);stats["previous"+(q.status==="WITNESS"?"Witness":q.status==="EMPTY"?"Empty":"Unknown")]++;
  if(a.status==="WITNESS"){ck(yes&&F.every(c=>c.some(l=>a.model[Math.abs(l)-1]===Number(l>0))),"cohort replay");stats.positive++}
  else if(a.status==="EMPTY"){ck(!yes,"cohort negative");stats.negative++}else stats.unknown++;
  if(a.status!=="UNKNOWN")stats[a.route==="quadratic"?"quadratic":a.route==="original-signed-fallback"?"fallback":"gram"]++;
  const S=K.compile(n,F,limit);if(S.status==="SYSTEM"){const b=K.hyperfabricSource(S,{...caps,work:Math.max(0,limit-S.work),goal:"witness"});stats["capMatch"+(b.status==="WITNESS"?"Witness":b.status==="EMPTY"?"Empty":"Unknown")]++}
  calls.push({n,clauses:F.length,expected:yes?"WITNESS":"EMPTY",status:a.status,route:a.route,work:a.work,reason:a.reason});
  return q
 }};
 const wrap={...A,paletteAcquire(n,F,caps,M0,O){const a=A.paletteAcquire(n,F,caps,M0,O);if(caps.secondAnchor!==false&&a.status==="UNKNOWN")A.paletteAcquire(n,F,{...caps,affineResidual:true},wrapped,O);return a}};
 const base=T.campaign(wrap,M,H);
 return {stats,base,calls}
}
function obstructionCampaign(P,K,Q,R,G){
 const ck=(b,m)=>{if(!b)throw Error(m)},caps={work:3e7,cells:5e6,width:8,coarse:4,delegate:false};
 const forms=[[1,0,2,0,1],[1,2,0,2,1],[1,2,2,2,2],[0,1,2,2,1],[1,1,2,0,2],[1,0,1,2,1],[1,2,1,0,0]];
 function source(L){return L.map((v,i)=>[...v.flatMap((a,j)=>a?[[j,a]]:[]),[5+i,2]])}
 const rows=source(forms),n=5+forms.length;
 let want=false;for(let t=0;t<32;t++){let x=Array.from({length:5},(_,j)=>1+(t>>j&1));if(forms.every(v=>v.reduce((s,a,j)=>s+a*x[j],0)%3!==0))want=true}
 ck(!want,"obstruction actual");
 const a=G.relativeGramAcquire(n,rows,caps,P,K),b=G.relativeGramAcquire(n,rows,{...caps,gramClosure:3},P,K,{Q,R});
 ck(a.status==="UNKNOWN"&&b.status==="EMPTY"&&b.route==="gram-rank-one"&&b.gramFree===3,"exact closure "+JSON.stringify({a,b}));
 const positive=[[1,0,2,2,1],[1,2,0,2,0],[0,2,2,2,2],[2,1,0,2,1],[1,1,1,2,1]],positiveRows=source(positive);
 const old=G.relativeGramAcquire(5+positive.length,positiveRows,{...caps,coarse:6},P,K);
 const reopened=G.relativeGramAcquire(5+positive.length,positiveRows,{...caps,coarse:6,gramClosure:6},P,K,{Q,R});
 ck(old.status==="UNKNOWN"&&reopened.status==="WITNESS"&&reopened.route==="gram-rank-one","positive rank-one");
 return {variables:n,kernel:5,gramFree:3,original:a,closed:b,positive:{old,reopened}}
}
module.exports={relativeGramAcquire,cnfAcquire,campaign,cohort,obstructionCampaign};
if(require.main===module){const names=["./check_pnp_projective_column_witness_20261208.js","./check_pnp_f3_functional_motif_20261208.js","./check_pnp_simultaneous_quadratic_fibre_20261208.js","./check_pnp_quadratic_row_span_20261208.js","./check_pnp_palette_language_20261208.js","./check_pnp_mixed_source_certificate_20261129.js","./pnp_renamable_horn_20261208.js","./check_pnp_second_anchor_20261208.js"];const [P,K,Q,R,A,M,H,T]=names.map(n=>require(n));console.log(JSON.stringify({baseline:campaign(P,K,Q,R),obstruction:obstructionCampaign(P,K,Q,R,module.exports),cohort:cohort(P,K,Q,R,module.exports,A,M,H,T,true)},null,2));}
