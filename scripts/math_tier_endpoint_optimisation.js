"use strict";
// Endpoint-specialized exact integer reference implementation.
// Classical multiset permanent recurrence, matrix-free composition,
// branch-and-bound, LP weak duality and DPLL; Paper9 donor is scoped
// computation, deferred reopening, and paid source-bound reuse.
const K=require("./math_tier_matching_kernels.js");
const Z=0n,O=1n,assert=(p,m)=>{if(!p)throw Error(m)};
const sum=a=>a.reduce((s,v)=>s+v,Z);
const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
const zeros=n=>Array(n).fill(Z);
const all=(n,q,fn,a=[])=>{if(a.length===n){fn(a);return}for(let i=0;i<q;i++)all(n,q,fn,a.concat(i))};
function ledger(){return {discovery:0,applyCost:0,liftCost:0,auditCost:0,failedCost:0,hits:0,states:0,peakEntries:0,retainedKeyChars:0,peakKeyChars:0,retainedWitnessChars:0,peakWitnessChars:0}}
function paid(s){return s.discovery+s.applyCost+s.liftCost+s.auditCost+s.failedCost}
function totalKeys(s,key){s.retainedKeyChars+=key.length;s.peakKeyChars=Math.max(s.peakKeyChars,s.retainedKeyChars)}
// Group exactly identical columns: selecting any of m remaining columns
// gives the same suffix product, with multiplicity m. No hash-only key.
// Det is zero for duplicate columns; independent component sign remains.
function groupedPermanent(a,s){
 const n=a.length,groups=new Map();
 for(let j=0;j<n;j++){let col=a.map(r=>r[j]);s.scan+=n;let key=col.join(",");let g=groups.get(key);if(g)g.count++;else groups.set(key,{col,count:1})}
 const gs=[...groups.values()],counts=gs.map(g=>g.count),memo=new Map();
 function rec(r){if(r===n)return O;let key=counts.join(",");if(memo.has(key))return memo.get(key);s.states++;let v=Z;
   for(let j=0;j<gs.length;j++){s.scan++;let m=counts[j],w=gs[j].col[r];if(!m||w===Z)continue;counts[j]--;let t=rec(r+1);counts[j]++;v=K.charge(s,v+BigInt(m)*w*t);s.mults+=2;s.adds++;s.transitions++}
   memo.set(key,v);return v}
 return {value:rec(0),distinct:gs.length,duplicate:gs.length<n};
}
function matching(a,mode,s,{normalize=true}={}){
 assert(["perm","det","both"].includes(mode)&&a.every(r=>r.length===a.length&&r.every(x=>typeof x==="bigint")),"square integer source");
 let comps=K.support(a,s),f=[],ps=[],ds=[];s.components=comps.length;
 if(comps.some(([r,c])=>r.length!==c.length))return {p:mode==="det"?null:Z,d:mode==="perm"?null:Z,f,orientation:0};
 let orientation=K.invParity(comps.flatMap(x=>x[0]))^K.invParity(comps.flatMap(x=>x[1]));
 for(const [r,c] of comps){
  let b=r.map(i=>c.map(j=>a[i][j]));if(normalize){let [v,fs]=K.prepare(b,s);b=v;f.push(...fs)}
  let keys=new Set(b[0].map((_,j)=>b.map(r=>r[j]).join(",")));s.scan+=b.length*b.length;
  if(mode!=="det"){if(keys.size<b.length)ps.push(groupedPermanent(b,s).value);else{assert(b.length<=24,"ungrouped exponential block exceeds reference cap");let nz=b.reduce((v,r)=>v+r.filter(x=>x!==Z).length,0);s.scan+=b.length*b.length;ps.push(nz*2<b.length**2?K.sparsePermanent(b,s):K.ryser(b,s))}}
  if(mode!=="perm")ds.push(keys.size<b.length?Z:K.bareiss(b,s))
 }
 return {p:mode==="det"?null:K.balancedProduct(ps,s),d:mode==="perm"?null:(orientation?-O:O)*K.balancedProduct(ds,s),f,orientation}
}
function matchingMod(c,m,s){assert(m>O,"positive modulus >1");let mod=x=>(x%m+m)%m,g=O;for(const v of c.f){g=mod(g*mod(v));s.scaleMults++}return [c.p===null?null:mod(g*mod(c.p)),c.d===null?null:mod(g*mod(c.d))]}

// Ordered rectangular factors, including explicitly supplied U,V factors.
// No rank discovery oracle.
function shape(f){assert(f.length&&f[0].length&&f.every(r=>r.length===f[0].length&&r.every(x=>typeof x==="bigint")),"nonempty rectangular integer factor");return [f.length,f[0].length]}
function action(a,v,s){let [m,n]=shape(a);assert(v.length===n,"action shape");s.applyCost+=m*n;s.auditCost+=m*n;return a.map(r=>dot(r,v))}
function matmul(a,b,s){let [m,k]=shape(a),[l,n]=shape(b);assert(k===l,"product shape");s.applyCost+=m*k*n;s.auditCost+=m*k+l*n;return a.map(r=>Array.from({length:n},(_,j)=>sum(r.map((x,i)=>x*b[i][j]))))}
function factoredSource(A,U,V,s){
 let p=matmul(U,V,s),[m,n]=shape(A);assert(p.length===m&&p[0].length===n,"factor source shape");
 for(let i=0;i<m;i++)for(let j=0;j<n;j++){s.auditCost++;assert(p[i][j]===A[i][j],"invalid factor source")}
 return [U,V]
}
function chainPlan(factors,queries,s){
 assert(factors.length&&Number.isSafeInteger(queries)&&queries>=0,"query count");
 let dims=factors.map(shape);s.discovery+=dims.reduce((v,[m,n])=>v+m*n,0);
 for(let i=1;i<dims.length;i++)assert(dims[i-1][1]===dims[i][0],"chain shape");
 // Matrix-chain optimum among dense parenthesizations, versus actions.
 let n=dims.length,dp=Array.from({length:n},()=>Array(n).fill(0)),cut=Array.from({length:n},()=>Array(n).fill(-1));
 for(let len=2;len<=n;len++)for(let i=0;i+len<=n;i++){let j=i+len-1;dp[i][j]=Infinity;for(let k=i;k<j;k++){s.discovery++;let c=dp[i][k]+dp[k+1][j]+dims[i][0]*dims[k][1]*dims[j][1];if(c<dp[i][j]){dp[i][j]=c;cut[i][j]=k}}}
 let deferred=queries*dims.reduce((v,[m,n])=>v+m*n,0),materialized=dp[0][n-1]+queries*dims[0][0]*dims[n-1][1];
 let mode=deferred<=materialized?"action":"materialized",product=null;
 function build(i,j){if(i===j)return factors[i];let k=cut[i][j];return matmul(build(i,k),build(k+1,j),s)}
 if(mode==="materialized")product=build(0,n-1);
 return {mode,deferred,materialized,apply(v){return mode==="materialized"?action(product,v,s):factors.reduceRight((x,f)=>action(f,x,s),v)},reopen(){s.liftCost++;return product??build(0,n-1)}};
}

// Weighted Unique Games. Exact components, spanning forest gauge,
// signed upper bounds, and independently replayable branch certificates.
function components(n,es,vertices,s){
 let adj=Array.from({length:n},()=>[]);for(let e of es){adj[e.u].push(e.v);adj[e.v].push(e.u);s.discovery++}
 let seen=new Set(),out=[];for(let i of vertices){if(seen.has(i))continue;let vs=[],stack=[i];seen.add(i);while(stack.length){let u=stack.pop();vs.push(u);for(let v of adj[u]){s.discovery++;if(!seen.has(v)){seen.add(v);stack.push(v)}}}let set=new Set(vs);out.push({vs,es:es.filter(e=>{s.discovery++;return set.has(e.u)})})}return out
}
const identity=q=>Array.from({length:q},(_,i)=>i),inverse=p=>{let v=[];p.forEach((x,i)=>v[x]=i);return v};
function score(es,a,s){let v=Z;for(let e of es){s.applyCost++;if(e.p[a[e.u]]===a[e.v])v+=e.w}return v}
function gauge(q,n,comp,s){
 let g=Array(n).fill(null),root=comp.vs[0];g[root]=identity(q);let stack=[root];
 while(stack.length){let u=stack.pop();for(let e of comp.es){s.discovery++;let v,p;if(e.u===u){v=e.v;p=e.p}else if(e.v===u){v=e.u;p=inverse(e.p)}else continue;if(g[v])continue;let ip=inverse(p);g[v]=ip.map(x=>g[u][x]);stack.push(v);s.discovery+=q}}
 let transformed=comp.es.map(e=>{let iv=inverse(g[e.u]);s.discovery+=q;return {...e,p:iv.map(x=>g[e.v][e.p[x]])}});
 return {g,es:transformed}
}
function upper(es,a,q,s){let v=Z;for(let e of es){s.applyCost++;let u=a[e.u],w=a[e.v];if(u!==undefined&&w!==undefined){if(e.p[u]===w)v+=e.w}else if(e.w>Z){v+=e.w}}return v}
function uniqueGame(n,q,es,s){
 assert(Number.isInteger(n)&&n>=0&&Number.isInteger(q)&&q>0&&es.every(e=>Number.isInteger(e.u)&&e.u>=0&&e.u<n&&Number.isInteger(e.v)&&e.v>=0&&e.v<n&&typeof e.w==="bigint"&&e.p.length===q&&new Set(e.p).size===q&&e.p.every(i=>Number.isInteger(i)&&i>=0&&i<q)),"game source");
 let result=Array(n).fill(0),certs=[],opt=Z;
 for(const comp of components(n,es,identity(n),s)){
  let {g,es:edges}=gauge(q,n,comp,s),vs=comp.vs.slice().sort((a,b)=>a-b),partial=[],best=null,witness=null;
  function visit(i){s.states++;let bound=upper(edges,partial,q,s);if(best!==null&&bound<=best){s.failedCost++;return {cut:true}}
   if(i===vs.length){best=bound;witness=partial.slice();return {leaf:true}}
   let u=vs[i],children=[];for(let k=0;k<q;k++){partial[u]=k;children.push(visit(i+1))}delete partial[u];return {children}}
  let tree=visit(0);for(let u of vs){result[u]=inverse(g[u])[witness[u]];s.liftCost+=q}
  opt+=best;certs.push({vs,tree,best,g,witness});
 }
 return {value:opt,assignment:result,certs}
}
function verifyGame(n,q,es,r,s){
 try{
 assert(r.assignment.length===n&&r.assignment.every(x=>Number.isInteger(x)&&x>=0&&x<q),"bad assignment");
 let comps=components(n,es,identity(n),s);assert(comps.length===r.certs.length,"component count");let total=Z;
 for(let k=0;k<comps.length;k++){let c=comps[k],p=r.certs[k],vs=c.vs.slice().sort((a,b)=>a-b);assert(vs.join()===p.vs.join(),"component identity");
  for(let u of vs){let g=p.g[u];assert(Array.isArray(g)&&g.length===q&&new Set(g).size===q&&g.every(x=>Number.isInteger(x)&&x>=0&&x<q),"chart")}
  let edges=c.es.map(e=>({...e,p:inverse(p.g[e.u]).map(x=>p.g[e.v][e.p[x]])})),partial=[];
  let original=score(c.es,r.assignment,s);assert(original===p.best,"component witness");
  function replay(i,node){s.auditCost++;assert(node&&typeof node==="object","missing node");let b=upper(edges,partial,q,s);if(node.cut===true){assert(b<=p.best,"unsound upper cut");return}if(i===vs.length){assert(node.leaf===true&&b<=p.best,"leaf upper");return}assert(Array.isArray(node.children)&&node.children.length===q,"coverage");for(let x=0;x<q;x++){partial[vs[i]]=x;replay(i+1,node.children[x])}delete partial[vs[i]]}
  replay(0,p.tree);total+=p.best
 }return total===r.value&&score(es,r.assignment,s)===r.value;
 }catch(e){s.failedCost++;return false}
}

// LP retained slack geometry. Source is integer LP; candidate values are
// integer points (not a general LP optimizer). All accepted brackets are
// exact bounds on the original real/rational LP by weak duality.
function lpStart(A,b,c,x,y,s){
 assert(A.length===b.length&&A.every(r=>r.length===c.length)&&x.length===c.length&&y.length===b.length,"LP shape");
 s.discovery+=b.length*c.length;let sl=b.map((z,i)=>z-dot(A[i],x)),sr=c.map((z,j)=>sum(A.map((r,i)=>r[j]*y[i]))-z);s.applyCost+=2*b.length*c.length;
 return {A,b,c,x:x.slice(),y:y.slice(),sl,sr,lo:dot(c,x),hi:dot(b,y)}
}
function lpUpdate(p,side,i,delta,s){
 let q={...p,x:p.x.slice(),y:p.y.slice(),sl:p.sl.slice(),sr:p.sr.slice()};assert(typeof delta==="bigint","delta");
 if(side==="x"){assert(i>=0&&i<q.x.length,"coordinate");q.x[i]+=delta;q.lo+=p.c[i]*delta;for(let k=0;k<q.sl.length;k++){q.sl[k]-=p.A[k][i]*delta;s.applyCost++}}
 else{assert(side==="y"&&i>=0&&i<q.y.length,"coordinate");q.y[i]+=delta;q.hi+=p.b[i]*delta;for(let k=0;k<q.sr.length;k++){q.sr[k]+=p.A[i][k]*delta;s.applyCost++}}
 return q
}
function lpCheck(p,tol,s,independent=false){
 assert(tol>=Z,"negative tolerance");if(independent){let q=lpStart(p.A,p.b,p.c,p.x,p.y,s);s.auditCost+=p.x.length+p.y.length;if(q.lo!==p.lo||q.hi!==p.hi||q.sl.join()!==p.sl.join()||q.sr.join()!==p.sr.join()){s.failedCost++;return {status:"invalid-ledger"}}}
 for(let v of [...p.x,...p.y,...p.sl,...p.sr]){s.auditCost++;if(v<Z){s.failedCost++;return {status:"infeasible-candidate"}}}
 let gap=p.hi-p.lo;assert(gap>=Z,"inconsistent feasible gap");return {status:gap<=tol?"admitted":"refine",lo:p.lo,hi:p.hi,gap}
}
function lpRefine(p,tol,maxRounds,s){
 let rounds=0;for(;rounds<maxRounds;rounds++){let check=lpCheck(p,tol,s);if(check.status!=="refine")break;let next=p,best=check.gap;
 for(let side of ["x","y"])for(let i=0;i<p[side].length;i++)for(let delta of [-O,O]){let q=lpUpdate(p,side,i,delta,s),r=lpCheck(q,tol,s);if((r.status==="admitted"||r.status==="refine")&&r.gap<best){next=q;best=r.gap}else s.failedCost++}
 if(next===p)break;p=next
 }return {point:p,rounds,...lpCheck(p,tol,s,true)}
}

// SAT residual fibres. Exact canonical residual CNF, unit propagation,
// component contraction and source assignment lift. Cache only exact
// residual decision/witness (not a clock theorem). Signed literals are
// nonzero BigInts. All normalization/key building and rejected branches
// charged as declared work units; not actual machine-clock/bit complexity.
function canon(clauses,s){
 let out=new Map();for(let c of clauses){let set=new Set();for(let x of c){assert(typeof x==="bigint"&&x!==Z,"literal");s.discovery++;set.add(x)}
 if([...set].some(x=>set.has(-x)))continue;
 let lits=[...set].sort((a,b)=>a<b?-1:a>b?1:0),k=lits.join(",");s.discovery+=k.length;out.set(k,lits)}
 return [...out.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(x=>x[1])
}
function variable(l){return l<Z?-l:l}
function simplify(cs,l,s){let out=[];for(let c of cs){let next=[],hit=false;for(let x of c){s.applyCost++;if(x===l)hit=true;else if(x!==-l)next.push(x)}if(!hit)out.push(next)}return canon(out,s)}
function splitCNF(cs,s){
 let by=new Map();cs.forEach((c,i)=>{for(let l of c){let v=variable(l);if(!by.has(v))by.set(v,[]);by.get(v).push(i);s.discovery++}});
 let seen=new Set(),out=[];for(let i=0;i<cs.length;i++){if(seen.has(i))continue;let stack=[i],part=[];seen.add(i);while(stack.length){let j=stack.pop();part.push(cs[j]);for(let l of cs[j])for(let k of by.get(variable(l))){s.discovery++;if(!seen.has(k)){seen.add(k);stack.push(k)}}}out.push(part)}return out
}
function satEngine(s,{maxEntries=4096,maxKeyChars=1000000,maxWitnessChars=1000000}={}){
 const memo=new Map();
 function store(key,value){let payload=value===null?1:value.reduce((z,v)=>z+v.toString().length+1,0);s.discovery+=payload;if(memo.size>=maxEntries||s.retainedKeyChars+key.length>maxKeyChars||s.retainedWitnessChars+payload>maxWitnessChars){s.failedCost++;return}memo.set(key,value);totalKeys(s,key);s.retainedWitnessChars+=payload;s.peakWitnessChars=Math.max(s.peakWitnessChars,s.retainedWitnessChars);s.peakEntries=Math.max(s.peakEntries,memo.size)}
 function rec(cs){let forced=[];while(true){if(!cs.length)return forced;if(cs.some(c=>!c.length))return null;let unit=cs.find(c=>c.length===1);s.discovery+=cs.length;if(!unit)break;forced.push(unit[0]);cs=simplify(cs,unit[0],s)}
 let key=cs.map(c=>c.join(",")).join(";");s.discovery+=key.length;if(memo.has(key)){s.hits++;let r=memo.get(key);s.liftCost+=r?.length??0;return r===null?null:forced.concat(r)}
 s.states++;let parts=splitCNF(cs,s),answer=null;if(parts.length>1){answer=[];for(let p of parts){let r=rec(canon(p,s));if(r===null){answer=null;break}answer.push(...r)}}
 else{let l=cs[0][0];for(let x of [l,-l]){let r=rec(simplify(cs,x,s));if(r!==null){answer=[x,...r];break}s.failedCost++}}
 store(key,answer);return answer===null?null:forced.concat(answer)}
 return {solve(source){let w=rec(canon(source,s));if(w===null)return null;let a=new Map();for(let l of w){let v=variable(l),b=l>Z;assert(!a.has(v)||a.get(v)===b,"inconsistent lift");a.set(v,b);s.liftCost++}for(let c of source){let hit=false;for(let l of c){s.auditCost++;if((a.get(variable(l))??false)===(l>Z))hit=true}assert(hit,"source witness failed")}return a},cacheSize:()=>memo.size}
}
module.exports={K,ledger,paid,groupedPermanent,matching,matchingMod,action,matmul,factoredSource,chainPlan,uniqueGame,verifyGame,lpStart,lpUpdate,lpCheck,lpRefine,satEngine,all};
