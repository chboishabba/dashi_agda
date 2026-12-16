// Original whole-cycle activation with two-boundary colour matching.
// Donors: Dialectic27ThreeColourPantsSeamExact, PNPF3CollectiveNormalExact,
// TSFVOriginalHiddenHistoryFiltrationWeldExact, reverse unit flow aa985237.
// Classical bipartite matching/Hall and Gaussian elimination over F3.
// Optional scoped witness receiver. No global EMPTY authority.
"use strict";
const D=require("./check_pnp_joint_matching_dual_20261212.js");
const ck=(v,m)=>{if(!v)throw Error(m)},mod=x=>(x%3+3)%3;

// Signed Hall master: literals 2*i+b mean x_i=b. Original slot
// identities are retained. Classical 2-SAT SCC and sequential AMO;
// see Aspvall-Plass-Tarjan (1979), Sinz (2005).
function binaryModel(n,clauses,pay){
 let N=2*n,g=Array.from({length:N},()=>[]),r=Array.from({length:N},()=>[]);pay(2*N);
 function edge(a,b){pay();g[a].push(b);r[b].push(a)}
 for(const c of clauses){pay();if(!c.length)return null;let a=c[0],b=c[c.length-1];edge(a^1,b);edge(b^1,a)}
 let seen=new Uint8Array(N),order=[];pay(N);
 for(let i=0;i<N;i++){pay();if(seen[i])continue;let stack=[[i,0]];seen[i]=1;
  while(stack.length){pay();let h=stack[stack.length-1],v=h[0];if(h[1]===g[v].length){order.push(v);stack.pop();continue}let u=g[v][h[1]++];if(!seen[u]){seen[u]=1;stack.push([u,0])}}
 }
 let comp=Array(N).fill(-1),id=0;pay(N);
 for(let j=N-1;j>=0;j--){pay();let v=order[j];if(comp[v]>=0)continue;let Q=[v];comp[v]=id;
  for(let h=0;h<Q.length;h++)for(const u of r[Q[h]]){pay();if(comp[u]<0){comp[u]=id;Q.push(u)}}id++;
 }
 let bits=[];for(let i=0;i<n;i++){pay();if(comp[2*i]===comp[2*i+1])return null;bits.push(Number(comp[2*i+1]>comp[2*i]))}
 for(const c of clauses){pay();ck(c.some(l=>bits[l>>1]===(l&1)),"binary replay")}
 return bits
}
function collisionModel(k,T,r,same,alt,region,n,pay,stats){
 let groups=Array.from({length:k},()=>[]),clauses=[],vars=n;pay(k);
 for(let a=0;a<k;a++){pay();let c=T[same[a][0]][r],i=region[a];
  if(i<0||c===T[alt[a][0]][r])groups[c].push(-1);
  else{groups[c].push(2*i);groups[T[alt[a][0]][r]].push(2*i+1)}
 }
 for(const G of groups){let fixed=0,L=[];for(const l of G){pay();if(l<0)fixed++;else L.push(l)}
  if(fixed>1)return null;
  if(fixed){for(const l of L){pay();clauses.push([l^1])}continue}
  let prev=-1;for(let j=0;j<L.length;j++){pay();let l=L[j];if(prev>=0)clauses.push([l^1,prev^1]);
   if(j+1<L.length){let s=2*vars+1;vars++;clauses.push([l^1,s]);if(prev>=0)clauses.push([prev^1,s]);prev=s}
  }
 }
 stats.collisionClauses=clauses.length;let z=binaryModel(vars,clauses,pay);return z&&z.slice(0,n)
}
// For a Hall colour set C, count slots whose ENTIRE mode neighbourhood
// is contained in C. The count is affine in shared mode bits.
function signedHall(k,T,r,same,alt,region,n,C,pay){
 let base=0,lo=Array(n).fill(0),hi=Array(n).fill(0);pay(2*n);
 function inside(A){for(const j of A){pay();if(!C.has(T[j][r]))return 0}return 1}
 for(let a=0;a<k;a++){pay();let l=inside(same[a]),i=region[a];if(i<0)base+=l;else{lo[i]+=l;hi[i]+=inside(alt[a])}}
 let terms=[];for(let i=0;i<n;i++){pay();base+=Math.min(lo[i],hi[i]);if(lo[i]!==hi[i])terms.push([2*i+Number(hi[i]>lo[i]),Math.abs(hi[i]-lo[i])])}
 return {cap:C.size-base,terms}
}

// Singleton and complementary Hall cuts directly from original incidence.
// possible_c>=1 and forced_c<=1. Each mode-neighbourhood is deduplicated,
// not each original alternative: slot identity is the unit payment.
function incidenceHall(k,T,r,same,alt,region,n,pay){
 let forced=Array.from({length:k},()=>({base:0,d:new Map()})),possible=Array.from({length:k},()=>({base:0,d:new Map()}));pay(2*k);
 function post(row,i,b){pay();if(i<0||b===0)row.base++;if(i>=0)row.d.set(i,(row.d.get(i)||0)+(b?1:-1))}
 for(let a=0;a<k;a++){let i=region[a];for(let b=0;b<=(i<0?0:1);b++){
  let C=new Set();for(const j of b?alt[a]:same[a]){pay();C.add(T[j][r])}
  for(const c of C){pay();post(possible[c],i,b)}
  if(C.size===1)post(forced[C.values().next().value],i,b)
 }}
 function compile(row,sign,bound){let cap=bound-sign*row.base,terms=[];for(const [i,z] of row.d){pay();let d=sign*z;if(d>0)terms.push([2*i+1,d]);else if(d<0){terms.push([2*i,-d]);cap-=d}}return {cap,terms}}
 let cuts=[],rows=[];for(let c=0;c<k;c++){pay();let a=compile(forced[c],1,1),b=compile(possible[c],-1,-1);if(a.terms.length||a.cap<0)cuts.push(a);if(b.terms.length||b.cap<0)cuts.push(b);
  let F=forced[c],P=possible[c],eq=F.base===P.base;for(const [i,v] of F.d){pay();if(v!==(P.d.get(i)||0))eq=false}for(const [i,v] of P.d){pay();if(v!==(F.d.get(i)||0))eq=false}
  if(eq)rows.push(F)
 }
 return {cuts,rows}
}


// Exact rows survive even when OTHER colours have parallel choices.
// F3 elimination is only an observer; Boolean and original matching
// replay remain mandatory. A large nullity never triggers an unbounded scan.
function affineHall(n,rows,cuts,matching,pay,stats,opt){
 let basis=new Map(),binary=[],bad=false;stats.exactRows=rows.length;
 for(const R of rows){let a=new Map(),b=mod(1-R.base);for(const [i,v] of R.d){pay();if(mod(v))a.set(i,mod(v))}
  while(a.size){let j=Infinity;for(const i of a.keys()){pay();if(i<j)j=i}
   let c=a.get(j),old=basis.get(j);
   if(!old){if(c===2){for(const [i,v] of a){pay();a.set(i,mod(2*v))}b=mod(2*b)}basis.set(j,{a,b});break}
   for(const [i,v] of old.a){pay();let z=mod((a.get(i)||0)-c*v);if(z)a.set(i,z);else a.delete(i)}b=mod(b-c*old.b)
  }if(!a.size&&b){bad=true;break}
 }
 let free=[];for(let i=0;i<n;i++){pay();if(!basis.has(i))free.push(i)}stats.rank=basis.size;stats.nullity=free.length;
 if(bad)return {complete:true,chosen:null,binary};
 // Cheap Boolean restrictions from small echelon rows, even at high nullity.
 for(const R of basis.values()){pay();if(R.a.size>2)continue;let L=[...R.a];pay(L.length);
  for(let m=0;m<2**L.length;m++){pay();let v=0;for(let j=0;j<L.length;j++){pay();v+=L[j][1]*(m>>j&1)}if(mod(v)!==R.b)binary.push(L.map(([i],j)=>2*i+1-(m>>j&1)))}
 }
 let bound=opt.affineHallFree??10;ck(Number.isSafeInteger(bound)&&bound>=0&&bound<=20,"Hall affine free cap");
 if(free.length>bound)return {complete:false,binary};
 let piv=[...basis.keys()].sort((a,b)=>{pay();return b-a}),x=Array(n).fill(0);pay(n);
 for(let mask=0;mask<2**free.length;mask++){
  stats.affineTrials++;pay();for(let j=0;j<free.length;j++){pay();x[free[j]]=mask>>j&1}
  let ok=true;for(const i of piv){let R=basis.get(i),v=R.b;for(const [j,c] of R.a){pay();if(i!==j)v-=c*x[j]}x[i]=mod(v);if(x[i]===2){ok=false;break}}
  if(!ok)continue;
  for(const cut of cuts){pay();let sum=0;for(const [l,w] of cut.terms){pay();if(x[l>>1]===(l&1))sum+=w}if(sum>cut.cap){ok=false;break}}
  if(ok){let chosen=matching(x);if(chosen)return {complete:true,chosen,binary}}
 }
 return {complete:true,chosen:null,binary}
}


// Positive unit exact rows are a projection onto the existing ORIGINAL
// sparse cover receiver. One returned projected witness is a candidate,
// never an assertion that all other lifts are absent. Charge the donor
// online through its externalPay callback; no reserve/reimburse loophole.
function positiveHallProjection(n,rows,matching,pay,stats,opt){
 let post=[],vars=new Set();for(const R of rows){pay();if(R.base!==0)continue;let a=[],ok=true;for(const [i,v] of R.d){pay();if(v===0)continue;if(v!==1){ok=false;break}a.push(i)}if(!ok||!a.length)continue;post.push(a);for(const i of a){pay();vars.add(i)}}
 if(!post.length)return null;
 let ids=[...vars],ix=new Map(),cols=Array(ids.length).fill(0n),W=1+Math.ceil((post.length+ids.length)/32);pay(ids.length);
 for(let j=0;j<ids.length;j++){pay();ix.set(ids[j],j)}
 let P={status:"ADMITTED",ids:ids.map(i=>i+1),cols,rows:post.map((a,r)=>a.map(i=>{pay(W);cols[ix.get(i)]|=1n<<BigInt(r);return i+1}))};pay(ids.length);
 let cap=opt.projectionCap??1000000;ck(Number.isSafeInteger(cap)&&cap>=0,"positive projection cap");
 let z=null;
 if(opt.symbolicProjection){
  const allowance=Math.min(cap,opt.symbolicCap??300000),L=require("./check_pnp_ndim_boundary_fabric_20261210.js");
  ck(Number.isSafeInteger(allowance)&&allowance>=0,"symbolic projection cap");
  z=L.liveFold(post.length,cols,allowance,{symbolic:true,diagramOrder:opt.diagramOrder??"natural",diagramNodes:opt.diagramNodes??32768,externalPay:pay});
  stats.symbolicWork=z.work;stats.symbolicStatus=z.status;stats.symbolicNodes=z.diagramNodes??null;
  if(z.status==="WITNESS"){let x=Array(n).fill(0),mask=BigInt(z.witness);pay(n);for(let j=0;j<ids.length;j++){pay(W);x[ids[j]]=Number(mask>>BigInt(j)&1n)}let a=matching(x);if(a)return a}
 }
 z=require("./check_pnp_owner_partition_repair_20261210.js").sparseReopen(P,Math.max(0,cap-(stats.symbolicWork??0)),1590369,false,10,24,null,{externalPay:pay});
 stats.projectionWork=z.work;stats.projectionNodes=z.nodes;stats.projectionRows=post.length;
 if(z.status!=="WITNESS")return null;
 let x=Array(n).fill(0),mask=BigInt(z.witness);pay(n);for(let j=0;j<ids.length;j++){pay(W);x[ids[j]]=Number(mask>>BigInt(j)&1n)}
 return matching(x)
}


// Joint normal/Hall contraction. The state is the retained F3 syndrome
// (one or two exact source normals); the value is minimum integer Hall
// payment. No compatible mode assignments are enumerated.
function normalHallWindow(rows,cut,bits,pay){
 const rank=rows.length;ck(rank===1||rank===2,"normal window rank");
 const S=3**rank,coef=new Map(),weights=new Map(),support=new Set();let target=0,scale=1;
 for(const row of rows){pay();target+=scale*mod(1-row.base);for(const [i,v] of row.d){pay();let c=mod(v);if(c){support.add(i);coef.set(i,(coef.get(i)||0)+scale*c)}}scale*=3}
 for(const [l,w] of cut.terms){pay();const i=l>>1;ck(!weights.has(i),"one signed term per mode");support.add(i);weights.set(i,[l&1,w])}
 const vars=[...support],m=vars.length;pay(m);
 function add(a,b){let v=0,p=1;for(let j=0;j<rank;j++){pay();v+=p*mod(a%3+b%3);a=Math.floor(a/3);b=Math.floor(b/3);p*=3}return v}
 function sub(a,b){let v=0,p=1;for(let j=0;j<rank;j++){pay();v+=p*mod(a%3-b%3);a=Math.floor(a/3);b=Math.floor(b/3);p*=3}return v}
 let F=Array.from({length:m+1},()=>Array(S).fill(Infinity)),B=Array.from({length:m+1},()=>Array(S).fill(Infinity));pay(2*(m+1)*S);F[0][0]=0;B[m][0]=0;
 function cost(i,b){const w=weights.get(i);return w&&w[0]===b?w[1]:0}
 function allowed(i,b){return bits[i]<0||bits[i]===b}
 for(let j=0;j<m;j++){let i=vars[j],a=coef.get(i)||0;for(let s=0;s<S;s++)for(let b=0;b<2;b++){pay();if(allowed(i,b)){let t=b?add(s,a):s;F[j+1][t]=Math.min(F[j+1][t],F[j][s]+cost(i,b))}}}
 for(let j=m-1;j>=0;j--){let i=vars[j],a=coef.get(i)||0;for(let s=0;s<S;s++)for(let b=0;b<2;b++){pay();if(allowed(i,b)){let t=b?add(s,a):s;B[j][t]=Math.min(B[j][t],B[j+1][s]+cost(i,b))}}}
 const floor=F[m][target],forced=[],profiles=[];
 if(floor>cut.cap)return {dead:true,floor,forced,profiles};
 for(let j=0;j<m;j++){let i=vars[j],a=coef.get(i)||0,mins=[Infinity,Infinity];if(bits[i]>=0)continue;
  for(let b=0;b<2;b++){let t=b?sub(target,a):target;for(let s=0;s<S;s++){pay();mins[b]=Math.min(mins[b],F[j][s]+cost(i,b)+B[j+1][sub(t,s)])}}
  if(mins[0]>cut.cap)forced.push([i,1]);if(mins[1]>cut.cap)forced.push([i,0]);profiles.push([i,...mins])
 }
 return {dead:false,floor,forced,profiles}
}
// Sparse source attachment: only windows incident to the actual cut.
// Keep bounded local discovery budget, never publish a negative on refusal.

// Integer saturation of a source-owned sum of exact incidence equations.
// If 3 divides every coefficient, dividing BEFORE reduction modulo 3
// recovers a carry normal that ordinary F3 row addition would erase.
function carryNormal(rows,pay){
 let d=new Map(),rhs=0;
 for(const R of rows){pay();rhs+=1-R.base;for(const [i,v] of R.d){pay();d.set(i,(d.get(i)||0)+v)}}
 for(const [i,v] of d){pay();if(v===0)d.delete(i);else if(!Number.isSafeInteger(v)||v%3!==0)return {dead:false,row:null}}
 ck(Number.isSafeInteger(rhs),"integer carry target");
 if(rhs%3!==0)return {dead:true,row:null};
 if(!d.size)return {dead:rhs!==0,row:null};
 let q=3; // further exact 3-adic division, not modular division
 while(rhs%(3*q)===0){let ok=true;for(const v of d.values()){pay();if(v%(3*q)!==0){ok=false;break}}if(!ok)break;q*=3}
 for(const [i,v] of d){pay();d.set(i,v/q)}
 return {dead:false,row:{base:1-rhs/q,d},divisor:q}
}

function normalHallClosure(n,rows,cuts,pay,stats,opt){
 let post=Array.from({length:n},()=>[]);pay(n);
 for(let j=0;j<rows.length;j++)for(const [i,v] of rows[j].d){pay();if(mod(v))post[i].push(j)}
 let bits=Array(n).fill(-1),windows=0,forced=0,dead=false,spent=0,stop=Symbol(),limit=opt.normalHallCap??100000;
 ck(Number.isSafeInteger(limit)&&limit>=0,"normal Hall cap");
 let charge=(v=1)=>{if(spent+v>limit)throw stop;pay(v);spent+=v};
 let keys=new Set();
 try{
  for(const cut of cuts){
   charge();let ids=new Set();for(const [l] of cut.terms)for(const j of post[l>>1]){charge();ids.add(j)}
   let list=[...ids];charge(list.length);if(!list.length)continue;
   // At most four source-incident normals per cut, plus their pairs.
   // This is a bounded admission policy, not exhaustive normal discovery.
   let sample=list.slice(0,4);for(let a=0;a<sample.length&&!dead;a++)for(let b=a;b<sample.length;b++){
    charge();let R=a===b?[rows[sample[a]]]:[rows[sample[a]],rows[sample[b]]],z=normalHallWindow(R,cut,bits,charge);windows++;
    if(z.dead){dead=true;break}
    for(const [i,v] of z.forced){charge();if(bits[i]<0){bits[i]=v;forced++}}
   }if(dead)break
  }
 }catch(e){if(e!==stop)throw e}
 stats.normalHallWindows=windows;stats.normalHallForced=forced;stats.normalHallWork=spent;stats.normalHallDead=dead;
 let binary=[];for(let i=0;i<n;i++){pay();if(bits[i]>=0)binary.push([2*i+bits[i]])}
 return {dead,binary}
}

function hallMaster(n,matching,cutFor,pay,stats,opt,seeds=[],preClauses=[]){
 let cuts=[],clauses=[],keys=new Set(),max=opt.masterNodes??4096,rounds=opt.hallRounds??128;
 ck(Number.isSafeInteger(max)&&max>=1&&max<=100000&&Number.isSafeInteger(rounds)&&rounds>=1&&rounds<=4096,"Hall master limits");
 stats.hallCuts=0;stats.masterNodes=0;stats.hallBinary=0;stats.hallHigher=0;stats.hallBranches=0;
 function add(a,b){pay();let u=Math.min(a,b),v=Math.max(a,b),key=u+":"+v;if(!keys.has(key)){keys.add(key);clauses.push(u===v?[u]:[u,v]);stats.hallBinary++}}
 function learn(c){
  cuts.push(c);stats.hallCuts++;
  if(c.cap<0)return;
  let {terms,cap}=c;
  // One literal per original cycle; globally valid unary/pair exclusions.
  let light=[];for(const [l,w] of terms){pay();if(w>cap)add(l^1,l^1);else if(2*w<=cap)light.push(w)}
  let sum=0;for(const w of light){pay();sum+=w}
  let higher=sum>cap;
  light.sort((a,b)=>{pay();return a-b});let pref=[0];for(const w of light){pay();pref.push(pref[pref.length-1]+w)}
  for(const [l,w] of terms){pay();if(w<=cap&&2*w>cap){let a=0,b=light.length;while(a<b){pay();let m=(a+b)>>1;if(light[m]<=cap-w)a=m+1;else b=m}if(w+pref[a]>cap)higher=true}}
  if(higher)stats.hallHigher++;
  let eligible=terms.filter(t=>{pay();return t[1]<=cap}).sort((a,b)=>{pay();return b[1]-a[1]});
  for(let i=0;i<eligible.length;i++){pay();for(let j=i+1;j<eligible.length;j++){pay();if(eligible[i][1]+eligible[j][1]<=cap)break;add(eligible[i][0]^1,eligible[j][0]^1)}}
 }
 stats.seedCuts=seeds.length;for(const c of seeds)learn(c);for(const c of preClauses)add(c[0],c[c.length-1]);
 let exhausted=false;
 function master(){
  let stack=[Array(n).fill(-1)];pay(n);
  while(stack.length){
   if(stats.masterNodes>=max){exhausted=true;return null}stats.masterNodes++;
   let bits=stack.pop(),bad=false,changed=true;
   while(changed&&!bad){changed=false;for(const c of cuts){pay();let spent=0;
    for(const [l,w] of c.terms){pay();if(bits[l>>1]===(l&1))spent+=w}
    if(spent>c.cap){bad=true;break}
    for(const [l,w] of c.terms){pay();let i=l>>1;if(bits[i]<0&&spent+w>c.cap){bits[i]=1-(l&1);changed=true}}
   }}
   if(bad)continue;
   let F=clauses.slice();pay(F.length+n);for(let i=0;i<n;i++)if(bits[i]>=0)F.push([2*i+bits[i]]);
   let z=binaryModel(n,F,pay);if(!z)continue;
   let branch=-1,weight=-1,violated=false;
   for(const c of cuts){let spent=0;pay();for(const [l,w] of c.terms){pay();if(z[l>>1]===(l&1))spent+=w}
    if(spent<=c.cap)continue;violated=true;for(const [l,w] of c.terms){pay();if(bits[l>>1]<0&&z[l>>1]===(l&1)&&w>weight){branch=l;weight=w}}break
   }
   if(!violated)return z;
   ck(branch>=0,"violated Hall without undecided payment");let i=branch>>1,b=branch&1;let yes=bits.slice(),no=bits.slice();pay(2*n);yes[i]=b;no[i]=1-b;stack.push(yes,no);stats.hallBranches++;
  }return null
 }
 for(let t=0;t<rounds;t++){pay();let x=master();if(!x)return {chosen:null,reason:exhausted?"Hall master node cap":"Hall master contradiction"};
  let C=null,a=matching(x,c=>{C=c});if(a)return {chosen:a};ck(C!==null,"missing Hall set");
  let c=cutFor(C),v=0;for(const [l,w] of c.terms){pay();if(x[l>>1]===(l&1))v+=w}ck(v>c.cap,"Hall cut excludes failed mode");learn(c)
 }return {chosen:null,reason:"Hall master round cap"}
}


// Source-supported selector, following LILA's local relation + traceback:
// acquire a fixed target without a parent witness. Every disjoint local
// blocker tuple is reopened on its SAME integer row footprint. Exterior
// rows/columns are untouched. Refusal proves nothing about the parent.
function blockerIndex(rows,columns,pay,width=3){
 let post=Array.from({length:rows},()=>[]),mask=Array(columns.length),W=1+Math.ceil(rows/32);pay(rows+columns.length);
 for(let i=0;i<columns.length;i++){pay();if(columns[i].length===0||columns[i].length>width)return null;let s=0n;for(const r of columns[i]){pay(W);ck(Number.isInteger(r)&&r>=0&&r<rows&&!(s&(1n<<BigInt(r))),"transport original row");s|=1n<<BigInt(r);post[r].push(i)}mask[i]=s}
 return {post,mask,W}
}
function blockerTransport(rows,columns,target,pay,opt={}){
 let live=opt.live instanceof Set?opt.live:new Set(opt.live??columns.map((_,i)=>i)),width=opt.width??3;
 if(!(opt.live instanceof Set))pay(live.size);
 let idx=opt.index??blockerIndex(rows,columns,pay,width);if(!idx)return {status:"UNKNOWN",reason:"transport width"};
 let {post,mask,W}=idx;
 ck(live.has(target)&&columns[target].length>0&&columns[target].length<=width,"transport target");
 let goal=mask[target],rules=new Map(),patterns=0,reopens=0,fail=null,stack=[];
 function first(s){pay(W);return (s&-s).toString(2).length-1}
 function reopen(rem){
  if(rem===0n)return [];
  let r=first(rem);for(const i of post[r]){pay(W);if(!live.has(i)||i===target||(mask[i]&rem)!==mask[i])continue;let tail=reopen(rem^mask[i]);if(tail!==null)return [i,...tail]}return null
 }
 function visit(covered){
  pay(W);let missing=goal&~covered;
  if(missing===0n){
   patterns++;let key=stack.slice().sort((a,b)=>{pay();return a-b}).join(",");pay(stack.length);
   if(stack.includes(target)){pay(stack.length);rules.set(key,stack.slice());return true}
   reopens++;let tail=reopen(covered^goal);if(tail===null){fail=stack.slice();return false}
   rules.set(key,[target,...tail]);return true
  }
  let r=first(missing);
  for(const i of post[r]){pay(W);if(!live.has(i)||mask[i]&covered)continue;stack.push(i);if(!visit(covered|mask[i]))return false;stack.pop()}
  return true
 }
 if(!visit(0n))return {status:"UNKNOWN",reason:"unrepaired blocker tuple",patterns,reopens,fail};
 // The table keys identify original blockers, not projected values.
 return {status:"PRODUCTIVE",target,patterns,reopens,rules}
}
// Strict source admission for the X3C-style functional chart. Each
// rotating slot has private stay colour and common advance colour;
// each fixed auxiliary owns exactly the private colours of ONE common
// colour. Hence exact incidence projection is existentially complete.
function x3cSection(k,T,r,same,alt,region,n,pay){
 let privateOwner=new Map(),common=new Map(),aux=[],columns=Array.from({length:n},()=>[]);pay(n+k);
 for(let a=0;a<k;a++){pay();let i=region[a];if(i<0){aux.push(a);continue}
  let p=T[same[a][0]][r],c=T[alt[a][0]][r];if(privateOwner.has(p))return null;
  for(const j of same[a]){pay();if(T[j][r]!==p)return null}
  for(const j of alt[a]){pay();if(T[j][r]!==c)return null}
  privateOwner.set(p,c);if(!common.has(c))common.set(c,common.size);columns[i].push(common.get(c))
 }
 for(const c of common.keys()){pay();if(privateOwner.has(c))return null}
 if(common.size!==aux.length||privateOwner.size+common.size!==k)return null;
 let used=new Set();for(const a of aux){let S=new Set(),c=-1;for(const j of same[a]){pay();let p=T[j][r],v=privateOwner.get(p);if(v===undefined||used.has(p)||c>=0&&v!==c)return null;c=v;S.add(p)}
  if(c<0)return null;for(const p of S){pay();used.add(p)}
 }
 if(used.size!==privateOwner.size)return null;
 // Each common colour must have exactly one auxiliary, not a split.
 let count=new Set();for(const a of aux){pay();let c=privateOwner.get(T[same[a][0]][r]);if(count.has(c))return null;count.add(c)}
 for(const a of columns){pay(a.length);if(a.length!==3||new Set(a).size!==3)return null}
 return {rows:common.size,columns}
}
// Use a certified productive child, then contract its paid rows and
// conflicting original modes. Discovery consumes a shared allowance.
// No exhaustive parent assignments; no claim of universal discovery.
function sectionTransport(n,C,matching,pay,stats,opt){
 let {rows,columns}=C,live=new Set(columns.map((_,i)=>i)),selected=[],covered=new Set(),spent=0,stop=Symbol(),limit=opt.transportCap??100000;
 ck(Number.isSafeInteger(limit)&&limit>=0,"transport cap");pay(n);let charge=(v=1)=>{if(spent+v>limit)throw stop;pay(v);spent+=v};
 let trials=0,pins=0,patterns=0,failed=0;
 try{
  let idx=blockerIndex(rows,columns,charge);ck(idx!==null,"source admitted width");
  for(;;){
   if(covered.size===rows){let x=Array(n).fill(0);pay(n);for(const i of selected){pay();x[i]=1}let a=matching(x);ck(a!==null,"complete section lift");return {chosen:a,selected}}
   let r=-1,choices=null;
   for(let j=0;j<rows;j++){charge();if(covered.has(j))continue;let a=[];for(const i of idx.post[j]){charge();if(live.has(i))a.push(i)}if(choices===null||a.length<choices.length){r=j;choices=a}if(a.length===0)break}
   if(r<0||!choices.length)return {chosen:null,selected};
   let winner=-1;
   for(const i of choices){
    charge();trials++;
    let z=blockerTransport(rows,columns,i,charge,{live,index:idx});patterns+=z.patterns??0;
    if(z.status==="PRODUCTIVE"){winner=i;break}failed++;
   }
   if(winner<0)return {chosen:null,selected};
   pins++;selected.push(winner);for(const j of columns[winner]){charge();covered.add(j);for(const u of idx.post[j]){charge();live.delete(u)}}
  }
 }catch(e){if(e!==stop)throw e;return {chosen:null,selected}}
 finally{stats.transportWork=spent;stats.transportTrials=trials;stats.transportPins=pins;stats.transportPatterns=patterns;stats.transportFailed=failed}
}


// Acquire a coherent section by boundary-image equality in an actual
// region, not by requiring every immediate blocker tuple to repair in
// place. The existing frontier fold retains one original trace per
// boundary payment and target-bit pair. No full history inventory.

// Sufficient exterior obstruction for a missing regional signature.
// Original exact-one unit propagation only. A stable unresolved exterior
// is UNKNOWN, never a certificate. Every required row retains ownership.
function exteriorRefutes(rows,columns,idx,exterior,required,pay){
 let live=new Set(),rem=new Set(required);pay(required.size+exterior.size);
 for(const i of exterior){pay();if(columns[i].every(r=>{pay();return rem.has(r)}))live.add(i)}
 for(;;){
  let forced=-1;
  for(const r of rem){pay();let count=0,v=-1;for(const i of idx.post[r]){pay();if(live.has(i)){count++;v=i;if(count===2)break}}
   if(count===0)return true;if(count===1){forced=v;break}
  }
  if(forced<0)return false;
  for(const r of columns[forced]){pay();ck(rem.delete(r),"exterior forced row");for(const i of idx.post[r]){pay();live.delete(i)}}
 }
}

function regionalTransport(n,C,matching,pay,stats,opt,prefix=[]){
 const {rows,columns}=C,live=new Set(columns.map((_,i)=>i)),selected=prefix.slice(),covered=new Set();
 let spent=0,stop=Symbol(),limit=opt.regionalCap??300000,maxStates=opt.regionalStates??4096,Bmax=opt.regionalBoundary??6;
 ck(Number.isSafeInteger(limit)&&limit>=0&&Number.isSafeInteger(Bmax)&&Bmax>=0&&Bmax<=20,"regional budget");
 let charge=(v=1)=>{if(spent+v>limit)throw stop;pay(v);spent+=v};
 let probes=0,pins=0,peak=0,profiles=0,closed=0,guarded=0,excluded=0,symbolicCalls=0,symbolicHits=0,contextCalls=0,contextHits=0;
 try{
  let idx=blockerIndex(rows,columns,charge);ck(idx!==null,"regional source width");
  function retire(i){for(let r of columns[i]){charge();covered.add(r);for(let j of idx.post[r]){charge();live.delete(j)}}}
  for(let i of prefix)retire(i);
  function profile(D,target){
   let touched=new Set(),B=new Set();for(let i of D)for(let r of columns[i]){charge();touched.add(r)}
   for(let r of touched){charge();for(let j of idx.post[r]){charge();if(live.has(j)&&!D.has(j)){B.add(r);break}}}
   if(B.size>Bmax)return null;
   let rr=[...touched].sort((a,b)=>{charge();return a-b}),vv=[...D].sort((a,b)=>{charge();return a-b}),map=new Map(),bs=0n,W=1+Math.ceil(rr.length/32);
   for(let i=0;i<rr.length;i++){charge(W);map.set(rr[i],i);if(B.has(rr[i]))bs|=1n<<BigInt(i)}
   let cols=vv.map(i=>{let s=0n;for(let r of columns[i]){charge(W);s|=1n<<BigInt(map.get(r))}return s});
   let targetAt=vv.indexOf(target);charge(vv.length);probes++;
   let L=require("./check_pnp_ndim_boundary_fabric_20261210.js");
   if(opt.symbolicRegional){
    symbolicCalls++;let z=L.liveFold(rr.length,cols,limit-spent,{symbolicProfile:{boundary:bs,target:targetAt,...(!B.size?{query:0n}:{})},diagramOrder:opt.diagramOrder??"reverse-retire",diagramNodes:opt.diagramNodes??32768,externalPay:charge});
    if(z.status==="SYMBOLIC_PROFILE"&&z.productive&&z.inhabited&&z.childInhabited){
     symbolicHits++;if(B.size)return {take:[target]};let w=BigInt(z.childAnswer.witness),take=[];for(let j=0;j<vv.length;j++){charge(1+Math.ceil(vv.length/32));if(w>>BigInt(j)&1n)take.push(vv[j])}closed++;return {take}
    }
    if(z.status==="SYMBOLIC_PROFILE"&&z.inhabited&&z.childInhabited&&B.size&&opt.symbolicRegionalContext){
     let rv=[],cv=[...live],rx=new Map(),DI=[],ti=-1;charge(cv.length);
     for(let r=0;r<rows;r++){charge();if(!covered.has(r)){rx.set(r,rv.length);rv.push(r)}}
     let cc=cv.map((i,j)=>{charge();if(D.has(i))DI.push(j);if(i===target)ti=j;let m=0n;for(let r of columns[i]){charge(1+Math.ceil(rv.length/32));m|=1n<<BigInt(rx.get(r))}return m});
     if(DI.length<cv.length){contextCalls++;let c=L.liveFold(rv.length,cc,limit-spent,{symbolicContext:{interior:DI,target:ti},diagramOrder:opt.diagramOrder??"reverse-retire",diagramNodes:opt.diagramNodes??32768,externalPay:charge});
      if(c.status==="SYMBOLIC_CONTEXT"&&c.productive&&c.inhabited){contextHits++;return {take:[target]}}}
    }
    return null
   }
   let z=L.liveFold(rr.length,cols,limit-spent,{maxStates,order:"natural",profile:{boundary:bs,target:targetAt},externalPay:charge});peak=Math.max(peak,z.peak??0);
   if(z.status!=="PROFILE"||!z.parent.length||!z.child.length)return null;
   if(!z.productive){
    if(!opt.regionalGuard||!B.size)return null;
    let ext=new Set();for(let i of live){charge();if(!D.has(i))ext.add(i)}
    for(const key of z.missing){let paid=BigInt(key),required=new Set();for(let j=0;j<rows;j++){charge();if(covered.has(j))continue;if(!touched.has(j)||B.has(j)&&!(paid>>BigInt(map.get(j))&1n))required.add(j)}
     if(!exteriorRefutes(rows,columns,idx,ext,required,charge))return null;excluded++
    }guarded++
   }
   profiles+=z.parent.length;
   if(B.size)return {take:[target]};
   let w=BigInt(z.child[0][1]),take=[];for(let j=0;j<vv.length;j++){charge(1+Math.ceil(vv.length/32));if(w>>BigInt(j)&1n)take.push(vv[j])}closed++;return {take}
  }
  for(;;){
   if(covered.size===rows){let x=Array(n).fill(0);pay(n);for(let i of selected){pay();x[i]=1}let a=matching(x);ck(a!==null,"regional exact lift");return {chosen:a,selected}}
   let r=-1,choices=null;for(let j=0;j<rows;j++){charge();if(covered.has(j))continue;let a=[];for(let i of idx.post[j]){charge();if(live.has(i))a.push(i)}if(choices===null||a.length<choices.length){r=j;choices=a}if(!a.length)break}
   if(r<0||!choices.length)return {chosen:null,selected};
   let z=null;
   for(let target of choices){
    charge();let D=new Set([target]),Q=[target],seenRows=new Set(),head=0;
    // Grow via actual original incidences; only probe sparse interfaces.
    // A closed component is an exact regional witness bypass.
    for(let level=0;head<Q.length;level++){
     let end=Q.length;while(head<end){let i=Q[head++];charge();for(let a of columns[i]){charge();if(seenRows.has(a))continue;seenRows.add(a);for(let j of idx.post[a]){charge();if(live.has(j)&&!D.has(j)){D.add(j);Q.push(j)}}}}
     if(head===Q.length||level===0||level===1||level===3||level===7){z=profile(D,target);if(z)break}
    }
    if(z)break
   }
   if(!z)return {chosen:null,selected};
   for(let i of z.take){charge();selected.push(i);pins++;retire(i)}
  }
 }catch(e){if(e!==stop)throw e;return {chosen:null,selected}}
 finally{stats.regionalWork=spent;stats.regionalProbes=probes;stats.regionalPins=pins;stats.regionalPeak=peak;stats.regionalProfiles=profiles;stats.regionalClosed=closed;stats.regionalGuarded=guarded;stats.regionalExcluded=excluded;stats.regionalSymbolicCalls=symbolicCalls;stats.regionalSymbolicHits=symbolicHits;stats.regionalContextCalls=contextCalls;stats.regionalContextHits=contextHits}
}

function solve(k,T,A,p,q,initial,pay,opt={}){
 const r=3-p-q,M=Array(k).fill(-1),owner=Array(k).fill(-1),adj=Array.from({length:k},()=>[]),active=new Set(A);pay(3*k+A.length);
 for(const j of initial){pay();let t=T[j];ck(active.has(j)&&M[t[p]]<0&&owner[t[q]]<0,"initial");M[t[p]]=j;owner[t[q]]=t[p]}
 ck(!M.includes(-1)&&!owner.includes(-1),"pair");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 const counts=Array(k).fill(0);for(const j of M){pay();counts[T[j][r]]++}
 let succ=Array(k).fill(-1),same=Array.from({length:k},()=>[]),alt=Array.from({length:k},()=>[]),branching=0;pay(3*k);
 for(let a=0;a<k;a++)for(const j of adj[a]){
  pay();let v=owner[T[j][q]];if(v===a){same[a].push(j);continue}
  if(succ[a]===-1)succ[a]=v;else if(succ[a]!==v)succ[a]=-2;
  alt[a].push(j)
 }
 for(let a=0;a<k;a++){pay();if(succ[a]===-2)branching++}
 // Branching source: only its fixed-pair fibre is represented by this
 // owner chart; refuse rather than invent independent activation bits.
 if(branching)return {status:"UNKNOWN",reason:"branching successor",branching};
 let regions=[],region=Array(k).fill(-1),done=new Uint8Array(k);pay(2*k);
 for(let a=0;a<k;a++){pay();if(done[a]||succ[a]<0)continue;let path=[],at=new Map(),v=a;
  while(succ[v]>=0&&!done[v]&&!at.has(v)){pay();at.set(v,path.length);path.push(v);v=succ[v]}
  if(at.has(v)){let cyc=path.slice(at.get(v)),id=regions.length;regions.push(cyc);for(const x of cyc){pay();region[x]=id}}
  for(const x of path){pay();done[x]=1}
 }
 const n=regions.length,stats={regions:n,rank:0,nullity:n,forced:0,probes:0,nodes:0,matchingCalls:0,affineTrials:0,branching:0};
 const result=(status,x={})=>({status,...stats,...x});
 function replay(chosen){
  let c=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);
  for(const j of chosen){pay();ck(active.has(j),"source alternative");for(let a=0;a<3;a++){pay();c[a][T[j][a]]++}}
  ck(c.every(a=>a.every(v=>v===1)),"original exact cover");return result("WITNESS",{chosen});
 }
 // Terminal boundary: each colour paid exactly once. Relax only common
 // activation, retaining all original local alternatives. Hall failure
 // under a fixed activation is a sound conditional negative receipt.
 function matching(bits,onCut){
  stats.matchingCalls++;let slot=Array(k).fill(-1),colour=Array(k).fill(-1),edges=Array.from({length:k},()=>[]);pay(3*k);
  for(let a=0;a<k;a++){let id=region[a],b=id<0?0:bits[id];for(const j of b===0?same[a]:b===1?alt[a]:same[a].concat(alt[a])){pay();edges[a].push(j)}}
  for(let start=0;start<k;start++){
   let Q=[start],seen=new Set([start]),prev=new Map(),end=-1;pay();
   for(let h=0;h<Q.length&&end<0;h++)for(const j of edges[Q[h]]){pay();let c=T[j][r];if(prev.has(c))continue;prev.set(c,j);if(colour[c]<0){end=c;break}if(!seen.has(colour[c])){seen.add(colour[c]);Q.push(colour[c])}}
   if(end<0){let C=new Set(prev.keys());ck(seen.size>C.size,"Hall");for(const a of seen)for(const j of edges[a]){pay();ck(C.has(T[j][r]),"Hall closure")}if(onCut)onCut(C);return null}
   while(end>=0){pay();let j=prev.get(end),a=T[j][p],old=slot[a];slot[a]=j;colour[end]=a;end=old<0?-1:T[old][r]}
  }return slot;
 }
 function modeOf(chosen){
  let bits=Array(n).fill(-1);pay(n);
  for(let a=0;a<k;a++){pay();let id=region[a];if(id<0)continue;let b=Number(T[chosen[a]][q]!==T[M[a]][q]);if(bits[id]>=0&&bits[id]!==b)return null;bits[id]=b}
  return bits;
 }
 // Deterministic colour modes (parallel identities with same colour
 // count once). Compile one integer residual column per whole cycle.
 let deterministic=true,base=Array(k).fill(0),cols=Array.from({length:n},()=>new Map());pay(k+n);
 for(let a=0;a<k;a++){
  let c=T[same[a][0]][r];for(const j of same[a]){pay();if(T[j][r]!==c)deterministic=false}base[c]++;
  let id=region[a];if(id>=0){let d=T[alt[a][0]][r];for(const j of alt[a]){pay();if(T[j][r]!==d)deterministic=false}
   let C=cols[id];C.set(c,(C.get(c)||0)-1);C.set(d,(C.get(d)||0)+1);pay(3)
  }
 }
 if(deterministic&&opt.collision){
  let bits=collisionModel(k,T,r,same,alt,region,n,pay,stats);
  if(!bits)return result("UNKNOWN",{reason:"deterministic collision contradiction"});
  let chosen=M.map((_,a)=>{pay();return region[a]>=0&&bits[region[a]]?alt[a][0]:same[a][0]});return replay(chosen)
 }
 if(opt.hallMaster&&!deterministic){
  let pins=[];
  if(opt.sectionTransport||opt.regionalTransport||opt.rankedPull||opt.collectiveFactorPull||opt.collectiveContraction||opt.bidiPartition){let C=x3cSection(k,T,r,same,alt,region,n,pay);if(C){if(opt.bidiPartition){let B=require("./check_pnp_bidi_partition_synthesis_20261214.js"),z=B.acquire(C.rows,C.columns,opt.bidiPartitionCap??300000,{extend:true,bankPeriod:256,bankCap:120000,pool:18,retainAll:true,...(opt.bidiPartitionOptions??{})},pay);stats.bidiPartitionWork=z.work;stats.bidiPartitionStatus=z.status;stats.bidiPartitionBest=z.best;stats.bidiPartitionRoute=z.route??null;stats.bidiPartitionMeetReceipts=z.meetReceipts??0;if(z.receipt)stats.bidiPartitionReceipt=z.receipt;if(z.meetHistory)stats.bidiPartitionMeetHistory=z.meetHistory;if(z.status==="WITNESS"){let x=Array(n).fill(0);pay(n);for(let i of z.chosen){pay();x[i]=1}let a=matching(x);ck(a!==null,"bidi partition original lift");return replay(a)}}if(opt.collectiveContraction){let z=require("./check_pnp_signed_component_contraction_20261214.js").acquire(C.rows,C.columns,opt.collectiveContractionCap??300000,{},pay);stats.collectiveContractionWork=z.work;stats.collectiveContractionStatus=z.status;stats.collectiveContractionRoute=z.route??null;if(z.status==="WITNESS"){let x=Array(n).fill(0);pay(n);for(let i of z.chosen){pay();x[i]=1}let a=matching(x);ck(a!==null,"collective contraction original lift");return replay(a)}}if(opt.collectiveFactorPull){let B=require("./check_pnp_collective_fibre_transport_20261213.js"),z=opt.collectiveFactorPull==="adaptive"?B.adaptive(C.rows,C.columns,opt.collectiveFactorCap??300000,{},pay):B.acquire(C.rows,C.columns,opt.collectiveFactorCap??300000,{mode:"signed",localCap:150000},pay);stats.collectiveFactorWork=z.work;stats.collectiveFactorStatus=z.status;stats.collectiveFactorBestBad=z.bestBad;if(z.status==="WITNESS"){let x=Array(n).fill(0);pay(n);for(let i of z.chosen){pay();x[i]=1}let a=matching(x);ck(a!==null,"collective factor original lift");return replay(a)}}if(opt.rankedPull){let z=require("./check_pnp_ranked_fibre_pull_20261213.js").witness(C.rows,C.columns,opt.rankedPullCap??300000,pay);stats.rankedPullWork=z.work;stats.rankedPullStatus=z.status;stats.rankedPullAnchors=z.anchors??null;if(z.status==="WITNESS"){let x=Array(n).fill(0);pay(n);for(let i of z.chosen){pay();x[i]=1}let a=matching(x);ck(a!==null,"ranked original lift");return replay(a)}}if(opt.sectionTransport){let z=sectionTransport(n,C,matching,pay,stats,opt);if(z.chosen)return replay(z.chosen);pins=z.selected}if(opt.regionalTransport){let z=regionalTransport(n,C,matching,pay,stats,opt,pins);if(z.chosen)return replay(z.chosen);pins=z.selected}}}
  let I=opt.seedHall?incidenceHall(k,T,r,same,alt,region,n,pay):{cuts:[],rows:[]};
  let binary=[],pinRows=[];for(const i of pins){pay();binary.push([2*i+1]);pinRows.push({base:0,d:new Map([[i,1]])})}
  let originalRows=I.rows.concat(pinRows),normals=originalRows;
  if(opt.carryNormal&&normals.length){let c=carryNormal(normals,pay);if(c.dead)return result("UNKNOWN",{reason:"integer carry divisibility obstruction"});if(c.row){normals=normals.concat([c.row]);stats.carryDivisor=c.divisor}}
  if(opt.affineHall&&normals.length){let z=affineHall(n,normals,I.cuts,matching,pay,stats,opt);if(z.complete)return z.chosen?replay(z.chosen):result("UNKNOWN",{reason:"exact incidence affine fibre exhausted"});binary=binary.concat(z.binary)}
  if(opt.coverProjection){let a=positiveHallProjection(n,originalRows,matching,pay,stats,opt);if(a)return replay(a)}
  if(opt.normalHall&&normals.length){let z=normalHallClosure(n,normals,I.cuts,pay,stats,opt);if(z.dead)return result("UNKNOWN",{reason:"joint normal Hall contradiction"});binary=binary.concat(z.binary)}
  let h=hallMaster(n,matching,C=>signedHall(k,T,r,same,alt,region,n,C,pay),pay,stats,opt,I.cuts,binary);
  return h.chosen?replay(h.chosen):result("UNKNOWN",{reason:h.reason})
 }
 if(deterministic){
  // Forward original boundary -> exact signed column; backward target
  // -> affine F3 fibre. Never lift field value 2 to a Boolean activation.
  let rows=Array.from({length:k},(_,c)=>({a:new Map(),b:1-base[c]}));pay(k);
  for(let i=0;i<n;i++)for(const [c,v] of cols[i]){pay();if(v)rows[c].a.set(i,v)}
  let basis=new Map(),bad=false;
  for(const R of rows){
   let a=new Map(),b=mod(R.b);for(const [i,v] of R.a){pay();if(mod(v))a.set(i,mod(v))}
   while(a.size){
    let j=Infinity;for(const i of a.keys()){pay();if(i<j)j=i}
    let c=a.get(j),old=basis.get(j);
    if(!old){if(c===2){for(const [i,v] of a){pay();a.set(i,mod(2*v))}b=mod(2*b)}basis.set(j,{a,b});break}
    for(const [i,v] of old.a){pay();let z=mod((a.get(i)||0)-c*v);if(z)a.set(i,z);else a.delete(i)}b=mod(b-c*old.b);
   }if(!a.size&&b){bad=true;break}
  }
  stats.rank=basis.size;let free=[];for(let i=0;i<n;i++){pay();if(!basis.has(i))free.push(i)}stats.nullity=free.length;
  if(bad)return result("UNKNOWN",{reason:"modular obstruction in complete functional chart"});
  const bound=opt.freeCap??12;ck(Number.isSafeInteger(bound)&&bound>=0&&bound<=20,"free cap");
  if(free.length<=bound){
   let piv=[...basis.keys()].sort((a,b)=>{pay();return b-a}),x=Array(n).fill(0);pay(n);
   for(let mask=0;mask<2**free.length;mask++){
    stats.affineTrials++;for(let i=0;i<free.length;i++){pay();x[free[i]]=mask>>i&1}
    let ok=true;
    for(const j of piv){let R=basis.get(j),v=R.b;for(const [i,c] of R.a){pay();if(i!==j)v-=c*x[i]}x[j]=mod(v);if(x[j]===2){ok=false;break}}
    if(!ok)continue;
    // Original INTEGER equations, not just a ternary colour alias.
    for(const R of rows){let v=0;for(const [i,c] of R.a){pay();v+=c*x[i]}if(v!==R.b){ok=false;break}}
    if(ok){let chosen=M.map((_,a)=>{pay();return region[a]>=0&&x[region[a]]?alt[a][0]:same[a][0]});return replay(chosen)}
   }
   return result("UNKNOWN",{reason:"Boolean/integer lift absent in complete functional chart"});
  }
 }
 // General parallel alternatives: bidirectional restriction to original
 // cycle activation and terminal Hall support. Only bounded branching
 // on ACTIVATIONS, never Cartesian products of original slot choices.
 let maxNodes=opt.nodes??64;ck(Number.isSafeInteger(maxNodes)&&maxNodes>=1&&maxNodes<=4096,"activation node cap");
 function search(bits){
  if(stats.nodes>=maxNodes)return null;stats.nodes++;pay(n);
  for(;;){
   let a=matching(bits);if(!a)return null;
   let mode=modeOf(a);if(mode)return a;
   let changed=false;
   for(let i=0;i<n;i++){pay();if(bits[i]>=0)continue;
    let x=bits.slice(),y=bits.slice();pay(2*n);x[i]=0;y[i]=1;stats.probes+=2;
    let u=matching(x),v=matching(y);if(!u&&!v)return null;
    if(!u||!v){bits[i]=u?0:1;stats.forced++;changed=true;break}
    if(modeOf(u))return u;if(modeOf(v))return v;
   }if(changed)continue;
   let i=bits.indexOf(-1);pay(n);if(i<0)return null;
   let x=bits.slice(),y=bits.slice();pay(2*n);x[i]=0;y[i]=1;
   return search(x)??search(y)
  }
 }
 let z=search(Array(n).fill(-1));return z?replay(z):result("UNKNOWN",{reason:"activation search refused or no cover"});
}
// Each block is a complete rotation; each of its two mandatory
// transfers is a link of an independent colour chain. Shared activation
// forces both rails, and the target determines every activation.
function rail(n){
 const m=4,k=m*n,T=[],initial=[];
 // each block changes 2 old colours to the next block's old colours;
 // at the last block both changes pay the two missing final colours.
 for(let a=0;a<k;a++){
  let g=Math.floor(a/m),j=a%m,c=a,next=g*m+(j+1)%m;
  if(g===n-1&&j>=2)c=j-2;
  let z=c;if(j<2)z=g===n-1?g*m+2+j:(g+1)*m+j;
  initial.push(T.length);T.push([a,a,c],[a,next,z])
 }return {k,T,initial,A:T.map((_,i)=>i)}
}
function campaign(){
 let seed=3691548,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let S={sources:0,assignments:0,inhabited:0,witness:0,unknown:0,affine:0,parallel:0,capChecks:0,work:0},rows=[];
 for(let t=0;t<700;t++){
  let k=2+rnd(6),T=[],initial=[],order=Array.from({length:k},(_,i)=>i);for(let i=k-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
  let next=Array(k);for(let i=0;i<k;i++)next[order[i]]=order[(i+1)%k];
  for(let a=0;a<k;a++){initial.push(T.length);T.push([a,a,rnd(k)],[a,next[a],rnd(k)]);if(t%2)for(let c=0;c<k;c++){if(rnd(5)===0)T.push([a,next[a],c]);if(rnd(9)===0)T.push([a,a,c])}}
  let A=T.map((_,i)=>i),sat=false;
  function rec(a,B,C){if(a===k){sat=true;S.assignments++;return}for(const j of A){let x=T[j];if(x[0]===a&&!(B>>x[1]&1)&&!(C>>x[2]&1))rec(a+1,B|1<<x[1],C|1<<x[2])}}rec(0,0,0);
  let w=0,z=solve(k,T,A,0,1,initial,(n=1)=>w+=n);ck((z.status==="WITNESS")===sat,"functional truth");S.sources++;S.inhabited+=sat;S.witness+=z.status==="WITNESS";S.unknown+=z.status==="UNKNOWN";S.affine+=z.affineTrials>0;S.parallel+=z.matchingCalls>0;S.work+=w;
  let used=0,stop=Symbol(),refused=false;try{solve(k,T,A,0,1,initial,(n=1)=>{if(used+n>w-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.capChecks++;
 }
 for(let n of [1,4,16,64,128,256]){let a=rail(n),w=0,z=solve(a.k,a.T,a.A,0,1,a.initial,(v=1)=>w+=v);ck(z.status==="WITNESS"&&z.rank===n&&z.affineTrials===1,"rail rank");rows.push({n,k:a.k,work:w,rank:z.rank,trials:z.affineTrials})}
 return {S,rows}
}
// Exact pair-projection support, before choosing the activation chart.
// Every full cover projects to a perfect matching. Relative to one
// matching, an original pair edge extends iff its owner arc is on a
// directed cycle (SCC). Preserve all parallel original triple IDs.
function support(k,T,A,pay,passes=3){
 ck(Number.isSafeInteger(passes)&&passes>=1&&passes<=16,"projection passes");let live=A.slice(),drops=0,rounds=0;pay(A.length);
 for(let round=0;round<passes;round++){
  let changed=false;rounds++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   const z=D.weighted(k,T,live,p,q,Array(k).fill(0),pay);if(!z)return {status:"UNKNOWN",live,drops,rounds};
   let owner=Array(k).fill(-1),adj=Array.from({length:k},()=>[]),rev=Array.from({length:k},()=>[]);pay(3*k);
   for(const j of z.chosen){pay();owner[T[j][q]]=T[j][p]}
   for(const j of live){pay();let a=T[j][p],b=owner[T[j][q]];adj[a].push(b);rev[b].push(a)}
   let seen=new Uint8Array(k),order=[];pay(k);
   // Iterative DFS, charged edge visits. No recursion depth assumption.
   for(let a=0;a<k;a++){pay();if(seen[a])continue;let stack=[[a,0]];seen[a]=1;
    while(stack.length){pay();let h=stack[stack.length-1],v=h[0];if(h[1]===adj[v].length){order.push(v);stack.pop();continue}let b=adj[v][h[1]++];if(!seen[b]){seen[b]=1;stack.push([b,0])}}
   }
   let comp=Array(k).fill(-1),n=0;pay(k);
   for(let i=order.length-1;i>=0;i--){pay();let a=order[i];if(comp[a]>=0)continue;let Q=[a];comp[a]=n;
    for(let h=0;h<Q.length;h++)for(const b of rev[Q[h]]){pay();if(comp[b]<0){comp[b]=n;Q.push(b)}}n++
   }
   let next=[];for(const j of live){pay();let a=T[j][p],b=owner[T[j][q]];if(comp[a]===comp[b])next.push(j);else{drops++;changed=true}}
   live=next;
  }if(!changed)break
 }return {status:"ADMITTED",live,drops,rounds};
}
function supportedSolve(k,T,A,pay,opt={}){
 const s=support(k,T,A,pay,opt.passes??3);if(s.status!=="ADMITTED")return {...s,status:"UNKNOWN"};
 for(const [p,q] of [[0,1],[0,2],[1,2]]){
  const a=D.weighted(k,T,s.live,p,q,Array(k).fill(0),pay);if(!a)continue;
  const z=solve(k,T,s.live,p,q,a.chosen,pay,opt);
  if(z.status==="WITNESS")return {...z,drops:s.drops,rounds:s.rounds};
 }return {status:"UNKNOWN",drops:s.drops,rounds:s.rounds}
}
// General branching: restrict an original pair-owner address, not a
// concrete triple. Keep all colour alternatives under that address.
// Each child is a disjoint original fibre. All failed probes charged.
function branchingSolve(k,T,A,pay,opt={}){
 let nodes=0,drops=0,probes=0,charts=0,depth=0,refused=false,limit=opt.branchNodes??64;
 ck(Number.isSafeInteger(limit)&&limit>=1&&limit<=4096,"node cap");
 function go(A,d){
  if(nodes>=limit||d>64){refused=true;return null}nodes++;depth=Math.max(depth,d);
  let s=support(k,T,A,pay,opt.passes??3);drops+=s.drops;if(s.status!=="ADMITTED")return null;
  let live=s.live,best=null;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   let z=D.weighted(k,T,live,p,q,Array(k).fill(0),pay);if(!z)return null;
   if(z.counts.every(v=>v===1))return z.chosen;
   charts++;let c=solve(k,T,live,p,q,z.chosen,pay,opt);if(c.status==="WITNESS")return c.chosen;
   let slots=Array.from({length:k},()=>new Map());pay(k);
   for(const j of live){pay();let [a,b]=[T[j][p],T[j][q]],M=slots[a];M.set(b,(M.get(b)||0)+1)}
   for(let a=0;a<k;a++){pay();let M=slots[a];if(M.size<2)continue;
    if(!best||M.size<best.size)best={p,q,a,size:M.size,choices:[...M.keys()]};
   }
  }
  if(!best)return null; // all pair addresses fixed; no unexamined colour fibre.
  const {p,q,a,choices}=best;
  for(const b of choices){
   probes++;let child=[];for(const j of live){pay();let t=T[j];if(t[p]===a?t[q]===b:t[q]!==b)child.push(j)}
   let z=go(child,d+1);if(z)return z;if(refused)return null;
  }return null
 }
 let z=go(A,0);
 if(z){let C=Array.from({length:3},()=>Array(k).fill(0)),live=new Set(A);pay(3*k+A.length);for(const j of z){pay();ck(live.has(j),"source");for(let i=0;i<3;i++){pay();C[i][T[j][i]]++}}ck(C.every(a=>a.every(v=>v===1)),"branch original replay")}
 return {status:z?"WITNESS":"UNKNOWN",chosen:z,nodes,drops,probes,charts,depth,refused}
}
function supportCampaign(branch=false){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,projections:0,stalls:0,inhabited:0,recovered:0,newOnly:0,oldOnly:0,oldRecovered:0,work:0,drops:0,supportChecks:0,capChecks:0,branching:0};
 for(let t=0;t<1300;t++){
  let k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[],m=t<1000?4:5;
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(m)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),solutions=[];function rec(a,B,C,chosen){if(a===k){solutions.push(chosen.slice());return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1)){chosen.push(j);rec(a+1,B|1<<y,C|1<<z,chosen);chosen.pop()}}}rec(0,0,0,[]);S.sources++;
  let w=0,s=support(k,T,A,(n=1)=>w+=n);let live=new Set(s.live);
  for(const a of solutions)for(const j of a){ck(live.has(j),"lost original solution");S.supportChecks++}
  S.drops+=s.drops;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   let a=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!a)continue;S.projections++;
   let d=D.defectExchange(k,T,A,p,q,a.chosen,()=>{});if(!d.debt)continue;S.stalls++;S.inhabited+=solutions.length>0;
   let old=D.exchange(k,T,A,p,q,d.chosen,()=>{},4,64);
   let work=0,z=(branch?branchingSolve:supportedSolve)(k,T,A,(n=1)=>work+=n);ck(z.status!=="WITNESS"||solutions.length,"false witness");S.recovered+=z.status==="WITNESS";S.oldRecovered+=!old.debt;S.newOnly+=z.status==="WITNESS"&&!!old.debt;S.oldOnly+=z.status!=="WITNESS"&&!old.debt;S.work+=work;S.branching+=z.probes??0;
   let used=0,stop=Symbol(),refused=false;try{(branch?branchingSolve:supportedSolve)(k,T,A,(n=1)=>{if(used+n>work-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.capChecks++;
  }
 }return S;
}
function multiCampaign(){
 let seed=369828,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let S={sources:0,assignments:0,inhabited:0,witness:0,affine:0,parallel:0,capChecks:0,forced:0,branchNodes:0};
 for(let t=0;t<500;t++){
  let k=4+rnd(5),T=[],initial=[],next=Array(k);
  let a=0;while(a<k){let rem=k-a,m=rem<=3?rem:2+rnd(2);if(rem-m===1)m++;for(let i=0;i<m;i++)next[a+i]=a+(i+1)%m;a+=m}
  for(let a=0;a<k;a++){initial.push(T.length);T.push([a,a,rnd(k)],[a,next[a],rnd(k)]);if(t%2)for(let c=0;c<k;c++){if(rnd(6)===0)T.push([a,next[a],c]);if(rnd(12)===0)T.push([a,a,c])}}
  let A=T.map((_,i)=>i),sat=false;
  function rec(a,B,C){if(a===k){S.assignments++;if(C.every(c=>c===1))sat=true;return}for(const j of A){let x=T[j];if(x[0]===a&&!(B>>x[1]&1)){C[x[2]]++;rec(a+1,B|1<<x[1],C);C[x[2]]--}}}rec(0,0,Array(k).fill(0));
  let w=0,z=solve(k,T,A,0,1,initial,(n=1)=>w+=n);ck((z.status==="WITNESS")===sat,"multi-cycle truth");S.sources++;S.inhabited+=sat;S.witness+=z.status==="WITNESS";S.affine+=z.affineTrials>0;S.parallel+=z.matchingCalls>0;S.forced+=z.forced;S.branchNodes+=z.nodes;
  let used=0,stop=Symbol(),refused=false;try{solve(k,T,A,0,1,initial,(n=1)=>{if(used+n>w-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.capChecks++;
 }
 // Coarse F3 mass is exact on nonnegative k-token profiles, not on
 // arbitrary signed vectors. The activation itself remains Boolean.
 let massChecks=0;
 for(let k=1;k<=7;k++){
  function rec(a,rem,C){if(a===k){if(rem)return;ck(C.every(c=>mod(c)===1)===C.every(c=>c===1),"mass plus ternary lift");massChecks++;return}for(let x=0;x<=rem;x++)rec(a+1,rem-x,[...C,x])}rec(0,k,[])
 }
 return {S,massChecks}
}
function denseCampaign(O,L){
 let rows=[];
 for(const a of O.fixtureSources()){
  let n=O.normalize(a.n,a.F,80000000),P=L.pullExactOne(a.n,n.H,80000000),k=P.rows.length/3,T=P.cols.map(x=>{let c=[];for(let i=0;i<P.rows.length;i++)if(x>>BigInt(i)&1n)c.push(i);ck(c.length===3&&c.every((r,i)=>Math.floor(r/k)===i),"chart");return c.map((r,i)=>r-i*k)});
  let A=T.map((_,i)=>i),work=0,stop=Symbol(),z;try{z=branchingSolve(k,T,A,(v=1)=>{if(work+v>2000000)throw stop;work+=v})}catch(e){if(e!==stop)throw e;z={status:"UNKNOWN",reason:"budget"}}
  if(z.status==="WITNESS"){let x=Array(a.n).fill(0);for(const [v,b] of n.fixed)x[v-1]=Number(b);for(const j of z.chosen)x[P.ids[j]-1]=1;ck(a.F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0))),"CNF replay")}
  let root=[];for(const activation of [false,true]){let v=O.originalWitness(a.n,a.F,80000000,L,{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64,defect:true,bidi:true,unitFlow:true,activation},maxRows:0,period:1,probes:1,retain:0});ck(v.status==="WITNESS"&&v.nodes===1&&a.F.every(c=>c.some(l=>v.witness[Math.abs(l)-1]===Number(l>0))),"root replay");root.push(v.work)}
  rows.push({k:a.k,t:a.t,work,status:z.status,root});
 }return rows
}
module.exports={exteriorRefutes,regionalTransport,blockerTransport,x3cSection,sectionTransport,carryNormal,normalHallWindow,normalHallClosure,solve,rail,campaign,support,supportedSolve,supportCampaign,branchingSolve,multiCampaign,denseCampaign};
if(require.main===module)console.log(JSON.stringify({functional:campaign(),support:supportCampaign(),branching:supportCampaign(true),multi:multiCampaign(),dense:denseCampaign(require("./check_pnp_owner_partition_repair_20261210.js"),require("./check_pnp_ndim_boundary_fabric_20261210.js"))},null,2));
