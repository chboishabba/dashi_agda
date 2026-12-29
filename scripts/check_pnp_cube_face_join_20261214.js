'use strict';
// Johl Brown / DASHI. Exact original-coordinate cube face joins.
// Classical factor relations / variable elimination. Native 27-cell
// interpretation, with Boolean corner restriction and integer weight.
const ck=(v,m)=>{if(!v)throw Error(m)};
const mod=x=>(x%3+3)%3;
// A coordinate basis is chosen from ORIGINAL rows; change intrinsic
// coordinates by invertible elimination, not an ambient projection.
function chart(p,U,pay){
 let r=U[0]?.length??0,m=p.length,basis=[],piv=[],A=U.map(a=>a.map(mod));pay(m*(r+1));
 for(let i=0;i<m;i++){let v=A[i].slice();for(let j=0;j<basis.length;j++){let q=v[piv[j]];if(q)for(let k=0;k<r;k++){pay();v[k]=mod(v[k]-q*basis[j][k])}}
  let k=v.findIndex(x=>x);pay(r);if(k>=0){let q=v[k];for(let j=0;j<r;j++){pay();v[j]=mod(v[j]*q)}basis.push(v);piv.push(k)}
 }
 ck(basis.length===r,"full intrinsic rank");
 // Choose actual independent rows, and invert their matrix.
 let E=[],ids=[];for(let i=0;i<m&&ids.length<r;i++){let v=A[i].slice();for(let q of E){let c=v[q.k];if(c)for(let j=0;j<r;j++){pay();v[j]=mod(v[j]-c*q.v[j])}}let k=v.findIndex(x=>x);pay(r);if(k>=0){let c=v[k];for(let j=0;j<r;j++){pay();v[j]=mod(v[j]*c)}E.push({k,v});ids.push(i)}}
 let B=ids.map((i,j)=>A[i].concat(Array.from({length:r},(_,k)=>Number(j===k))));
 for(let j=0;j<r;j++){let k=j;while(!B[k][j]){pay();k++}let t=B[j];B[j]=B[k];B[k]=t;let a=B[j][j];for(let u=0;u<2*r;u++){pay();B[j][u]=mod(B[j][u]*a)}
  for(let k=0;k<r;k++)if(k!==j&&B[k][j]){let c=B[k][j];for(let u=0;u<2*r;u++){pay();B[k][u]=mod(B[k][u]-c*B[j][u])}}
 }
 let inv=B.map(a=>a.slice(r)),forms=A.map(a=>{let out=Array(r).fill(0);for(let j=0;j<r;j++)if(a[j])for(let k=0;k<r;k++){pay();out[k]=mod(out[k]+a[j]*inv[j][k])}return out});
 // Use actual coordinate values z_i=x_{ids[i]}, not unshifted Bt.
 let offset=p.map((v,i)=>{for(let j=0;j<r;j++){pay();v-=forms[i][j]*p[ids[j]]}return mod(v)});
 return {ids,forms,offset,r,inv}
}
// Component factorization and exact integer-weight generating
// function. Local cells have at most three variables, higher arity
// forms are joined via their exact running ternary residue.
function guarded(p,U,weight=null,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},components=0,rank=0,peak=0,visits=0,joins=0,localCells=0;
 const result=(status,extra={})=>({status,work,components,rank,peak,visits,joins,localCells,...extra});
 try{
  ck(p.length===U.length,"shape");let Q=chart(p,U,pay),r=Q.r,m=p.length,parent=Array.from({length:r},(_,i)=>i);rank=r;
  function root(i){while(parent[i]!==i){pay();i=parent[i]}return i}
  let guards=[];for(let i=0;i<m;i++){let terms=[];for(let j=0;j<r;j++){pay();if(Q.forms[i][j])terms.push([j,Q.forms[i][j]])}for(let j=1;j<terms.length;j++){pay();parent[root(terms[j][0])]=root(terms[0][0])}guards.push({i,terms,p:Q.offset[i]})}
  let groups=new Map(),constant=0;
  for(let j=0;j<r;j++){let k=root(j);if(!groups.has(k))groups.set(k,{vars:[],guards:[]});groups.get(k).vars.push(j)}
  for(let g of guards){pay();if(!g.terms.length){if(g.p===2)return result("REFUSED",{count:"0"});constant+=g.p}else groups.get(root(g.terms[0][0])).guards.push(g)}
  components=groups.size;let tables=[],z=Array(r).fill(0);
  for(let G of groups.values()){
   peak=Math.max(peak,G.vars.length);if(G.vars.length>(opt.maxRank??22))throw stop;
   // Original basis coordinates are themselves Boolean; enumerate
   // only 2^rank corners, not 3^rank ambient points. Guards retain
   // original signed coefficients. Evaluate in rank-3 blocks.
   let T=new Map(),blocks=[];for(let j=0;j<G.vars.length;j+=3)blocks.push(G.vars.slice(j,j+3));localCells+=blocks.length;
   function go(b){pay();if(b<blocks.length){let vs=blocks[b];for(let mask=0;mask<2**vs.length;mask++){pay();for(let j=0;j<vs.length;j++){pay();z[vs[j]]=mask>>j&1}go(b+1)}return}
    visits++;let w=0;for(let g of G.guards){pay();let v=g.p;for(let [i,c] of g.terms){pay();v+=c*z[i]}v=mod(v);if(v===2)return;w+=v}
    let key=weight===null?0:w,q=T.get(key);if(q)q.count++;else T.set(key,{count:1n,trace:G.vars.map(i=>z[i])})
   }go(0);if(!T.size)return result("REFUSED",{count:"0"});tables.push({G,T})
  }
  let D=new Map([[constant,{count:1n,path:[]}]]);for(let {G,T} of tables){let N=new Map();for(let [a,x] of D)for(let [b,y] of T){pay();joins++;let k=a+b;if(weight!==null&&k>weight)continue;let old=N.get(k),v=x.count*y.count;if(old)old.count+=v;else N.set(k,{count:v,path:x.path.concat([y.trace])})}D=N}
  let q=weight===null?D.get(constant):D.get(weight);if(!q)return result("REFUSED",{count:"0"});
  let j=0;for(let {G} of tables){for(let k=0;k<G.vars.length;k++){pay();z[G.vars[k]]=q.path[j][k]}j++}
  let chosen=guards.map(g=>{let v=g.p;for(let [i,c] of g.terms){pay();v+=c*z[i]}return mod(v)});ck(chosen.every(x=>x<2)&&(weight===null||chosen.reduce((a,b)=>a+b,0)===weight),"original Boolean weight");
  return result("POINT",{count:String(q.count),chosen,z,basis:Q.ids,weight:chosen.reduce((a,b)=>a+b,0)})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
// Exact face join on original row cells. Local relation x+y+z=1
// (or lower arity) is compiled to bitset support. Wider original
// rows are kept in the same exact-one relation, not dropped.
// Dynamic signed degree-two faces are reopened as whole components.
function cover(S,parents,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},nodes=0,phase=0,forced=0,peak=0,joins=0,best=0,phaseTests=0,phaseForced=0,phaseReject=0,binaryCalls=0,binaryHits=0,binaryEmpty=0,frontierBranches=0,frontierDepth=0;
 const result=(status,extra={})=>({status,work,nodes,phase,forced,peak,joins,best,phaseTests,phaseForced,phaseReject,binaryCalls,binaryHits,binaryEmpty,frontierBranches,frontierDepth,...extra});
 try{
  let {n,C}=S,ids=[...new Set(parents.flat())],m=ids.length,W=1+Math.ceil(m/32),RW=1+Math.ceil(n/32),post=Array(n).fill(0n),row=Array(n).fill(0n),mask=[],bits=[],at=new Map();pay(n+m);
  for(let j=0;j<m;j++){let i=ids[j],b=1n<<BigInt(j),q=0n;bits.push(b);at.set(b,j);for(let r of C[i]){pay(W+RW);post[r]|=b;q|=1n<<BigInt(r)}mask.push(q)}
  let conflict=ids.map(i=>{let b=0n;for(let r of C[i]){pay(W);b|=post[r]}return b}),full=(1n<<BigInt(n))-1n,all=(1n<<BigInt(m))-1n;for(let r=0;r<n;r++)row[r]=1n<<BigInt(r);
  function count(x){let k=0;while(x){pay();let v=Number(x&0xffffffffn)>>>0;x>>=32n;v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);k+=(((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24}return k}
  let path=[],memo=new Set(),required=opt.required??full,backing=null;ck(typeof required==='bigint'&&!(required&~full)&&required>=0n,'required original rows');
  if(opt.defer){backing=Array(n).fill(0n);pay(n);for(let id of opt.defer){pay(ids.length);let j=ids.indexOf(id);ck(j>=0,"incumbent owner");for(let r of C[id]){pay(W);ck(!backing[r],"disjoint incumbent");backing[r]=bits[j]}}}
  // Exact binary residual: positive unit/pair clauses for demanded
  // rows, negative pair clauses for every original overlap, including
  // optional rows. Classical implication SCC (Aspvall-Plass-Tarjan).
  function binaryMeet(need,avail){
   let rel=0n,R=[],p=need;
   while(p){pay(W+RW);let b=p&-p;p^=b;let q=post[rowIndex.get(b)]&avail;if(!q)return {chosen:null};if(count(q)>2)return null;R.push(q);rel|=q}
   binaryCalls++;let V=[],atV=new Map();while(rel){pay(W);let b=rel&-rel;rel^=b;atV.set(b,V.length);V.push(at.get(b))}
   const K=2*V.length,g=Array.from({length:K},()=>[]),rev=Array.from({length:K},()=>[]);pay(K);
   function edge(a,b){pay();g[a].push(b);rev[b].push(a)}
   function clause(a,b){edge(a^1,b);edge(b^1,a)}
   let relevant=0n;for(let j of V){pay(W);relevant|=bits[j]}
   for(let q of R){pay(W);let b=q&-q,c=q^b,a=2*atV.get(b);clause(a,c?2*atV.get(c):a)}
   for(let j of V){pay(W);let a=2*atV.get(bits[j]),q=conflict[j]&relevant&~((bits[j]<<1n)-1n);
    while(q){pay(W);let b=q&-q;q^=b;clause(a^1,(2*atV.get(b))^1)}
   }
   let seen=new Uint8Array(K),order=[];
   for(let i=0;i<K;i++){pay();if(seen[i])continue;seen[i]=1;let stack=[[i,0]];
    while(stack.length){pay();let f=stack[stack.length-1];if(f[1]===g[f[0]].length){order.push(f[0]);stack.pop();continue}let k=g[f[0]][f[1]++];if(!seen[k]){seen[k]=1;stack.push([k,0])}}
   }
   let comp=new Int32Array(K).fill(-1),k=0;
   for(let i=order.length-1;i>=0;i--){pay();let a=order[i];if(comp[a]>=0)continue;let stack=[a];comp[a]=k;
    while(stack.length){pay();let v=stack.pop();for(let u of rev[v]){pay();if(comp[u]<0){comp[u]=k;stack.push(u)}}}k++
   }
   let chosen=[];for(let i=0;i<V.length;i++){pay();if(comp[2*i]===comp[2*i+1])return {chosen:null};if(comp[2*i]>comp[2*i+1])chosen.push(V[i])}
   let paid=0n;for(let i of chosen){pay(W+RW);ck(!(paid&mask[i]),"binary phase overlap");paid|=mask[i]}ck(!(need&~paid),"binary phase coverage");return {chosen}
  }
  function dfs(need,avail,paid=0n,hardDepth=0){
   pay(W+RW);nodes++;let t=path.length;best=Math.max(best,t);peak=Math.max(peak,t);
   let original=need,key=String(required===full?need:paid);if(memo.has(key))return false; // optional rows need full paid mask to determine availability.
   let options=0n,d=Infinity,twos=[],hard=0n,hardSize=Infinity;
   for(;;){
    if(!need)return true;options=0n;d=Infinity;twos=[];hard=0n;hardSize=Infinity;let p=need;
    while(p){pay(W);let b=p&-p;p^=b;let r=Number(0); // map original row bit to ordinal below
     r=rowIndex.get(b);let q=post[r]&avail;if(!q){path.length=t;return false}
     if(backing&&backing[r]&avail){if(q&(q-1n)){let c=count(q);if(c===2)twos.push(q);if(opt.binaryFrontier&&c>2&&c<hardSize){hard=q;hardSize=c}}continue}
     if(!(q&(q-1n))){options=q;d=1;break}
     let c=count(q);if(c===2)twos.push(q);if(opt.binaryFrontier&&c>2&&c<hardSize){hard=q;hardSize=c}if(c<d){d=c;options=q}
    }
    if(d===Infinity&&backing){let p=need;while(p){pay(W+RW);let b=p&-p,r=rowIndex.get(b),j=at.get(backing[r]);ck(j!==undefined&&(avail&bits[j]),"retained incumbent completion");path.push(j);p&=~mask[j];avail&=~conflict[j]}return true}
    if(d!==1)break;
    let j=at.get(options);pay(W+RW);path.push(j);forced++;need&=~mask[j];paid|=mask[j];avail&=~conflict[j]
   }
   let mid=path.length;best=Math.max(best,mid);
   if((opt.binary||opt.binaryFrontier)&&!hard&&d<=2){let z=binaryMeet(need,avail);if(z){if(z.chosen===null){binaryEmpty++;path.length=t;return false}binaryHits++;for(let j of z.chosen){pay();path.push(j)}return true}}
   // Optional collective backward test of entire complement phases.
   // A phase must be internally disjoint and leave support for every
   // still-required original row. Only forced phases are committed.
   if(opt.binaryFrontier&&hard){options=hard;d=hardSize;frontierBranches++;hardDepth++;frontierDepth=Math.max(frontierDepth,hardDepth)}
   if(opt.phasePull&&twos.length&&!opt.binaryFrontier){
    let graph=new Map();for(let q of twos){pay(W);let a=q&-q,b=q^a,i=at.get(a),j=at.get(b);if(!graph.has(i))graph.set(i,[]);if(!graph.has(j))graph.set(j,[]);graph.get(i).push(j);graph.get(j).push(i)}
    let color=new Map();for(let root of graph.keys()){pay();if(color.has(root))continue;let Q=[root],P=[[],[]],odd=false;color.set(root,0);
     for(let k=0;k<Q.length;k++){let u=Q[k],c=color.get(u);pay();P[c].push(u);for(let v of graph.get(u)){pay();if(color.has(v)){if(color.get(v)===c)odd=true}else{color.set(v,c^1);Q.push(v)}}}
     if(odd){phaseReject++;path.length=t;return false}
     function assess(a){phaseTests++;let q=need,v=avail,p=paid;for(let j of a){pay(W+RW);if(!(v&bits[j]))return null;q&=~mask[j];p|=mask[j];v&=~conflict[j]}
      let rest=q;while(rest){pay(W+RW);let b=rest&-rest;rest^=b;if(!(post[rowIndex.get(b)]&v))return null}return {q,v,p,a}}
     let u=assess(P[0]),v=assess(P[1]);if(!u||!v){if(!u&&!v){phaseReject++;path.length=t;return false}let z=u??v;phaseForced++;joins++;path.push(...z.a);if(dfs(z.q,z.v,z.p))return true;path.length=t;return false}
    }
   }
   if(opt.phase!==false&&d===2){
    // Only degree-two original rows define complement edges. This
    // is the exact 2-face of the 27-cell, not an affine hull.
    let graph=new Map();for(let q of twos){pay(W);let a=q&-q,b=q^a,i=at.get(a),j=at.get(b);if(!graph.has(i))graph.set(i,[]);if(!graph.has(j))graph.set(j,[]);graph.get(i).push(j);graph.get(j).push(i)}
    let i=at.get(options&-options),Q=[i],color=new Map([[i,0]]),P=[[],[]],odd=false;
    for(let k=0;k<Q.length;k++){let u=Q[k],c=color.get(u);pay();P[c].push(u);for(let v of graph.get(u)??[]){pay();if(color.has(v)){if(color.get(v)===c)odd=true}else{color.set(v,c^1);Q.push(v)}}}
    if(!odd){P.sort((a,b)=>b.length-a.length);for(let a of P){let q=need,v=avail,p=paid,ok=true;for(let j of a){pay(W+RW);if(!(v&bits[j])){ok=false;break}q&=~mask[j];p|=mask[j];v&=~conflict[j];path.push(j)}
      if(ok){phase++;joins++;if(dfs(q,v,p,hardDepth))return true}path.length=mid
    }}
   }else{
    let a=[];while(options){pay(W);let b=options&-options;options^=b;let j=at.get(b);a.push(j)}
    // Tie-break by live conflict pressure, retaining both alternatives.
    if(opt.pressure){let scores=new Map(a.map(j=>[j,count(conflict[j]&avail)]));a.sort((i,j)=>{pay();return scores.get(i)-scores.get(j)||i-j})}
    for(let j of a){pay(W+RW);path.push(j);joins++;if(dfs(need&~mask[j],avail&~conflict[j],paid|mask[j],hardDepth))return true;path.length=mid}
   }
   path.length=t;if(memo.size>=(opt.memoStates??65536))throw stop;memo.add(key);return false
  }
  let rowIndex=new Map(row.map((b,i)=>[b,i]));pay(n);
  let need=required,avail=all,paid=0n;for(const i of opt.pins??[]){pay(W+RW);let j=ids.indexOf(i);pay(ids.length);ck(j>=0,'original pin');if(!(avail&bits[j]))return result('REFUSED');path.push(j);need&=~mask[j];paid|=mask[j];avail&=~conflict[j]}
  if(!dfs(need,avail,paid))return result("REFUSED");
  let chosen=path.map(j=>ids[j]),seen=new Set();for(let i of chosen)for(let r of C[i]){pay();ck(!seen.has(r),"original replay overlap");seen.add(r)}if(required===full)ck(seen.size===n,"original full replay");else{let got=0n;for(let r of seen){pay(RW);got|=row[r]}ck((got&required)===required,"original required replay")}return result("WITNESS",{chosen})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}

// Actual admissible face contraction, rather than enumeration of a
// connected component. Each long coordinate form is an exact chain
// of ternary residual cells. Auxiliary coordinates have one owner
// equation and hence exactly one value for any original address.
// Polynomial coefficient tracks original integer cardinality only.
function faceGuarded(p,U,weight=null,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},cells=0,joins=0,peak=0,width=0,rank=0,retired=0,aux=0;
 const result=(status,extra={})=>({status,work,cells,joins,peak,width,rank,retired,aux,...extra});
 try{
  let Q=opt.originalChart??chart(p,U,pay);rank=Q.r;let N=rank,F=[],lim=opt.tableStates??65536,capWeight=weight??0;
  function make(scope,accept){
   let s=scope.slice().sort((a,b)=>a-b),T=new Map(),v=new Map(),mask=s.reduce((x,i)=>x|3n<<BigInt(2*i),0n);
   function go(j,key){pay();if(j===s.length){let w=accept(v);if(w===null)return;if(weight===null)w=0;if(w>capWeight)return;
     T.set(key,new Map([[w,{count:1n,trace:key&((1n<<BigInt(2*rank))-1n)}]]));return}
    let i=s[j];for(let x=0;x<(i<rank?2:3);x++){pay();v.set(i,x);go(j+1,key|BigInt(x)<<BigInt(2*i))}
   }go(0,0n);cells++;F.push({s,mask,T})
  }
  for(let i=0;i<p.length;i++){
   let a=[];for(let j=0;j<rank;j++){pay();if(Q.forms[i][j])a.push([j,Q.forms[i][j]])}let q=Q.offset[i];
   if(a.length<=3){make(a.map(t=>t[0]),v=>{let s=mod(q+a.reduce((t,[j,k])=>t+k*v.get(j),0));return s===2?null:s});continue}
   let prev=N++;aux++;let [j,k]=a[0];make([j,prev],v=>v.get(prev)===mod(q+k*v.get(j))?0:null);
   for(let z=1;z<a.length-1;z++){let [j,k]=a[z],next=N++;aux++;let last=prev;make([last,j,next],v=>v.get(next)===mod(v.get(last)+k*v.get(j))?0:null);prev=next}
   let [j2,k2]=a[a.length-1],last=prev;make([last,j2],v=>{let s=mod(v.get(last)+k2*v.get(j2));return s===2?null:s})
  }
  let W=1+Math.ceil(2*N/32),pending=new Set(Array.from({length:N},(_,i)=>i));
  function insert(T,key,w,count,trace){pay(W);let P=T.get(key);if(!P){if(T.size>=lim)throw stop;P=new Map();T.set(key,P)}let q=P.get(w);if(q)q.count+=count;else P.set(w,{count,trace})}
  function combine(A,B){
   let shared=A.mask&B.mask,idx=new Map(),T=new Map(),s=[...new Set(A.s.concat(B.s))];width=Math.max(width,s.length);
   for(let [key,val] of B.T){pay(W);let k=key&shared;if(!idx.has(k))idx.set(k,[]);idx.get(k).push([key,val])}
   for(let [ka,va] of A.T){pay(W);for(let [kb,vb] of idx.get(ka&shared)??[]){pay(W);joins++;for(let [wa,a] of va)for(let [wb,b] of vb){pay();let w=wa+wb;if(w<=capWeight)insert(T,ka|kb,w,a.count*b.count,a.trace|b.trace)}}}
   peak=Math.max(peak,T.size);return {s,mask:A.mask|B.mask,T}
  }
  while(pending.size){
   let choice=-1,score=Infinity,bag=[];
   for(let i of pending){pay();let a=[],s=new Set();for(let f of F){pay();if(!(f.mask&(3n<<BigInt(2*i))))continue;a.push(f);for(let j of f.s){pay();s.add(j)}}let v=0;for(let j of s)v+=j<rank?1:1.585;if(v<score){score=v;choice=i;bag=a}}
   pending.delete(choice);ck(bag.length,"owned cube coordinate");let rest=new Set(bag);F=F.filter(f=>{pay();return !rest.has(f)});
   bag.sort((a,b)=>{pay();return a.T.size-b.T.size});let D=bag[0];for(let i=1;i<bag.length;i++)D=combine(D,bag[i]);
   let bit=3n<<BigInt(2*choice),T=new Map();for(let [k,P] of D.T)for(let [w,q] of P)insert(T,k&~bit,w,q.count,q.trace);
   if(!T.size)return result("REFUSED",{count:"0"});peak=Math.max(peak,T.size);F.push({s:D.s.filter(i=>i!==choice),mask:D.mask&~bit,T});retired++
  }
  let D={s:[],mask:0n,T:new Map([[0n,new Map([[0,{count:1n,trace:0n}]])]])};for(let f of F)D=combine(D,f);
  let q=D.T.get(0n)?.get(capWeight);if(!q)return result("REFUSED",{count:"0"});
  let z=Array.from({length:rank},(_,i)=>Number(q.trace>>BigInt(2*i)&3n)),chosen=Q.forms.map((a,i)=>mod(Q.offset[i]+a.reduce((s,k,j)=>s+k*z[j],0)));
  ck(chosen.every(x=>x<2)&&(weight===null||chosen.reduce((a,b)=>a+b,0)===weight),"original face weight replay");
  return result("POINT",{count:String(q.count),chosen,z,basis:Q.ids})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}

// Direct source affine compiler. Original free variables are already
// independent original coordinate rows of the intrinsic dual basis.
// Sparse signed row elimination keeps each original incidence owner.
// Exact cardinality turns modular coverage into integer exact cover.
function affineCover(S,parents,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},rank=0,free=0,bank=0,reduced=0,faceWork=0,faceWidth=0;
 const result=(status,extra={})=>({status,work,rank,free,bank,reduced,faceWork,faceWidth,...extra});
 try{
  let {n,C}=S;ck(n%3===0,"uniform original source");let ids=[...new Set(parents.flat())],m=ids.length,W=1+Math.ceil(m/32),rows=Array.from({length:n},()=>[0n,0n,1]),basis=new Map(),bits=ids.map((_,j)=>1n<<BigInt(j)),at=new Map(bits.map((b,j)=>[b,j]));bank=m;pay(n+m);
  for(let j=0;j<m;j++){ck(C[ids[j]].length===3&&new Set(C[ids[j]]).size===3,"original triple");for(let r of C[ids[j]]){pay(W);rows[r][0]|=bits[j]}}
  function neg(a){return [a[1],a[0],mod(-a[2])]}
  function plus(a,b){pay(W);let [p,n,r]=a,[q,s,t]=b,u=~(p|n),v=~(q|s);return [(p&v)|(u&q)|(n&s),(n&v)|(u&s)|(p&q),mod(r+t)]}
  for(let i of opt.pins??[]){let j=ids.indexOf(i);pay(ids.length);ck(j>=0,"original forced column");rows.push([bits[j],0n,1])}
  for(let row of rows){let a=row;for(;;){pay(W);let bit=(a[0]|a[1])&-(a[0]|a[1]);if(!bit){if(a[2])return result("REFUSED",{reason:"original affine image"});break}let q=basis.get(bit);if(!q){basis.set(bit,a[0]&bit?a:neg(a));rank++;break}a=plus(a,a[0]&bit?neg(q):q);reduced++}}
  free=m-rank;let piv=[...basis.keys()].sort((a,b)=>{pay(W);return a<b?-1:a>b?1:0}),freeBits=bits.filter(b=>!basis.has(b)),fidx=new Map(freeBits.map((b,j)=>[b,j]));
  if(free>(opt.freeCap??80))return result("UNKNOWN",{reason:"intrinsic rank cap"});
  // Back substitution into the original free-coordinate chart.
  // Constants and signed coefficient rows are themselves packed.
  let forms=Array(m),offset=Array(m),QW=1+Math.ceil(free/32);for(let [b,j] of fidx){pay(QW);forms[at.get(b)]=[1n<<BigInt(j),0n,0];offset[at.get(b)]=0}
  for(let j=piv.length-1;j>=0;j--){let b=piv[j],a=basis.get(b),out=[0n,0n,a[2]],mask=(a[0]|a[1])&~b;while(mask){pay(W+QW);let t=mask&-mask;mask^=t;let q=forms[at.get(t)];ck(q!==undefined,"back substitution");out=plus(out,a[0]&t?neg(q):q)}forms[at.get(b)]=out;offset[at.get(b)]=out[2]}
  let U=forms.map(a=>Array.from({length:free},(_,i)=>{pay();let b=1n<<BigInt(i);return a[0]&b?1:a[1]&b?2:0})),Q={r:free,ids:freeBits.map(b=>at.get(b)),forms:U,offset};
  let q=faceGuarded(offset,U,n/3,cap-work,{...opt,originalChart:Q},pay);faceWork=q.work;faceWidth=q.width;
  if(q.status!=="POINT")return result(q.status,{reason:"Boolean integer face lift",facePeak:q.peak});
  let chosen=ids.filter((_,i)=>q.chosen[i]),paid=new Uint8Array(n);pay(n+ids.length);for(let i of chosen)for(let r of C[i]){pay();paid[r]++}
  ck(chosen.length*3===n&&paid.every(x=>x===1)&&(opt.pins??[]).every(i=>chosen.includes(i)),"original affine face replay");
  return result("WITNESS",{chosen,count:q.count,basis:Q.ids.map(i=>ids[i]),phaseAddress:q.z})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function affineCoverCampaign(){
 let seed=369189,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0};
 for(let t=0;t<600;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),P=Array.from({length:3},()=>{let X=[],s=new Set();for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!s.has(r))){X.push(i);for(let r of C[i])s.add(r)}return X}),U=[...new Set(P.flat())],count=0;
  for(let a=0;a<2**U.length;a++){T.subsets++;let s=new Set(),ok=true;for(let j=0;j<U.length;j++)if(a>>j&1)for(let r of C[U[j]]){if(s.has(r))ok=false;s.add(r)}if(ok&&s.size===n)count++}
  let q=affineCover({n,C},P,1e7);ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===Boolean(count)&&(!count||Number(q.count)===count),"affine original cardinality oracle");T.sources++;T.hits+=Number(Boolean(count));T.refused+=Number(!count);if(q.work){ck(affineCover({n,C},P,q.work-1).status==="UNKNOWN","affine original cap");T.caps++}
 }return T
}


// Source-owned affine rank expansion: acquire the missing original
// image directions, then retain witnessed kernel directions as guard
// refinements. Choice of directions is heuristic; all exits replay.
function rankBank(S,parents,cap=300000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},rank=0,added=0,free=0,checks=0,guardWork=0,missing=0;
 const result=(status,extra={})=>({status,work,rank,added,free,checks,guardWork,missing,...extra});
 try{
  const {n,C}=S,m=C.length,W=1+Math.ceil((n+m)/32),basis=new Map(),bank=new Set(),dependent=[],selected=new Set(parents.flat()),one=(1n<<BigInt(n))-1n,Z=[0n,0n],bits=C.map((_,i)=>1n<<BigInt(i));pay(n+m);
  let col=C.map(c=>{let v=0n;for(let r of c){pay(W);v|=1n<<BigInt(r)}return [v,0n]});
  function add(a,b){pay(W);let [p,n]=a,[q,s]=b,u=~(p|n),v=~(q|s);return [(p&v)|(u&q)|(n&s),(n&v)|(u&s)|(p&q)]}
  const neg=a=>[a[1],a[0]],sub=(a,b)=>add(a,neg(b));
  function reduce(v){let rem=Z,trace=Z;for(;;){pay(W);let k=(v[0]|v[1])&-(v[0]|v[1]);if(!k)break;let q=basis.get(k);if(!q){if(v[0]&k){rem=[rem[0]|k,rem[1]];v=[v[0]^k,v[1]]}else{rem=[rem[0],rem[1]|k];v=[v[0],v[1]^k]}continue}if(v[0]&k){v=sub(v,q.v);trace=add(trace,q.trace)}else{v=add(v,q.v);trace=sub(trace,q.trace)}}return {rem,trace}}
  function insert(i){pay(W);if(bank.has(i))return;bank.add(i);let q=reduce(col[i]),v=q.rem,t=sub([bits[i],0n],q.trace),k=(v[0]|v[1])&-(v[0]|v[1]);if(!k){free++;dependent.push(t);return}
   // q.rem has no existing pivot coordinates, so triangular
   // basis remains valid even when inserting an earlier pivot.
   if(!(v[0]&k)){v=neg(v);t=neg(t)}basis.set(k,{v,trace:t});rank++;return {k,v}
  }
  for(let i of selected)insert(i);
  let target=reduce([one,0n]);missing=Number(Boolean(target.rem[0]|target.rem[1]));
  // Acquire one missing pivot at a time. The target's first
  // nonzero residual direction determines the needed original
  // column; no planted phase or hidden witness is supplied.
  let order=C.map((_,i)=>i),avail=new Set(order.filter(i=>!bank.has(i)));
  // Reduce source rows once into the initial quotient; subsequent
  // inserted pivots reduce these residuals, rather than full columns.
  let oldRow=Array.from({length:n},(_,r)=>reduce([1n<<BigInt(r),0n]).rem),res=col.map((_,i)=>{let a=Z;for(let r of C[i])a=add(a,oldRow[r]);return a});
  function count(x){let k=0;while(x){pay();let v=Number(x&0xffffffffn)>>>0;x>>=32n;v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);k+=(((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24}return k}
  while(target.rem[0]||target.rem[1]){
   let t=target.rem,k=(t[0]|t[1])&-(t[0]|t[1]),best=-1,score=Infinity;
   for(let i of avail){pay(W);let v=res[i];if(!((v[0]|v[1])&k))continue;let s=count((t[0]&k)===(v[0]&k)?sub(t,v).reduce((a,b)=>a|b,0n):add(t,v).reduce((a,b)=>a|b,0n));if(s<score){score=s;best=i}}
   if(best<0)return result("REFUSED",{reason:"full original affine image"});let q=insert(best);added++;avail.delete(best);ck(q,"missing direction pivot");
   // Every cached residual was already reduced at every old pivot.
   // New normalized direction has zero old pivots. One update is exact.
   function advance(v){pay(W);return v[0]&q.k?sub(v,q.v):v[1]&q.k?add(v,q.v):v}
   for(let i of avail)res[i]=advance(res[i]);
   target={rem:advance(target.rem)};
   if(opt.verifyRank){let z=reduce([one,0n]).rem;ck(z[0]===target.rem[0]&&z[1]===target.rem[1],"incremental target");for(let i of avail){let q=reduce(col[i]).rem;ck(q[0]===res[i][0]&&q[1]===res[i][1],"incremental source image")}}
  }
  // Only a small admitted kernel bank is handed to the exact
  // Boolean/cardinality face solver. Additional kernel directions
  // preferentially touch currently invalid original coefficients.
  for(let round=0;round<=(opt.rounds??2);round++){
   checks++;let q=affineCover(S,[[...bank]],Math.min(opt.guardCap??100000,cap-work),{},pay);guardWork+=q.work;
   if(q.status==="WITNESS")return result("WITNESS",{chosen:q.chosen,basis:q.basis,phaseAddress:q.phaseAddress});
   if(round===(opt.rounds??2))break;
   let base=reduce([one,0n]).trace,bad=base[1],choices=[];
   for(let i of avail){pay(W);let x=reduce(col[i]),v=sub([bits[i],0n],x.trace);if(x.rem[0]||x.rem[1])continue;let score=count((v[0]|v[1])&bad);if(score)choices.push({i,score})}
   choices.sort((a,b)=>{pay();return b.score-a.score||a.i-b.i});
   if(!choices.length)break;
   for(let q of choices.slice(0,opt.extra??3)){insert(q.i);added++;avail.delete(q.i)}
  }
  return result("UNKNOWN",{reason:"guarded source bank"})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}


function rankBankCampaign(){
 let seed=36981,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,full:0,refused:0,unknown:0,added:0,subsets:0,caps:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(4)),C=Array.from({length:1+rnd(12)},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),P=[C.map((_,i)=>i).filter(()=>rnd(2))],z=rankBank({n,C},P,1e6,{verifyRank:true}),hit=false;
  for(let a=0;a<2**C.length;a++){T.subsets++;let rows=new Set(),ok=true;for(let j=0;j<C.length;j++)if(a>>j&1)for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}if(ok&&rows.size===n)hit=true}
  if(z.status==="WITNESS"){ck(hit,"rank bank witness");T.full++}else if(z.status==="REFUSED"){ck(!hit,"full source image refutation");T.refused++}else T.unknown++;
  if(z.work){ck(rankBank({n,C},P,z.work-1,{verifyRank:true}).status==="UNKNOWN","rank bank cap");T.caps++}T.sources++;T.added+=z.added
 }return T
}


// Guard actual supplied translation cosets, not their common affine
// hull. The input representative paths and translation generator
// paths are retained as opaque provenance; their legality is an
// upstream obligation. Here coefficient replay is checked exactly.
function cosetGuarded(reps,U,weight=null,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},classes=0,duplicates=0,faces=0;
 const result=(status,extra={})=>({status,work,classes,duplicates,faces,...extra});
 try{
  let seen=new Set(),count=0n,witness=null;
  for(let i=0;i<reps.length;i++){
   let r=reps[i],Q=chart(r.point,U,pay),key=Q.offset.join("");pay(Q.offset.length);
   if(seen.has(key)){duplicates++;continue}seen.add(key);classes++;
   let z=faceGuarded(r.point,U,weight,cap-work,{...opt,originalChart:Q},pay);faces+=z.joins;
   if(z.status==="UNKNOWN")throw stop;
   if(z.status!=="POINT")continue;count+=BigInt(z.count);
   if(!witness){let t=Q.inv.map(a=>mod(a.reduce((s,v,j)=>{pay();return s+v*(z.z[j]-r.point[Q.ids[j]])},0)));
    let x=U.map((a,j)=>mod(r.point[j]+a.reduce((s,v,k)=>{pay();return s+v*t[k]},0)));
    ck(x.every((v,j)=>v===z.chosen[j]),"actual coset coefficient replay");
    witness={chosen:x,representative:i,representativePath:r.path,translationCoefficients:t,translationPaths:opt.translationPaths??null}
   }
  }
  return count?result("POINT",{count:String(count),...witness}):result("REFUSED",{count:"0"})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function cosetCampaign(){
 let seed=369102,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,assignments:0,queries:0,points:0,duplicates:0,caps:0};
 for(let s=0;s<300;s++){let r=rnd(5),m=r+1+rnd(4),U=Array.from({length:m},(_,i)=>Array.from({length:r},(_,j)=>i<r?Number(i===j):rnd(3))),P=Array.from({length:1+rnd(5)},(_,i)=>({point:Array.from({length:m},()=>rnd(3)),path:[i]}));P.push({point:P[0].point.map((v,i)=>mod(v+(r?U[i][0]:0))),path:["duplicate"]});
  let points=new Set();for(let p of P)for(let i=0;i<3**r;i++){T.assignments++;let a=i,z=[];for(let j=0;j<r;j++){z.push(a%3);a=Math.floor(a/3)}let x=U.map((u,k)=>mod(p.point[k]+u.reduce((s,v,j)=>s+v*z[j],0)));if(x.every(v=>v<2))points.add(x.join(""))}
  for(let w of [null,rnd(m+1)]){let q=cosetGuarded(P,U,w,1e7),n=[...points].filter(x=>w===null||Array.from(x,Number).reduce((a,b)=>a+b,0)===w).length;
   ck(q.status!=="UNKNOWN"&&Number(q.count)===n,"coset weighted exact union");T.queries++;T.points+=Number(n>0);T.duplicates+=q.duplicates;
   if(q.work){ck(cosetGuarded(P,U,w,q.work-1).status==="UNKNOWN","coset cap");T.caps++}
  }T.sources++
 }return T
}

function structured(){
 let out=[];
 // Connected chain of pair guards excludes adjacent selected bits.
 // Original x_i and x_i+x_(i+1) are actual original coordinates.
 // Rank 96 connected but local width bounded: no 2^96 enumeration.
 for(let r of [6,12,24,48,96]){
  let p=Array(2*r-1).fill(0),U=Array.from({length:p.length},(_,i)=>Array.from({length:r},(_,j)=>i<r?Number(i===j):Number(j===i-r||j===i-r+1)));
  let a=1n,b=2n;for(let j=1;j<r;j++){let c=a+b;a=b;b=c}
  let q=faceGuarded(p,U,null,20000000);ck(q.status==="POINT"&&BigInt(q.count)===b,"connected cube chain count");out.push({r,count:q.count,cells:q.cells,width:q.width,peak:q.peak,work:q.work})
 }return out
}

function campaign(){
 let seed=369912,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={affine:0,assignments:0,weightQueries:0,points:0,cover:0,subsets:0,witnesses:0,caps:0};
 for(let t=0;t<300;t++){let r=rnd(7),m=r+1+rnd(6),p=Array.from({length:m},()=>rnd(3)),U=Array.from({length:m},(_,i)=>Array.from({length:r},(_,j)=>i<r?Number(i===j):rnd(3))); // scramble the intrinsic basis by invertible column operations.
  for(let j=1;j<r;j++)for(let a of U)a[j]=mod(a[j]+a[j-1]);
  let count=Array(m+1).fill(0),total=0;for(let a=0;a<3**r;a++){T.assignments++;let b=a,z=[];for(let j=0;j<r;j++){z.push(b%3);b=Math.floor(b/3)}let x=U.map((u,i)=>mod(p[i]+u.reduce((s,v,j)=>s+v*z[j],0)));if(x.every(v=>v<2)){count[x.reduce((a,b)=>a+b,0)]++;total++}}
  for(let w of [null,rnd(m+1)]){let q=guarded(p,U,w,1e7),v=faceGuarded(p,U,w,1e7);ck(v.status===q.status&&v.count===q.count,"face vs component exact count");T.faceJoins=(T.faceJoins??0)+v.joins;if(v.work){ck(faceGuarded(p,U,w,v.work-1).status==="UNKNOWN","face contraction cap");T.caps++}ck(q.status!=="UNKNOWN"&&Number(q.count)===(w===null?total:count[w]),"weighted affine count");T.points+=Number(q.status==="POINT");T.weightQueries++;if(q.work){ck(guarded(p,U,w,q.work-1).status==="UNKNOWN","affine cap");T.caps++}}
  T.affine++
 }
 for(let t=0;t<700;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),P=Array.from({length:3},()=>{let X=[],s=new Set();for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!s.has(r))){X.push(i);for(let r of C[i])s.add(r)}return X}),U=[...new Set(P.flat())],hit=false;
  for(let a=0;a<2**U.length;a++){T.subsets++;let s=new Set(),ok=true;for(let j=0;j<U.length;j++)if(a>>j&1)for(let r of C[U[j]]){if(s.has(r))ok=false;s.add(r)}if(ok&&s.size===n)hit=true}
  let q=cover({n,C},P,1e7);ck(q.status!=="UNKNOWN"&&(q.status==="WITNESS")===hit,"three face oracle");T.cover++;T.witnesses+=Number(hit);if(q.work){ck(cover({n,C},P,q.work-1).status==="UNKNOWN","face cap");T.caps++}
 }return T
}
function requiredCampaign(){
 let seed=36967,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},stats={sources:0,queries:0,subsets:0,positive:0,negative:0,caps:0,phase:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),M=C.map(c=>c.reduce((a,r)=>a|1n<<BigInt(r),0n)),P=[C.map((_,i)=>i)];for(let k=0;k<3;k++){let need=BigInt(rnd(2**n)),pins=k===1?[rnd(m)]:k===2?[rnd(m),rnd(m)]:[],yes=false;pins=[...new Set(pins)];for(let x=0;x<2**m;x++){stats.subsets++;if(pins.some(i=>!(x>>i&1)))continue;let u=0n,ok=true;for(let i=0;i<m;i++)if(x>>i&1){if(u&M[i]){ok=false;break}u|=M[i]}if(ok&&(u&need)===need)yes=true}let z=cover({n,C},P,1e7,{required:need,pins,pressure:true});ck((z.status==="WITNESS")===yes&&z.status!=="UNKNOWN","required oracle");if(z.work)ck(cover({n,C},P,z.work-1,{required:need,pins,pressure:true}).status==="UNKNOWN","required cap");stats.queries++;stats.positive+=Number(yes);stats.negative+=Number(!yes);stats.caps++;stats.phase+=z.phase}stats.sources++}
 return stats;
}
module.exports={requiredCampaign,guarded,faceGuarded,cover,campaign,structured,affineCover,affineCoverCampaign,rankBank,rankBankCampaign,cosetGuarded,cosetCampaign};
if(require.main===module)console.log(JSON.stringify({small:campaign(),required:requiredCampaign(),structured:structured(),affineCover:affineCoverCampaign(),rankBank:rankBankCampaign(),coset:cosetCampaign()}));
