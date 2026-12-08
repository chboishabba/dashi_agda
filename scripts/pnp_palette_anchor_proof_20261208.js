'use strict';
// Johl Brown / DASHI. Classical symmetry, support propagation and RUP.
// Original three-colour source plus independently validated symmetry pins.
// No claim of an unanchored LRUP proof, native machine clock or universal SAT.
const ck=(b,m)=>{if(!b)throw Error(m)};
const key=c=>[...new Set(c)].sort((a,b)=>a-b).join(',');
const lit=(i,a)=>3*i+a+1;
const canon=x=>{const v=[];return x.map(a=>{let i=v.indexOf(a);if(i<0){i=v.length;v.push(a)}return i}).join('')};
function components(n,F,active,B){
 const p=Array.from({length:n},(_,i)=>i),s=Array(n).fill(1);
 function find(i){while(p[i]!==i){B.pay(1);p[i]=p[p[i]];i=p[i]}return i}
 function join(i,j){i=find(i);j=find(j);if(i===j)return;if(s[i]<s[j])[i,j]=[j,i];p[j]=i;s[i]+=s[j]}
 for(const f of F){B.pay(1+f.scope.length);const V=f.scope.filter(active);for(let j=1;j<V.length;j++)join(V[0],V[j])}
 const G=new Map();for(let i=0;i<n;i++){B.pay(1);if(active(i)){let p=find(i);if(!G.has(p))G.set(p,[]);G.get(p).push(i)}}
 return {G,find}
}
function normal(n,input,B,reserve){
 ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(input),'source');reserve(4*n+input.length);B.pay(1+n);
 return input.map(f=>{ck(Array.isArray(f.scope)&&f.scope.length<=6&&new Set(f.scope).size===f.scope.length&&f.scope.every(i=>Number.isSafeInteger(i)&&i>=0&&i<n)&&Array.isArray(f.allow),'scope');
  B.pay(1+f.scope.length);reserve(1+f.scope.length);
  const A=new Set();for(const x of f.allow){B.pay(1+x.length);reserve(1+x.length);ck(x.length===f.scope.length&&x.every(a=>Number.isInteger(a)&&a>=0&&a<3),'tuple');A.add(canon(x))}
  return {scope:f.scope,A}})
}
function closure(F,D,B,reserve){
 const events=[];let changed=true;
 while(changed){changed=false;
  for(let j=0;j<F.length;j++){
   const f=F[j],v=Array(f.scope.length),S=new Uint8Array(v.length);let any=false;
   function walk(k){B.pay(1);if(k===v.length){B.pay(1+v.length);if(f.A.has(canon(v))){any=true;for(let t=0;t<v.length;t++)S[t]|=1<<v[t]}return}
    for(let a=0;a<3;a++)if(D[f.scope[k]]>>a&1){v[k]=a;walk(k+1)}}
   walk(0);if(!any)return {events,conflict:j};
   for(let k=0;k<v.length;k++){let i=f.scope[k],d=D[i]&S[k];B.pay(1);if(d===D[i])continue;
    for(let a=0;a<3;a++)if((D[i]^d)>>a&1){reserve(3);events.push([j,i,a])}
    D[i]=d;changed=true;
   }
  }
 }
 return {events,conflict:null}
}
function analyse(n,input,first,second,B,reserve,requireConflict=true){
 const F=normal(n,input,B,reserve),D=new Uint8Array(n).fill(7);
 ck(Array.isArray(first)&&Array.isArray(second),'pins');
 const firstSet=new Set(first),secondSet=new Set(second);
 ck(firstSet.size===first.length&&secondSet.size===second.length&&[...first,...second].every(i=>Number.isSafeInteger(i)&&i>=0&&i<n),'pin ids');
 const {G,find}=components(n,F,()=>true,B),hard=new Set();
 for(const f of F){B.pay(1+f.scope.length);if(f.scope.length&&!f.A.has('0'.repeat(f.scope.length)))hard.add(find(f.scope[0]))}
 for(const [p,V] of G){B.pay(1+V.length);const c=V.filter(i=>firstSet.has(i)).length;
  ck(c===1||(!hard.has(p)&&c===V.length),'first pin coverage')}
 for(const i of first){B.pay(1);D[i]=1}
 const a=closure(F,D,B,reserve);
 if(a.conflict!==null){ck(second.length===0,'second pin after contradiction');return {F,a,b:null}}
 ck(!D.some(d=>d!==1&&d!==6),'residual transposition domain');
 const live=components(n,F,i=>D[i]===6,B).G;
 for(const i of second)ck(D[i]===6,'second pin live');
 for(const V of live.values()){B.pay(1+V.length);ck(V.filter(i=>secondSet.has(i)).length===1,'second pin coverage')}
 for(const i of second){B.pay(1);D[i]=2}
 const b=closure(F,D,B,reserve);if(requireConflict)ck(b.conflict!==null,'no support contradiction');
 return {F,a,b}
}
function source(n,input,first,second,compile,B,reserve){
 const inventory=1+12*n+input.reduce((s,f)=>s+(1+f.scope.length)*3**f.scope.length,0)+2*(first.length+second.length);
 reserve(inventory);const S=compile(n,input,B);
 return S.F.concat(first.map(i=>[lit(i,0)]),second.map(i=>[lit(i,1)]))
}
function produce(n,input,first,second,compile,M,B,reserve,branchLimit=0){
 ck(Number.isSafeInteger(branchLimit)&&branchLimit>=0,'branch node cap');
 const {F,a,b}=analyse(n,input,first,second,B,reserve,branchLimit===0);
 const S=source(n,input,first,second,compile,B,reserve),ids=new Map(),steps=[];
 S.forEach((c,j)=>{B.pay(1+c.length);ids.set(key(c),j+1)});
 let ended=false;
 function get(c){const id=ids.get(key(c));ck(id,'missing original clause');return id}
 function add(c,hints){c=[...new Set(c)].sort((a,b)=>a-b);B.pay(2+c.length+hints.length);
  if(c.length&&ids.has(key(c)))return ids.get(key(c));
  reserve(2+c.length+hints.length);const id=S.length+steps.length+1;steps.push({id,clause:c,hints});
  if(!c.length)ended=true;else ids.set(key(c),id);return id}
 function prove(f,assigned){
  B.pay(1+f.scope.length);const c=[...assigned].map(([i,t])=>-lit(i,t));
  const old=ids.get(key(c));if(old&&c.length)return old;
  for(const l of c){B.pay(1);const u=ids.get(key([l]));if(u)return add(c,[u])}
  const i=f.scope.find(i=>!assigned.has(i));
  if(i===undefined){const id=get(c);return c.length?id:add([], [id])}
  const children=[];for(let t=0;t<3;t++){assigned.set(i,t);children.push(prove(f,assigned));assigned.delete(i)}
  return add(c,[...children,get([lit(i,0),lit(i,1),lit(i,2)])])
 }
 function pin(i,t){for(let u=0;u<3;u++)if(u!==t)add([-lit(i,u)],[get([lit(i,t)]),get([-lit(i,t),-lit(i,u)])])}
 function stage(z){for(const [j,i,t] of z.events)prove(F[j],new Map([[i,t]]));if(z.conflict!==null)prove(F[z.conflict],new Map())}
 for(const i of first)pin(i,0);stage(a);
 if(b){for(const i of second)pin(i,1);stage(b)}
 let nodes=0;
 // Bounded original ternary branch proof. Prune only with an existing
 // exclusion or a literal original forbidden tuple. Every internal
 // node resolves all three colour children against the original ALO.
 function branch(assigned){
  if(nodes>=branchLimit)return null;nodes++;B.pay(1+assigned.size);
  const c=[...assigned].map(([i,t])=>-lit(i,t));
  for(const l of c){B.pay(1);const u=ids.get(key([l]));if(u)return add(c,[u])}
  for(const f of F){B.pay(1+f.scope.length);if(f.scope.every(i=>assigned.has(i))&&!f.A.has(canon(f.scope.map(i=>assigned.get(i))))){
   return add(c,[get(f.scope.map(i=>-lit(i,assigned.get(i))))])}}
  if(assigned.size===n)return null;
  let i=0;while(assigned.has(i)){B.pay(1);i++}
  const children=[];for(let t=0;t<3;t++){
   assigned.set(i,t);const u=branch(assigned);assigned.delete(i);if(u===null)return null;children.push(u)
  }
  return add(c,[...children,get([lit(i,0),lit(i,1),lit(i,2)])])
 }
 if(!ended&&branchLimit){if(branch(new Map())===null)return null}
 ck(ended,'missing empty clause');const replay=M.frontierLRUPReplay(3*n,S,steps,B);ck(replay,'original hinted replay');
 return {first:[...first],second:[...second],steps,L:replay.L,W:replay.W,nodes}
}
function verify(n,input,cert,compile,M,B,reserve){
 // Independently re-derive admissibility of pins from original scopes and
 // exact pre-second-anchor support closure; do not trust producer events.
 if(!cert||!Array.isArray(cert.steps))return false;
 try{analyse(n,input,cert.first,cert.second,B,reserve,false);const S=source(n,input,cert.first,cert.second,compile,B,reserve);
  return Boolean(M.frontierLRUPReplay(3*n,S,cert.steps,B))
 }catch(e){if(e.constructor.name==='Refusal'||e.message==='palette cells')throw e;return false}
}
module.exports={produce,verify};
