"use strict";
// Original paid-row quotient and guarded refusal DAG. Depth-scoped proof transport.
function engine(){
 const bit=i=>1n<<BigInt(i),ids=function*(b){while(b){let k=b&-b;yield k.toString(2).length-1;b^=k;}},pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},mask=a=>a.reduce((v,j)=>v|bit(j),0n),sub=(a,b)=>(a&~b)===0n,ck=(v,m)=>{if(!v)throw Error(m)};
 function source(C,n,X){
  ck(n>=3&&n%3===0&&X.length===n/3-1&&new Set(X).size===X.length,"incumbent");
  const M=C.map(c=>{ck(c.length===3&&new Set(c).size===3&&c.every(r=>Number.isInteger(r)&&r>=0&&r<n),"column");return mask(c)});
  const owner=Array(n).fill(-1),Xset=new Set(X),post=Array.from({length:n},()=>[]);let covered=0n;
  for(const j of X){ck(M[j]!==undefined&&!(covered&M[j]),"overlap");covered|=M[j];for(const r of C[j])owner[r]=j;}
  for(let j=0;j<C.length;j++)if(!Xset.has(j))for(const r of C[j])post[r].push(j);
  return {C,n,X,M,owner,post,holes:(bit(n)-1n)^covered,release:C.map(c=>mask(c.map(r=>owner[r]).filter(j=>j>=0)))};
 }
 function solve(C,n,X,R,opts={}){
  const s=source(C,n,X),depth=opts.depth??n/3,cap=opts.nodes??100000,mode=opts.mode??"guard",scan=opts.scan??24;
  ck(Number.isInteger(depth)&&depth>=0&&depth<=n/3,"depth");
  const Rset=new Set(R),proofs=[],exact=new Map(),buckets=Array.from({length:n},()=>[]),anchors=Array.from({length:n+1},()=>[]);
  const T={nodes:0,choices:0,proofEdges:0,guards:0,exactHits:0,guardHits:0,guardChecks:0,guardWords:0,maxDepth:0,cap,depth,imported:0,importEdges:0,eligibleImported:0,importHits:0,backjumps:0};
  const seed=opts.seed??369,hash=j=>Math.imul((j+1)^seed,0x9e3779b1)>>>0;
  function index(r,entry){
   if(mode==="guard")buckets[r].push(entry);
   if(mode==="anchor"){
    const a=[...ids(entry.pos)];a.sort((i,j)=>s.post[i].length-s.post[j].length||i-j);
    anchors[a.length?a[0]:n].push(entry);
   }
  }
  if(opts.inventory){
   const v=replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:opts.inventory,T:{depth}});
   T.imported=v.guards;T.importEdges=v.edges;
   for(const p of opts.inventory){
    const id=proofs.length;proofs.push(p);
    if(p.limit<depth)continue;
    T.eligibleImported++;
    const entry={id,pos:BigInt("0x"+p.pos),neg:BigInt("0x"+p.neg),rel:BigInt("0x"+p.rel),limit:p.limit};
    if(mode!=="none"&&p.state!==undefined)exact.set(BigInt("0x"+p.state),entry);
    index(p.r,entry);
   }
  }
  function store(P,r,steps,g){
   ck(!(g.pos&g.neg),"guard clash");const id=proofs.length;
   proofs.push({r,steps,pos:g.pos.toString(16),neg:g.neg.toString(16),rel:g.rel.toString(16),limit:g.limit,state:P.toString(16)});
   T.guards++;T.guardWords+=pop(g.pos)+pop(g.neg)+pop(g.rel);T.proofEdges+=steps.length;
   const entry={id,...g};if(mode!=="none")exact.set(P,entry);index(r,entry);
   return {kind:"refused",id};
  }
  function visit(U,P,D,Y){
   if(T.nodes>=cap)return {kind:"unknown"};
   T.nodes++;T.maxDepth=Math.max(T.maxDepth,Y.length);
   if(!U){const W=X.filter(j=>!(D&bit(j))).concat(Y);ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"witness");return {kind:"witness",W,Y:Y.slice()};}
   const hit=exact.get(P);if(hit){T.exactHits++;if(hit.id<T.imported)T.importHits++;return {kind:"refused",id:hit.id};}
   if(mode==="guard"||mode==="anchor")for(const r of mode==="guard"?ids(U):[n,...ids(P)]){
    const b=mode==="guard"?buckets[r]:anchors[r];for(let k=b.length-1;k>=0&&k>=b.length-scan;k--){
     const g=b[k];T.guardChecks++;
     if(g.limit>=depth&&sub(g.pos,P)&&!(g.neg&P)&&sub(g.rel,D)){T.guardHits++;if(g.id<T.imported)T.importHits++;return {kind:"refused",id:g.id};}
    }
   }
   let pivot=-1,choices=null;
   for(const r of ids(U)){
    const p=[];for(const j of s.post[r]){T.choices++;if(!(s.M[j]&P)&&pop(D|s.release[j])+1<=depth)p.push(j);}
    if(choices===null||p.length<choices.length){pivot=r;choices=p;}
    if(choices.length===0)break;
   }
   const selected=new Map(),ordered=choices.map(j=>{
    const d=s.release[j]&~D;let rows=0n;for(const k of ids(d))rows|=s.M[k];
    return {j,d,next:(U|rows)&~(P|s.M[j]),rank:opts.preferR?Number(!Rset.has(j)):0};
   }).sort((a,b)=>pop(a.d)-pop(b.d)||pop(a.next)-pop(b.next)||a.rank-b.rank||hash(a.j)-hash(b.j));
   for(const q of ordered){
    const out=visit(q.next,P|s.M[q.j],D|q.d,Y.concat(q.j));
    if(out.kind!=="refused")return out;
    // A child guard may already refute the parent without using the
    // chosen payment. Then the complete child derivation is a parent proof.
    if(opts.backjump!==false){
     const g=proofs[out.id],pos=BigInt("0x"+g.pos),neg=BigInt("0x"+g.neg),rel=BigInt("0x"+g.rel);
     if(g.limit>=depth&&sub(pos,P)&&!(neg&P)&&sub(rel,D)){
      T.backjumps++;
      if(mode!=="none")exact.set(P,{id:out.id,pos,neg,rel,limit:g.limit});
      return out;
     }
    }
    selected.set(q.j,out.id);
   }
   let pos=0n,neg=bit(pivot),rel=s.owner[pivot]<0?0n:bit(s.owner[pivot]),limit=n/3;const steps=[];
   for(const j of s.post[pivot]){
    if(s.M[j]&P){const h=(s.M[j]&P)&-(s.M[j]&P);pos|=h;steps.push({j,kind:"hit",row:[...ids(h)][0]});}
    else if(pop(D|s.release[j])+1>depth){
     let guard=0n,count=pop(s.release[j]);
     for(const k of ids(D&~s.release[j])){if(count>=depth)break;guard|=bit(k);count++;}
     ck(count>=depth,"depth guard");limit=Math.min(limit,count);rel|=guard;steps.push({j,kind:"depth",owners:[...ids(guard)]});
    }else{
     const id=selected.get(j);ck(id!==undefined,"missing child");
     const g=proofs[id],p=BigInt("0x"+g.pos),q=BigInt("0x"+g.neg),d=BigInt("0x"+g.rel);
     ck(!(q&s.M[j]),"child negative");pos|=p&~s.M[j];neg|=q;rel|=d&~s.release[j];limit=Math.min(limit,g.limit);steps.push({j,kind:"child",id});
    }
   }
   ck(sub(pos,P)&&!(neg&P)&&sub(rel,D),"guard transport");
   return store(P,pivot,steps,{pos,neg,rel,limit});
  }
  const result=visit(s.holes,0n,0n,[]);
  return {status:result.kind==="witness"?"WITNESS":result.kind==="refused"?"REFUSED_AT_DEPTH":"UNKNOWN",result,proofs,T};
 }
 // Set-based checker verifies the guard derivation DAG without search or bitset operations.
 function replay(C,n,X,out){
  const depth=out.T.depth;ck(Number.isInteger(depth)&&depth>=0&&depth<=n/3,"depth");
  source(C,n,X);const S=C.map(c=>new Set(c)),owner=Array(n).fill(-1),inc=new Set(X);
  for(const j of X)for(const r of C[j])owner[r]=j;
  const release=C.map(c=>new Set(c.map(r=>owner[r]).filter(j=>j>=0))),post=Array.from({length:n},(_,r)=>C.flatMap((c,j)=>!inc.has(j)&&c.includes(r)?[j]:[]));
  const union=(a,b)=>{for(const x of b)a.add(x)},minus=(a,b)=>[...a].filter(x=>!b.has(x)),same=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x)),disjoint=(a,b)=>[...a].every(x=>!b.has(x));
  const parsed=h=>new Set(ids(BigInt("0x"+h))),G=[];let edges=0;
  for(let i=0;i<out.proofs.length;i++){
   const p=out.proofs[i],r=p.r;ck(Number.isInteger(r)&&r>=0&&r<n,"pivot");
   const pos=new Set(),neg=new Set([r]),rel=new Set(owner[r]<0?[]:[owner[r]]),choices=new Set(post[r]);let limit=n/3;
   for(const e of p.steps){
    ck(choices.delete(e.j),"branch coverage");edges++;
    if(e.kind==="hit"){ck(S[e.j].has(e.row),"hit original");pos.add(e.row);}
    else if(e.kind==="depth"){
     const a=new Set(e.owners);ck(a.size===e.owners.length&&[...a].every(j=>inc.has(j)),"depth owners");
     limit=Math.min(limit,new Set([...a,...release[e.j]]).size);union(rel,a);
    }else{
     ck(e.kind==="child"&&Number.isInteger(e.id)&&e.id>=0&&e.id<i,"DAG child");
     const g=G[e.id];ck(disjoint(g.neg,S[e.j]),"negative child");
     union(pos,minus(g.pos,S[e.j]));union(neg,g.neg);union(rel,minus(g.rel,release[e.j]));limit=Math.min(limit,g.limit);
    }
   }
   ck(!choices.size&&disjoint(pos,neg),"guard totality");
   ck(same(pos,parsed(p.pos))&&same(neg,parsed(p.neg))&&same(rel,parsed(p.rel))&&p.limit===limit,"guard identity");if(p.state!==undefined){const P=parsed(p.state),D=new Set([...P].map(r=>owner[r]).filter(j=>j>=0));ck([...P].every(r=>r>=0&&r<n)&&P.size%3===0&&[...pos].every(r=>P.has(r))&&disjoint(neg,P)&&[...rel].every(j=>D.has(j)),"checkpoint state guard");}G.push({pos,neg,rel,limit});
  }
  const a=out.result;
  if(out.status==="REFUSED_AT_DEPTH"){ck(a.kind==="refused"&&G[a.id]&&G[a.id].pos.size===0&&G[a.id].rel.size===0&&G[a.id].limit>=depth,"root guard");}
  else if(out.status==="WITNESS"){
   ck(a.kind==="witness"&&a.W.length===n/3&&new Set(a.W).size===a.W.length&&new Set(a.W.flatMap(j=>C[j])).size===n,"original witness");
   ck(a.Y.length<=depth&&a.Y.every(j=>!inc.has(j))&&new Set(a.Y).size===a.Y.length&&a.Y.every(j=>a.W.includes(j))&&a.W.every(j=>inc.has(j)||a.Y.includes(j)),"exchange depth");
  }else ck(out.status==="UNKNOWN"&&a.kind==="unknown","unknown");
  return {guards:G.length,edges};
 }
 return {solve,replay};
}
module.exports=engine();
