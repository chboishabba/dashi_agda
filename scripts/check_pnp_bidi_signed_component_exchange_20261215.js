"use strict";
// Johl Brown / DASHI, agent-assisted. Extends original rooted one-deficit exchange and collective release to signed anchor defects; no C1 assertion.
function engine(Phase){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i),ids=function*(b){while(b){const t=b&-b;yield t.toString(2).length-1;b^=t;}},mask=a=>a.reduce((s,i)=>s|bit(i),0n),hex=b=>b.toString(16),pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;};
 function geometry(C,n,Y){
  ck(Number.isInteger(n)&&n>0&&n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source");
  ck(new Set(Y).size===Y.length&&Y.every(j=>Number.isInteger(j)&&j>=0&&j<C.length),"anchor");
  const H=mask(Y),M=C.map(mask),post=Array.from({length:n},()=>[]),owners=Array.from({length:n},()=>[]);
  for(let j=0;j<C.length;j++)for(const r of C[j]){post[r].push(j);if(H&bit(j))owners[r].push(j);}
  const B=C.map(a=>mask([...new Set(a.flatMap(r=>owners[r]))]));
  return {H,M,post,owners,B};
 }
 function solve(C,n,Y,opt={}){
  const {H,M,post,owners,B}=geometry(C,n,Y),cap=opt.nodes??10000,workCap=opt.work??2000000,cores=opt.cores??[],E=cores.map(c=>Phase.verify(C,n,c)),proof=[],cache=new Map(),stop=Symbol(),words=1+Math.ceil(C.length/32),T={nodes:0,work:0,choices:0,forced:0,forward:0,backward:0,demandBranches:0,demandChecks:0,cacheHits:0,proofNodes:0,maxRelease:0,maxIntroduced:0,bestDefect:n,cap,workCap};
  const charge=(a=1)=>{if(a>workCap-T.work)throw stop;T.work+=a;};
  const store=(A,D,k,node)=>{charge(words);const i=proof.length;proof.push({A:hex(A),D:hex(D),...node});cache.set(k,i);T.proofNodes++;return i;};
  let W=null;
  function visit(A,D,P){
   const key=hex(A)+":"+hex(D);if(cache.has(key)){T.cacheHits++;return cache.get(key);}
   if(T.nodes>=cap)throw stop;T.nodes++;charge(1);T.maxRelease=Math.max(T.maxRelease,pop(D));T.maxIntroduced=Math.max(T.maxIntroduced,pop(A));
   let best=null,defect=0;
   // Original current count from fixed added columns and remaining anchor.
   for(let r=0;r<n;r++){
    charge(1+owners[r].length);const live=owners[r].filter(j=>!(D&bit(j))),count=live.length+Number(!!(P&bit(r)));
    if(count===1)continue;defect+=Math.abs(count-1);
    let q;
    if(count>1){ck(!(P&bit(r)),"added disjoint from retained");q={kind:"remove",r,js:live};}
    else {const js=[];for(const j of post[r]){charge();if(!(H&bit(j))&&!(P&M[j]))js.push(j);}q={kind:"add",r,js};}
    if(!best||q.js.length<best.js.length)best=q;
   }
   T.bestDefect=Math.min(T.bestDefect,defect);
   if(!defect){W=[...ids((H&~D)|A)];ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"original cover");return -1;}
   // A necessary original payment with no remaining anchor payer and no
   // already chosen introduced payer must select a compatible exterior.
   // This is the backward-to-forward requirement in the same state.
   if(opt.useCores!==false&&best.js.length>1){
    const limit=Math.min(E.length,opt.coreLimit??32);
    for(let i=0;i<limit;i++){T.demandChecks++;const e=E[i];charge(1+e.length);
     if(e.some(j=>((H&~D)|A)&bit(j)))continue;
     const js=e.filter(j=>!(H&bit(j))&&!(P&M[j]));
     if(js.length<best.js.length){best={kind:"demand",ref:i,js};if(js.length<=1)break;}
    }
   }
   const children=[];
   if(best.js.length===1)T.forced++;
   if(best.kind==="remove")T.backward++;else if(best.kind==="add")T.forward++;else T.demandBranches++;
   // Prefer few new releases, then the existing alternative anchor hint.
   const hint=opt.hintSet??new Set(opt.hint??[]),hash=j=>Math.imul((j+1)^(opt.seed??369),0x9e3779b1)>>>0;
   best.js.sort((a,b)=>best.kind==="remove"?hash(a)-hash(b):pop(B[a]&~D)-pop(B[b]&~D)||Number(!hint.has(a))-Number(!hint.has(b))||hash(a)-hash(b));
   for(const j of best.js){T.choices++;charge(words);const z=best.kind==="remove"?visit(A,D|bit(j),P):visit(A|bit(j),D|B[j],P|M[j]);if(z===-1)return -1;children.push({j,id:z});}
   const {js,...label}=best;return store(A,D,key,{...label,children});
  }
  try{const root=visit(0n,0n,0n);return W?{status:"WITNESS",W,cores,proof,T}:{status:"REFUSED",root,cores,proof,T};}
  catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",root:null,cores,proof,T};}
 }
 // Independent replay checks original sets, not masks or search order.
 function replay(C,n,Y,out){
  geometry(C,n,Y);const H=new Set(Y),E=out.cores.map(c=>Phase.verify(C,n,c)),DAG=[],valid=j=>Number.isInteger(j)&&j>=0&&j<C.length,eq=(a,b)=>a.size===b.size&&[...a].every(j=>b.has(j));
  let alternatives=0;
  for(const p of out.proof){
   ck(typeof p.A==="string"&&typeof p.D==="string"&&/^[0-9a-f]+$/.test(p.A)&&/^[0-9a-f]+$/.test(p.D),"state");
   const A=new Set(ids(BigInt("0x"+p.A))),D=new Set(ids(BigInt("0x"+p.D)));
   ck([...A].every(j=>valid(j)&&!H.has(j))&&[...D].every(j=>H.has(j)),"state scope");
   const added=new Set();for(const j of A)for(const r of C[j]){ck(!added.has(r),"introduced disjoint");added.add(r);}
   const live=Y.filter(j=>!D.has(j));ck(live.every(j=>C[j].every(r=>!added.has(r))),"forced blocker release");
   const active=new Set([...live,...A]),count=Array(n).fill(0);for(const j of active)for(const r of C[j])count[r]++;
   const compatible=j=>!H.has(j)&&C[j].every(r=>!added.has(r));let js;
   if(p.kind==="remove"){ck(Number.isInteger(p.r)&&p.r>=0&&p.r<n&&count[p.r]>1,"surplus");js=live.filter(j=>C[j].includes(p.r));}
   else if(p.kind==="add"){ck(Number.isInteger(p.r)&&p.r>=0&&p.r<n&&count[p.r]===0,"deficit");js=C.flatMap((a,j)=>a.includes(p.r)&&compatible(j)?[j]:[]);}
   else {ck(p.kind==="demand"&&Number.isInteger(p.ref)&&p.ref>=0&&p.ref<E.length&&E[p.ref].every(j=>!active.has(j)),"necessary payment scope");js=E[p.ref].filter(compatible);}
   ck(Array.isArray(p.children)&&eq(new Set(p.children.map(c=>c.j)),new Set(js))&&p.children.length===js.length,"all original alternatives");
   for(const c of p.children){alternatives++;ck(Number.isInteger(c.id)&&c.id>=0&&c.id<DAG.length,"earlier child");const q=DAG[c.id],a=new Set(A),d=new Set(D);
    if(p.kind==="remove")d.add(c.j);else{a.add(c.j);for(const k of Y)if(C[k].some(r=>C[c.j].includes(r)))d.add(k);}
    ck(eq(a,q.A)&&eq(d,q.D),"exact child transition");
   }DAG.push({A,D});
  }
  if(out.status==="REFUSED")ck(Number.isInteger(out.root)&&out.root>=0&&out.root<DAG.length&&!DAG[out.root].A.size&&!DAG[out.root].D.size,"empty root");
  else if(out.status==="WITNESS"){const W=out.W;ck(W.length===n/3&&new Set(W).size===W.length&&W.every(valid)&&new Set(W.flatMap(j=>C[j])).size===n,"witness");}
  else ck(out.status==="UNKNOWN"&&out.root===null,"cap");
  return {nodes:DAG.length,alternatives,cores:E.length};
 }
 // Reconstruct components of the symmetric difference by original rows.
 function component(C,n,Y,W){
  geometry(C,n,Y);ck(W.length===n/3&&new Set(W).size===W.length&&W.every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&new Set(W.flatMap(j=>C[j])).size===n,"target");
  const h=new Set(Y),w=new Set(W),diff=[...Y.filter(j=>!w.has(j)),...W.filter(j=>!h.has(j))],post=Array.from({length:n},()=>[]),seen=new Set(),counts=Array(n).fill(0);
  for(const j of Y)for(const r of C[j])counts[r]++;
  for(const j of diff)for(const r of C[j])post[r].push(j);
  const pieces=[];
  for(const j of diff)if(!seen.has(j)){const q=[j],rows=new Set();seen.add(j);
   for(let i=0;i<q.length;i++)for(const r of C[q[i]]){rows.add(r);for(const k of post[r])if(!seen.has(k)){seen.add(k);q.push(k);}}
   const remove=q.filter(j=>h.has(j)),add=q.filter(j=>w.has(j)),debt=[...rows].reduce((s,r)=>s+1-counts[r],0);
   ck(3*(add.length-remove.length)===debt,"component balance");
   pieces.push({remove,add,rows:[...rows],defects:[...rows].filter(r=>counts[r]!==1),debt});
  }
  const active=pieces.filter(a=>a.defects.length),remove=new Set(active.flatMap(a=>a.remove)),Z=Y.filter(j=>!remove.has(j)).concat(active.flatMap(a=>a.add));
  ck(Z.length===n/3&&new Set(Z.flatMap(j=>C[j])).size===n,"neutral deletion");
  return {pieces,active:active.length,W:Z};
 }
 return {solve,replay,component};
}
module.exports={engine};
