"use strict";
// Johl Brown / DASHI, agent-assisted. Exact original two-payer phase contraction; local Boolean projection and classical implication SCC. No general C1 assertion.
function engine(){
 const ck=(x,m)=>{if(!x)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 function geometry(C,n,V){
  const post=Array.from({length:n},()=>[]);for(const j of V)for(const r of C[j])post[r].push(j);
  const edges=Array.from({length:C.length},()=>[]),pairRows=[];
  for(let r=0;r<n;r++)if(post[r].length===2){const [a,b]=post[r];edges[a].push(b);edges[b].push(a);pairRows.push(r);}
  const phase=Array(C.length).fill(-1),sign=Array(C.length).fill(0);let count=0,odd=false;
  for(const j of V)if(phase[j]<0){const q=[j];phase[j]=count;for(let i=0;i<q.length;i++)for(const k of edges[q[i]]){const a=q[i];if(phase[k]<0){phase[k]=count;sign[k]=sign[a]^1;q.push(k);}else if(sign[k]===sign[a])odd=true;}count++;}
  return {post,pairRows,phase,sign,count,odd};
 }
 // bit value b: a selected original column has b xor sign = 1.
 function form(g,r){const M=new Map();for(const j of g.post[r]){const p=g.phase[j],a=M.get(p)||[0,0];a[g.sign[j]^1]++;M.set(p,a);}return M;}
 function acquire(C,n,pins,bank,opt={}){
  const T={work:0,phaseCount:0,pairRows:0,phaseColumns:0,rows:0,projections:0,arcs:0,checks:0,unsupported:0},cap=opt.work??300000,stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;},out=(status,e={})=>({status,T,...e});
  try{
   const P=new Set(pins.flatMap(j=>C[j])),V=[...new Set(pins.concat(bank.filter(j=>C[j].every(r=>!P.has(r)))))].sort((a,b)=>a-b);pay(n+6*V.length);
   const g=geometry(C,n,V);T.phaseCount=g.count;T.pairRows=g.pairRows.length;T.phaseColumns=V.length;
   if(g.odd)return out("REFUSED",{cert:{kind:"odd",V,rows:g.pairRows}});
   const A=Array.from({length:2*g.count},()=>[]),R=Array.from({length:2*g.count},()=>[]),clauses=[];
   function add(r,forbid){
    const id=clauses.length;clauses.push({r,forbid});T.projections++;
    const [a,b=a]=forbid;
    for(const [u,v] of [[a,b^1],[b,a^1]]){A[u].push({v,id});R[v].push(u);T.arcs++;}
   }
   // Exact attainable sums for each local phase row. Contributions are
   // nonnegative; sums above one cannot return to the target.
   function feasible(M,fixed){
    let possible=1;
    for(const [p,a] of M){pay();let z=0;for(let b=0;b<2;b++)if(!fixed.has(p)||fixed.get(p)===b){if(a[b]<=1)z|=possible<<a[b];}possible=z&3;if(!possible)return false;}
    return !!(possible&2);
   }
   for(let r=0;r<n;r++){
    const M=form(g,r),ps=[...M.keys()];T.rows++;
    if(!feasible(M,new Map()))return out("REFUSED",{cert:{kind:"row",V,rows:[...new Set(g.pairRows.concat(r))],row:r}});
    if(ps.length>(opt.width??12)){T.unsupported++;continue;}
    for(let i=0;i<ps.length;i++)for(let b=0;b<2;b++){
     const p=ps[i],a=2*p+b;if(!feasible(M,new Map([[p,b]]))){add(r,[a]);continue;}
     for(let k=i+1;k<ps.length;k++)for(let d=0;d<2;d++){const q=ps[k];if(!feasible(M,new Map([[p,b],[q,d]])))add(r,[a,2*q+d]);}
    }
   }
   const seen=new Set(),order=[],component=Array(A.length).fill(-1);
   for(let r=0;r<A.length;r++)if(!seen.has(r)){
    const stack=[[r,0]];seen.add(r);while(stack.length){pay();const a=stack.at(-1);if(a[1]===A[a[0]].length){order.push(a[0]);stack.pop();continue;}const b=A[a[0]][a[1]++].v;if(!seen.has(b)){seen.add(b);stack.push([b,0]);}}
   }
   let groups=0;for(const r of order.reverse())if(component[r]<0){const q=[r];component[r]=groups;for(let i=0;i<q.length;i++)for(const b of R[q[i]]){pay();if(component[b]<0){component[b]=groups;q.push(b);}}groups++;}
   for(let p=0;p<g.count;p++)if(component[2*p]===component[2*p+1]){
    function path(a,b){const q=[a],prev=new Map([[a,null]]);for(let i=0;i<q.length&&!prev.has(b);i++)for(const e of A[q[i]]){pay();if(!prev.has(e.v)){prev.set(e.v,{from:q[i],id:e.id});q.push(e.v);}}ck(prev.has(b),"SCC path");const steps=[];for(let j=b;j!==a;){const e=prev.get(j);steps.push({from:e.from,to:j,clause:clauses[e.id]});j=e.from;}return steps.reverse();}
    const paths=[path(2*p,2*p+1),path(2*p+1,2*p)],rows=[...new Set(g.pairRows.concat(paths.flat().map(e=>e.clause.r)))];
    return out("REFUSED",{cert:{kind:"scc",V,rows,paths}});
   }
   const bits=range(g.count).map(p=>Number(component[2*p+1]>component[2*p])),W=V.filter(j=>(bits[g.phase[j]]^g.sign[j])===1);
   pay(3*W.length+n);T.checks+=W.length;
   if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n&&pins.every(j=>W.includes(j)))return out("WITNESS",{W});
   return out("UNKNOWN");
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"cap"});throw e;}
 }
 // Independent proof checker: reconstruct only the named original row
 // subsystem; use parity paths and explicit attainable-sum sets, not SCC.
 function verify(C,n,cert){
  const V=new Set(cert.V),rows=new Set(cert.rows);ck(V.size===cert.V.length&&rows.size===cert.rows.length&&[...V].every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&[...rows].every(r=>Number.isInteger(r)&&r>=0&&r<n),"phase scope");
  const post=Array.from({length:n},(_,r)=>cert.V.filter(j=>C[j].includes(r))),phase=new Map(),sign=new Map(),links=new Map(cert.V.map(j=>[j,[]]));
  for(const r of rows)if(post[r].length===2){const [a,b]=post[r];links.get(a).push(b);links.get(b).push(a);}
  // Producer includes every original two-payer row; preserve its canonical
  // phase numbering, even for unconstrained variables.
  let count=0,odd=false;for(const j of cert.V)if(!phase.has(j)){phase.set(j,count);sign.set(j,0);const q=[j];for(let i=0;i<q.length;i++)for(const k of links.get(q[i])){const a=q[i];if(!phase.has(k)){phase.set(k,count);sign.set(k,1-sign.get(a));q.push(k);}else if(sign.get(a)===sign.get(k))odd=true;}count++;}
  function impossible(r,forbid){
   ck(rows.has(r)&&forbid.length<=2,"phase row proof");const f=new Map(),fixed=new Map();
   for(const j of post[r]){const p=phase.get(j),b=1-sign.get(j),a=f.get(p)||[0,0];a[b]++;f.set(p,a);}
   for(const a of forbid){ck(Number.isInteger(a)&&a>=0&&a<2*count&&f.has(a>>1)&&!fixed.has(a>>1),"phase literal");fixed.set(a>>1,a&1);}
   let sums=new Set([0]);for(const [p,a] of f){const t=new Set();for(const s of sums)for(let b=0;b<2;b++)if(!fixed.has(p)||fixed.get(p)===b)t.add(s+a[b]);sums=t;}return !sums.has(1);
  }
  if(cert.kind==="odd")ck(odd,"odd proof");
  else if(cert.kind==="row")ck(!odd&&impossible(cert.row,[]),"row proof");
  else{
   ck(cert.kind==="scc"&&!odd&&cert.paths.length===2&&cert.paths.every(a=>a.length),"SCC proof");
   const [a,b]=cert.paths;ck(a[0].from===(a.at(-1).to^1)&&b[0].from===a.at(-1).to&&b.at(-1).to===a[0].from,"mutual implication");
   for(const path of cert.paths)for(let i=0;i<path.length;i++){const e=path[i],f=e.clause.forbid;ck((f.length===1||f.length===2)&&impossible(e.clause.r,f)&&f.includes(e.from)&&f.includes(e.to^1)&&(f.length===1||e.from!== (e.to^1))&&(!i||path[i-1].to===e.from),"implication proof");}
  }
  return C.flatMap((a,j)=>!V.has(j)&&a.some(r=>rows.has(r))?[j]:[]);
 }
 return {acquire,verify};
}
module.exports=engine();
