// Section83: guarded time-indexed exact Boolean observer, original tape semantics.
// Ordered decision DAG is a consumer chart, not a replacement for the history.
// Explicit source guard edges and signed anchor corrections retained.
function kernel(){
 const ck=(v,m)=>{if(!v)throw Error(m||"check")};
 class Refusal extends Error{}
 function observe(M,N,T,cap=10000000){
  let work=0,peak=1,merges=0,zeroEdges=0,trace=[],arena=[null,null],unique=new Map(),memo=new Map();
  const pay=(k=1)=>{ck(Number.isSafeInteger(k)&&k>=0);if(work+k>cap)throw new Refusal("work");work+=k};
  function node(i,l,r){pay();if(l===r)return l;let k=i+":"+l+":"+r;if(unique.has(k))return unique.get(k);let id=arena.length;arena.push([i,l,r]);unique.set(k,id);return id}
  const v=i=>node(i,0,1);
  function ite(c,a,b){
   pay();if(c===0)return b;if(c===1||a===b)return a;if(a===1&&b===0)return c;
   let k=c+":"+a+":"+b;if(memo.has(k))return memo.get(k);
   let i=Math.min(...[c,a,b].map(x=>x<2?Infinity:arena[x][0]));
   let co=(x,j)=>x>=2&&arena[x][0]===i?arena[x][j]:x;
   let r=node(i,ite(co(c,1),co(a,1),co(b,1)),ite(co(c,2),co(a,2),co(b,2)));memo.set(k,r);return r
  }
  const and=(a,b)=>ite(a,b,0),or=(a,b)=>ite(a,1,b),not=a=>ite(a,0,1);
  const key=(q,h,p)=>q+":"+h+":"+p;
  // Cell pair [present,one], one is meaningful only on present fibre.
  const cell=(s,h)=>s.mem.get(h)??[0,0];
  let live=new Map([[key(0,0,0),{q:0,h:0,p:0,g:1,mem:new Map()}]]),reject=0,accept=0,time=0;
  const result=(status,reason)=>({status,reason,N,T,time,work,peak,merges,zeroEdges,arena,trace,reject,accept,live:[...live].map(([id,z])=>({id,guard:z.g})),complete:live.size===0});
  try{
   for(;time<T&&live.size;time++){
    const next=new Map(),edges=[];let nr=reject,na=accept,layerMerges=0,layerZero=0;
    function join(id,g,q,h,p,mem){
     pay(1+mem.size);if(!next.has(id)){next.set(id,{q,h,p,g,mem});return}
     let s=next.get(id);ck(and(s.g,g)===0,"disjoint guard");layerMerges++;
     let K=new Set([...s.mem.keys(),...mem.keys()]),D=new Map();
     for(let j of K){pay();let a=s.mem.get(j)??[0,0],b=mem.get(j)??[0,0];let c=[ite(g,b[0],a[0]),ite(g,b[1],a[1])];if(c[0]!==0)D.set(j,c)}
     next.set(id,{q,h,p,g:or(s.g,g),mem:D});
    }
    for(const [from,s] of live){
     let [present,one]=cell(s,s.h),reads=M.read(s.q),p1=s.p+Number(reads&&s.p<N);
     let inputs=reads&&s.p<N?[[0,not(v(s.p))],[1,v(s.p)]]:[[2,1]];
     let values=[[0,and(present,not(one))],[1,and(present,one)],[2,not(present)]],cover=0;
     for(let [x,ig] of inputs)for(let [a,ag] of values){
      pay();let g=and(s.g,and(ig,ag));
      if(g===0){edges.push({from,guard:0,input:x,read:a,zero:true});layerZero++;continue}
      ck(and(cover,g)===0,"local overlap");cover=or(cover,g);
      let [q,w,d]=M.step(s.q,a,x);ck(Number.isSafeInteger(q)&&q>=-2&&[0,1,2].includes(w)&&[-1,0,1].includes(d),"transition");
      let h=Math.max(0,s.h+d),to=key(q,h,p1);
      pay(1+s.mem.size);let mem=new Map(s.mem);if(w===2)mem.delete(s.h);else mem.set(s.h,[1,w]);
      if(q===-2){ck(and(nr,g)===0,"reject overlap");nr=or(nr,g)}
      else if(q===-1){ck(and(na,g)===0,"accept overlap");na=or(na,g)}
      else join(to,g,q,h,p1,mem);
      edges.push({from,to,guard:g,input:x,read:a,write:w,head:s.h,nextHead:h,nextPosition:p1,q,nextCell:w});
     }
     ck(cover===s.g,"local cover");
    }
    let all=or(nr,na);ck(and(nr,na)===0,"terminal overlap");
    for(let s of next.values()){ck(and(all,s.g)===0,"partition overlap");all=or(all,s.g)}
    ck(all===1,"partition total");
    pay(1+edges.length+next.size);
    trace.push({time,edges,live:[...next].map(([id,z])=>({id,guard:z.g})),reject:nr,accept:na});
    live=next;reject=nr;accept=na;merges+=layerMerges;zeroEdges+=layerZero;peak=Math.max(peak,live.size);
   }
   return result(live.size?"UNRESOLVED":"EXACT",live.size?"horizon":null)
  }catch(e){if(e instanceof Refusal)return result("UNRESOLVED","work");throw e}
 }
 function evaluate(A,id,bit){while(id>1){let [i,l,r]=A[id];id=bit(i)?r:l}return id}
 // Minimum Hamming repair relative to a declared base. DAG node cost is
 // independent of skipped coordinates, which stay at the base.
 function repair(A,root,N,anchor,cap=1000000){
  let work=0;const pay=()=>{if(++work>cap)throw new Refusal("repair cap")};
  let C=new Map([[0,Infinity],[1,0]]),choice=new Map();
  function solve(id){pay();if(C.has(id))return C.get(id);let [i,l,r]=A[id],b=anchor(i);ck(i<N&&[0,1].includes(b));let a=solve(l)+b,c=solve(r)+1-b;let z=a<c?0:c<a?1:b;choice.set(id,z);let s=Math.min(a,c);C.set(id,s);return s}
  try{let cost=solve(root);if(!Number.isFinite(cost))return {status:"EMPTY",work};
   let patch=[],id=root;while(id>1){pay();let [i,l,r]=A[id],b=anchor(i),z=choice.get(id);if(z!==b)patch.push([i,z-b]);id=z?r:l}
   ck(id===1&&patch.length===cost);return {status:"WITNESS",cost,patch,work}
  }catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",work:cap};throw e}
 }
 // B2 address circuit, shared NOT, free constants; anchor chosen from explicit
 // constant/alternating source charts. XOR via (a OR b) AND NOT(a AND b).
 function compile(N,name,patch){
  const n=Math.log2(N);ck(Number.isInteger(n)&&n>=1);const G=[],emit=(op,a,b)=>{G.push([op,a,b]);return n+G.length-1},neg=new Map();
  const not=a=>{if(a===-1)return -2;if(a===-2)return -1;if(!neg.has(a))neg.set(a,emit("not",a,a));return neg.get(a)};
  const and=(a,b)=>a===-1||b===-1?-1:a===-2?b:b===-2?a:emit("and",a,b);
  const or=(a,b)=>a===-2||b===-2?-2:a===-1?b:b===-1?a:emit("or",a,b);
  const anchor=i=>name==="zero"?0:name==="one"?1:name==="alternating"?i%2:1-i%2;
  let base=name==="zero"?-1:name==="one"?-2:name==="alternating"?0:not(0),mask=-1;
  for(let [i,d] of patch){ck(i>=0&&i<N&&d===1-2*anchor(i));let a=-2;for(let j=0;j<n;j++)a=and(a,i>>j&1?j:not(j));mask=or(mask,a)}
  let out=and(or(base,mask),not(and(base,mask)));
  const bit=i=>{const a=Array.from({length:n},(_,j)=>i>>j&1),get=x=>x===-1?0:x===-2?1:a[x];for(let [op,u,v] of G)a.push(op==="not"?1-get(u):op==="and"?get(u)&get(v):get(u)|get(v));return get(out)};
  return {gates:G,out,bit,anchor};
 }
 function replay(M,tape,Z,bit){
  let r=tape.run(M,bit,Z.N,Z.T),mem=new Map(),count=0;
  for(let L of Z.trace){if(L.time>=r.rows.length-1)break;
   const [t,h,p,q]=r.rows[L.time],from=keyLocal(q,h,p),[t1,h1,p1,q1]=r.rows[L.time+1];
   const E=L.edges.filter(e=>e.from===from&&evaluate(Z.arena,e.guard,bit));ck(E.length===1,"path uniqueness");let e=E[0],x=M.read(q)&&p<Z.N?bit(p):2,a=mem.get(h)??2,[qq,w,d]=M.step(q,a,x);
   ck(e.input===x&&e.read===a&&e.write===w&&e.to===keyLocal(q1,h1,p1)&&qq===q1&&Math.max(0,h+d)===h1,"source replay");mem.set(h,w);count++;
  }
  const terminal=r.rows.at(-1)[3],a=evaluate(Z.arena,Z.accept,bit),b=evaluate(Z.arena,Z.reject,bit);
  if(r.rows.length-1<=Z.time){ck(a===Number(terminal===-1)&&b===Number(terminal===-2),"terminal")}
  return {terminal,steps:r.rows.length-1,checked:count};
 }
 const keyLocal=(q,h,p)=>q+":"+h+":"+p;
 // Proof-status readout, not a dialectical role or geometric reflection.
 function readout(Z){return Z.reject!==0?1:Z.complete?-1:0}
 // Explicit chart challenge retains prior failed evidence. An ANF refusal
 // changes the observation chart, never asserts an opposite verdict.
 function reopen(M,N,T,anf,cap,degree=3){
  const first=anf(M,N,T,degree,Math.floor(cap/2));
  const Z=observe(M,N,T,cap-first.work);
  return {prior:first,challenge:{coordinate:first.status==="EXACT"?"consumer-audit":"guarded-path",reason:first.reason,sourceHorizon:T},current:Z,verdict:readout(Z),work:first.work+Z.work};
 }
 return {observe,evaluate,repair,compile,replay,readout,reopen};
}
if(typeof module!=="undefined")module.exports=kernel;
