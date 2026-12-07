// Johl Brown / DASHI; literal strict PC3 rules from PEqualNP pin 4db4bf95. Degree-first echelon saturation, fail-closed cap, proof replay.
function strictPC3(){
 const mod=x=>((x%3)+3)%3, ck=(b,m)=>{if(!b)throw Error(m)}, key=e=>e.join(","), exp=k=>k.split(",").map(Number);
 const deg=k=>exp(k).reduce((a,b)=>a+b,0), degree=p=>[...p.keys()].reduce((a,k)=>Math.max(a,deg(k)),0);
 const mono=(e,c=1)=>new Map(mod(c)?[[key(e),mod(c)]]:[]);
 function add(p,q,c=1){let r=new Map(p);for(let [k,v] of q){let z=mod((r.get(k)||0)+c*v);if(z)r.set(k,z);else r.delete(k)}return r}
 const scale=(p,c)=>add(new Map(),p,c);
 const mul=(p,i)=>new Map([...p].map(([k,c])=>{let e=exp(k);e[i]++;return [key(e),c]}));
 const eq=(p,q)=>p.size===q.size&&[...p].every(([k,c])=>q.get(k)===c);
 const lead=p=>[...p.keys()].sort((a,b)=>deg(b)-deg(a)||(a<b?-1:a>b?1:0))[0];
 const field=(n,i)=>{let e=Array(n).fill(0);e[i]=3;let f=e.slice();f[i]=1;return add(mono(e),mono(f),-1)};
 function graph(n,edges){let e=Array(n).fill(0),F=Array.from({length:n},(_,i)=>field(n,i));for(let [i,j] of edges){let a=e.slice(),b=e.slice(),c=e.slice();a[i]=2;b[j]=2;c[i]=c[j]=1;F.push(add(add(add(mono(a),mono(b)),mono(c)),mono(e),-1))}return F}
 function saturate(n,F,B,cap){
  ck(Number.isSafeInteger(n)&&n>0&&Number.isSafeInteger(B)&&B>=0&&Number.isSafeInteger(cap)&&cap>=0,"parameters");
  for(let p of F)ck([...p].every(([k,c])=>exp(k).length===n&&exp(k).every(v=>Number.isSafeInteger(v)&&v>=0)&&[1,2].includes(c)),"source polynomial");
  let work=0,lines=[],basis=new Map(),queue=[],pops=0,products=0,peak=0,occ=0;const stop={};
  function pay(k){if(k>cap-work)throw stop;work+=k}
  function row(rule,p,parents=[],extra=null){pay(1+p.size);ck(degree(p)<=B,"strict cap");let id=lines.length;lines.push({rule,p,parents,extra});occ+=p.size;peak=Math.max(peak,degree(p));return id}
  function insert(id){
   let p=lines[id].p;
   while(p.size){pay(1+p.size);let k=lead(p),b=basis.get(k);
    if(b===undefined){let c=p.get(k);if(c!==1){p=scale(p,c);id=row("scale",p,[id],c)}
     basis.set(k,id);if(degree(p)<B)queue.push(id);return id;}
    let c=mod(-p.get(k)),q=lines[b].p;pay(q.size+p.size);
    let j=row("scale",scale(q,c),[b],c);p=add(p,lines[j].p);id=row("add",p,[id,j]);
   }return null
  }
  function answer(){let id=basis.get(key(Array(n).fill(0)));return id===undefined?null:id}
  function result(status,root=null){return {status,root,lines,basis:[...basis.values()],work,rank:basis.size,pops,products,peak,occ}}
  try{
   for(let i=0;i<F.length;i++){pay(1+F[i].size);if(degree(F[i])<=B){insert(row("ax",F[i],[],i));if(answer()!==null)return result("EMPTY",answer())}}
   for(let j=0;j<queue.length;j++){let id=queue[j];pops++;for(let i=0;i<n;i++){pay(1+lines[id].p.size);products++;insert(row("mul",mul(lines[id].p,i),[id],i));if(answer()!==null)return result("EMPTY",answer())}}
   return result("NO_REFUTATION_AT_CAP");
  }catch(e){if(e!==stop)throw e;return result("UNKNOWN")}
 }
 function replay(n,F,B,r){
  const L=r.lines;for(let i=0;i<L.length;i++){let a=L[i];ck(a.parents.every(j=>Number.isInteger(j)&&j>=0&&j<i),"parent order");let p;
   switch(a.rule){case"ax":p=F[a.extra];break;case"scale":p=scale(L[a.parents[0]].p,a.extra);break;case"add":p=add(L[a.parents[0]].p,L[a.parents[1]].p);break;case"mul":p=mul(L[a.parents[0]].p,a.extra);break;default:throw Error("rule")}
   ck(p&&eq(a.p,p)&&degree(p)<=B,"literal replay");
  }
  if(r.status==="EMPTY")ck(eq(L[r.root].p,mono(Array(n).fill(0))),"unit root");
  if(r.status==="NO_REFUTATION_AT_CAP"){
   const basis=r.basis.map(i=>L[i].p),pivots=new Map(basis.map(p=>[lead(p),p]));
   ck(pivots.size===basis.length&&basis.every(p=>p.get(lead(p))===1),"echelon");
   function contains(p){while(p.size){let k=lead(p),b=pivots.get(k);if(!b)return false;p=add(p,b,-p.get(k))}return true}
   ck(F.filter(p=>degree(p)<=B).every(contains),"axiom closure");
   for(let p of basis.filter(p=>degree(p)<B))for(let i=0;i<n;i++)ck(contains(mul(p,i)),"multiplication closure");
   ck(!contains(mono(Array(n).fill(0))),"no unit in closed space");
  }return true
 }

 // Only ancestry of the unit or the final certified basis is retained.
 // Search work is unchanged; publication proof size is counted separately.
 function trim(r){
  const roots=r.status==="EMPTY"?[r.root]:r.status==="NO_REFUTATION_AT_CAP"?r.basis:[];
  const seen=new Set(),stack=[...roots];
  while(stack.length){let id=stack.pop();if(seen.has(id))continue;seen.add(id);stack.push(...r.lines[id].parents)}
  const ids=[...seen].sort((a,b)=>a-b),remap=new Map(ids.map((id,j)=>[id,j]));
  const lines=ids.map(i=>({...r.lines[i],parents:r.lines[i].parents.map(j=>remap.get(j))}));
  return {...r,lines,root:r.status==="EMPTY"?remap.get(r.root):null,basis:r.status==="NO_REFUTATION_AT_CAP"?r.basis.map(i=>remap.get(i)):[],
   retainedOccurrences:lines.reduce((a,l)=>a+l.p.size,0),searchLines:r.lines.length};
 }
 function campaign(){
  let cases=[],checks=0;function run(name,n,F,B,cap=3000000){let r=saturate(n,F,B,cap);replay(n,F,B,r);let t=trim(r);replay(n,F,B,t);checks++;cases.push({name,n,B,status:r.status,rank:r.rank,lines:r.lines.length,work:r.work,products:r.products,occ:r.occ,retained:t.lines.length,retainedOccurrences:t.retainedOccurrences});return r}
  let f=add(mono([2]),mono([0])),F=[f,field(1,0)];ck(run("Frobenius boundary",1,F,2).status==="NO_REFUTATION_AT_CAP");ck(run("Frobenius boundary",1,F,3).status==="EMPTY");
  // Cancellation is essential: both degree-two axioms produce a degree-one line.
  let g=[add(mono([2]),mono([1])),add(mono([2]),mono([0]))];ck(run("cancel high terms",1,g,2).status==="EMPTY");
  let k4=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)k4.push([i,j]);
  for(let B=2;B<=5;B++){let r=run("K4",4,graph(4,k4),B);if(r.status==="EMPTY")break}
  let c5=Array.from({length:5},(_,i)=>[i,(i+1)%5]);
  run("C5",5,graph(5,c5),3);run("C5",5,graph(5,c5),4);
  let wheel=[...c5,...Array.from({length:5},(_,i)=>[i,5])];for(let B=2;B<=4;B++){let r=run("odd wheel",6,graph(6,wheel),B);if(r.status==="EMPTY")break}
  let myc=[...c5,...c5.flatMap(([i,j])=>[[i,j+5],[j,i+5]]),...Array.from({length:5},(_,i)=>[i+5,10])];run("Grotzsch GM(5,2)",11,graph(11,myc),2);run("Grotzsch GM(5,2)",11,graph(11,myc),3,1000000);
  ck(run("budget",4,graph(4,k4),4,1).status==="UNKNOWN");
  return {cases,checks,status:"PASS"}
 }
 return {saturate,replay,trim,campaign,graph};
}
if(typeof module!=="undefined"){module.exports=strictPC3();if(require.main===module)console.log(JSON.stringify(module.exports.campaign(),null,2));}
