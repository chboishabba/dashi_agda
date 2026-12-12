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

 const index=(j,n)=>Number.isSafeInteger(j)&&j>=0&&j<n;
 function polynomialOK(p,n){return p instanceof Map&&[...p].every(([k,c])=>typeof k==="string"&&exp(k).length===n&&exp(k).every(v=>Number.isSafeInteger(v)&&v>=0)&&key(exp(k))===k&&[1,2].includes(c))}
 function receiptHeader(n,F,B,r){ck(Number.isSafeInteger(n)&&n>0&&Number.isSafeInteger(B)&&B>=0&&Array.isArray(F)&&F.every(p=>polynomialOK(p,n)),"source");ck(r&&["EMPTY","NO_REFUTATION_AT_CAP","UNKNOWN"].includes(r.status)&&Array.isArray(r.lines)&&Array.isArray(r.basis),"receipt header");if(r.status==="EMPTY")ck(index(r.root,r.lines.length),"root");if(r.status==="NO_REFUTATION_AT_CAP")ck(r.basis.every(j=>index(j,r.lines.length)),"basis inventory")}
 function receiptRow(n,F,a,i,quotient){ck(a&&polynomialOK(a.p,n)&&Array.isArray(a.parents)&&a.parents.every(j=>index(j,i)),"row shape");let arity={ax:0,qax:0,scale:1,add:2,mul:1,qmul:1};ck(Object.hasOwn(arity,a.rule)&&arity[a.rule]===a.parents.length,"rule arity");ck(quotient?!["ax","mul"].includes(a.rule):!["qax","qmul"].includes(a.rule),"rule system");if(a.rule==="ax"||a.rule==="qax")ck(index(a.extra,F.length),"source axiom");if(a.rule==="mul"||a.rule==="qmul")ck(index(a.extra,n),"coordinate");if(a.rule==="scale")ck([0,1,2].includes(a.extra),"field scalar")}
 function tamperCampaign(){
  let F=[add(mono([2]),mono([0])),field(1,0)],s=trim(saturate(1,F,3,100000)),q=trim(reducedSaturate(1,F,2,100000)),rejected=0;
  for(let [r,B,check] of [[s,3,replay],[q,2,replayReduced]]){
   const copy=()=>({...r,lines:r.lines.map(a=>({...a,p:new Map(a.p),parents:[...a.parents]}))});
   let edits=[z=>{z.root=z.lines.length},z=>{z.lines[0].extra=-1},z=>{z.lines[0].parents=[0]},z=>{z.lines[0].p.set("00",1)},z=>{z.lines[0].p.set("0",0.5)},z=>{z.status="SAT"},z=>{let a=z.lines.find(a=>a.rule==="scale");a.extra=0.5}];
   for(let i=0;i<edits.length;i++){
    let z=copy();edits[i](z);let refused=false;try{check(1,F,B,z)}catch(e){refused=true}ck(refused,"corruption accepted "+B+":"+i);rejected++;
   }
  }
  let bad=F.slice(0,1);let noField=trim(reducedSaturate(1,bad,2,100000));let refused=false;try{replayReduced(1,bad,2,noField)}catch(e){refused=true}ck(refused,"missing Frobenius premise");return {rejected:rejected+1,status:"PASS"}
 }

 function replay(n,F,B,r){
  receiptHeader(n,F,B,r);
  const L=r.lines;for(let i=0;i<L.length;i++){let a=L[i];receiptRow(n,F,a,i,false);let p;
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

 // Exact original signed Boolean CNF -> prime-field polynomial equations.
 // Boolean guards prohibit the third field value. Original clause order,
 // repeated literals and empty clauses are retained in the source inventory.
 function cnfSystem(n,F,cap){
  ck(Number.isSafeInteger(n)&&n>0&&Number.isSafeInteger(cap)&&cap>=0&&Array.isArray(F),"CNF parameters");
  let work=0,system=[],z=Array(n).fill(0);const stop={};
  function pay(k){if(k>cap-work)throw stop;work+=k}
  try{
   for(let i=0;i<n;i++){pay(5);let a=z.slice(),b=z.slice();a[i]=2;b[i]=1;system.push(add(mono(a),mono(b),-1),field(n,i));}
   for(let c of F){ck(Array.isArray(c),"clause");pay(1);let p=mono(z);
    for(let l of c){ck(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n,"literal");pay(1+2*p.size);
     let q=mul(p,Math.abs(l)-1);p=l>0?add(p,q,-1):q;}
    system.push(p);
   }return {status:"SYSTEM",system,work};
  }catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",work}}
 }
 function evaluate(p,x){let a=0;for(let [k,c] of p){let e=exp(k);for(let i=0;i<x.length;i++)for(let j=0;j<e[i];j++)c=mod(c*x[i]);a=mod(a+c)}return a}
 function cnfCampaign(K){
  let cases=0,points=0,empty=0,noRefutation=0,unknown=0,retained=0;
  let seed=97369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  function test(n,F){
   let C=cnfSystem(n,F,100000);ck(C.status==="SYSTEM","source admitted");let yes=false;
   for(let j=0;j<3**n;j++){let k=j,x=Array.from({length:n},()=>{let a=k%3;k=Math.floor(k/3);return a});
    let boolean=x.every(a=>a<2),bits=x.reduce((a,b,i)=>a+(b===1?1n<<BigInt(i):0n),0n);
    let wanted=boolean&&K.valid(F,bits),got=C.system.every(p=>evaluate(p,x)===0);ck(wanted===got,"original CNF source parity");yes||=wanted;points++;}
   let r=saturate(n,C.system,3,300000),t=trim(r);replay(n,C.system,3,t);if(r.status==="EMPTY"){ck(!yes,"no false EMPTY");empty++;retained+=t.lines.length;}
   else if(r.status==="NO_REFUTATION_AT_CAP")noRefutation++;else unknown++;
   cases++;
  }
  // All subsets of the eight signed 3-clauses on the same 3 variables.
  let clauses=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
  for(let i=0;i<256;i++)test(3,clauses.filter((_,j)=>i>>j&1));
  for(let n=1;n<=4;n++)for(let t=0;t<24;t++)test(n,Array.from({length:rnd(9)},()=>Array.from({length:rnd(4)},()=> (rnd(2)?1:-1)*(rnd(n)+1))));
  ck(cnfSystem(3,[[1,2,3]],1).status==="UNKNOWN","conversion cap");
  return {cases,points,empty,noRefutation,unknown,retained,status:"PASS"};
 }

 // Canonical quotient of F3[x] by x_i^3-x_i. For each coordinate
 // the high-degree unsafe output monomials have unique preimages.
 function normalize(p){let q=new Map();for(let [k,c] of p){let e=exp(k).map(v=>v===0?0:1+(v-1)%2),t=key(e),a=mod((q.get(t)||0)+c);if(a)q.set(t,a);else q.delete(t)}return q}
 function reducedSaturate(n,F,B,cap){
  ck(Number.isSafeInteger(n)&&n>0&&Number.isSafeInteger(B)&&B>=0&&Number.isSafeInteger(cap)&&cap>=0,"parameters");
  for(let p of F)ck([...p].every(([k,c])=>exp(k).length===n&&exp(k).every(v=>Number.isSafeInteger(v)&&v>=0)&&[1,2].includes(c)),"source");
  let work=0,lines=[],basis=new Map(),unsafe=Array.from({length:n},()=>new Map()),queue=[],products=0,occ=0,peak=0;const stop={};
  const pay=k=>{if(k>cap-work)throw stop;work+=k};
  function row(rule,p,parents=[],extra=null){pay(1+p.size);ck(degree(p)<=B&&eq(p,normalize(p)),"canonical cap");let id=lines.length;lines.push({rule,p,parents,extra});occ+=p.size;peak=Math.max(peak,degree(p));return id}
  function eliminate(id,b,k){let p=lines[id].p,q=lines[b].p,c=mod(-p.get(k)*q.get(k));pay(p.size+q.size);let j=row("scale",scale(q,c),[b],c);return row("add",add(p,lines[j].p),[id,j])}
  function unsafeLead(p,i){let best=null;for(let k of p.keys())if(deg(k)===B&&exp(k)[i]<2&&(best===null||k<best))best=k;return best}
  function feed(id,i){let a=id;while(lines[a].p.size){let p=lines[a].p;pay(1+p.size);let k=unsafeLead(p,i);
    if(k===null){queue.push([i,a]);return}
    let b=unsafe[i].get(k);if(b===undefined){unsafe[i].set(k,a);return}
    a=eliminate(a,b,k);
   }}
  function insert(id){while(lines[id].p.size){let p=lines[id].p;pay(1+p.size);let k=lead(p),b=basis.get(k);
    if(b!==undefined){id=eliminate(id,b,k);continue}
    if(p.get(k)!==1)id=row("scale",scale(p,p.get(k)),[id],p.get(k));
    basis.set(k,id);
    if(k!==key(Array(n).fill(0)))for(let i=0;i<n;i++)feed(id,i);
    return;
   }}
  function answer(){let id=basis.get(key(Array(n).fill(0)));return id===undefined?null:id}
  function result(status,root=null){return {status,root,lines,basis:[...basis.values()],work,rank:basis.size,products,occ,peak}}
  try{
   for(let i=0;i<F.length;i++){pay(1+F[i].size);let p=normalize(F[i]);
    // Admit only source axioms already strict-payable at B+1.
    if(degree(F[i])<=B+1&&degree(p)<=B&&p.size){insert(row("qax",p,[],i));if(answer()!==null)return result("EMPTY",answer())}}
   for(let j=0;j<queue.length;j++){let [i,id]=queue[j],p=lines[id].p;pay(1+p.size);products++;
    let q=normalize(mul(p,i));ck(degree(q)<=B,"unsafe coordinate");insert(row("qmul",q,[id],i));if(answer()!==null)return result("EMPTY",answer())}
   return result("NO_REFUTATION_AT_CAP");
  }catch(e){if(e!==stop)throw e;return result("UNKNOWN")}
 }
 // Independent replay of quotient rows and the strict B+1 payment
 // for every qax and qmul. For a closed-space result use a separate
 // unsafe-coordinate elimination for each variable on the retained basis.
 function replayReduced(n,F,B,r){
  receiptHeader(n,F,B,r);let L=r.lines;
  function payNormal(raw,want){
   ck(degree(raw)<=B+1,"strict source degree");let p=new Map(raw);
   // Replace one exponent >=3 by e-2, using a scalar monomial
   // multiple of the exact field axiom. Intermediate degrees fall.
   for(let [k,c] of [...raw]){
    // Current coefficient may differ after previous terms reduce into it.
    let e=exp(k);if(e.every(v=>v<=2))continue;
    while(e.some(v=>v>=3)){
     let i=e.findIndex(v=>v>=3),a=e.slice();a[i]-=3;
     let h=field(n,i);ck(F.some(p=>eq(p,h)),"missing field axiom");for(let j=0;j<n;j++)for(let z=0;z<a[j];z++)h=mul(h,j);
     let t=key(e),co=p.get(t)||0;if(co)p=add(p,h,-co);
     ck(degree(h)<=B+1&&degree(p)<=B+1,"strict Frobenius debt");
     e[i]-=2;
    }
   }
   ck(eq(p,want),"strict correction result")
  }
  for(let i=0;i<L.length;i++){let a=L[i];receiptRow(n,F,a,i,true);let p;
   switch(a.rule){case"qax":p=normalize(F[a.extra]);payNormal(F[a.extra],p);break;
    case"qmul":{let raw=mul(L[a.parents[0]].p,a.extra);p=normalize(raw);payNormal(raw,p);break}
    case"scale":p=scale(L[a.parents[0]].p,a.extra);break;
    case"add":p=add(L[a.parents[0]].p,L[a.parents[1]].p);break;
    default:throw Error("quotient rule")}
   ck(p&&eq(a.p,p)&&degree(p)<=B&&eq(p,normalize(p)),"literal quotient replay");
  }
  if(r.status==="EMPTY")ck(eq(L[r.root].p,mono(Array(n).fill(0))),"unit root");
  if(r.status==="NO_REFUTATION_AT_CAP"){
   let rows=r.basis.map(i=>L[i].p),pv=new Map(rows.map(p=>[lead(p),p]));
   ck(pv.size===rows.length&&rows.every(p=>p.get(lead(p))===1),"echelon");
   function contains(p){while(p.size){let k=lead(p),q=pv.get(k);if(!q)return false;p=add(p,q,-p.get(k))}return true}
   for(let p of F)if(degree(p)<=B+1&&degree(normalize(p))<=B)ck(contains(normalize(p)),"quotient axiom closure");
   for(let i=0;i<n;i++){let high=new Map();for(let p of rows){
     let q=p;while(q.size){
      let k=[...q.keys()].filter(k=>deg(k)===B&&exp(k)[i]<2).sort()[0];
      if(k===undefined){ck(contains(normalize(mul(q,i))),"quotient multiplier closure");break}
      let a=high.get(k);if(!a){high.set(k,q);break}q=add(q,a,-q.get(k)*a.get(k));
     }
    }}
   ck(!contains(mono(Array(n).fill(0))),"no quotient unit");
  }return true
 }

 // Project a strict derivation line-by-line; no fresh search or
 // quotient degree claim stronger than the original strict cap.
 function projectStrict(r){
  ck(r.status==="EMPTY","only root proof");
  return {...r,lines:r.lines.map(a=>({...a,p:normalize(a.p),rule:a.rule==="ax"?"qax":a.rule==="mul"?"qmul":a.rule}))};
 }
 function reducedCampaign(){
  let c5=Array.from({length:5},(_,i)=>[i,(i+1)%5]),myc=[...c5,...c5.flatMap(([i,j])=>[[i,j+5],[j,i+5]]),...Array.from({length:5},(_,i)=>[i+5,10])];
  let F=graph(11,myc),out=[];
  for(let B of [2,3]){let r=reducedSaturate(11,F,B,10000000),t=trim(r);replayReduced(11,F,B,t);out.push({B,status:r.status,rank:r.rank,work:r.work,lines:r.lines.length,retained:t.lines.length,occ:r.occ,retainedOccurrences:t.retainedOccurrences,products:r.products})}
  let strict=trim(saturate(11,F,4,3000000));replay(11,F,4,strict);let projected=projectStrict(strict);replayReduced(11,F,4,projected);out.push({B:4,status:projected.status,source:"strict proof projection",retained:projected.lines.length,retainedOccurrences:projected.lines.reduce((s,l)=>s+l.p.size,0)});
  let f=add(mono([2]),mono([0])),G=[f,field(1,0)],a=reducedSaturate(1,G,2,100000);ck(a.status==="EMPTY","sharp quotient refutation");replayReduced(1,G,2,trim(a));
  return {cases:out,sharpBoundary:a.status,status:"PASS"};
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
  let myc=[...c5,...c5.flatMap(([i,j])=>[[i,j+5],[j,i+5]]),...Array.from({length:5},(_,i)=>[i+5,10])];run("Grotzsch GM(5,2)",11,graph(11,myc),2);run("Grotzsch GM(5,2)",11,graph(11,myc),3,1000000);ck(run("Grotzsch GM(5,2)",11,graph(11,myc),4,3000000).status==="EMPTY","GM strict degree four");
  ck(run("budget",4,graph(4,k4),4,1).status==="UNKNOWN");
  return {cases,checks,status:"PASS"}
 }
 return {saturate,replay,trim,campaign,graph,cnfSystem,cnfCampaign,reducedSaturate,replayReduced,reducedCampaign,projectStrict,tamperCampaign};
}
if(typeof module!=="undefined"){module.exports=strictPC3();if(require.main===module)console.log(JSON.stringify({graph:module.exports.campaign(),cnf:module.exports.cnfCampaign(require("./check_pnp_mixed_source_certificate_20261129.js")),reduced:module.exports.reducedCampaign(),tamper:module.exports.tamperCampaign()},null,2));}
