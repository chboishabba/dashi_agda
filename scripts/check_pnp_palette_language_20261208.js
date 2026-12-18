'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Exact palette anchoring and original paid binary receiver.
function paletteAcquire(n,input,caps,M,O){
 const ck=(b,s)=>{if(!b)throw Error(s)},cap=caps.work??3e7,mem=caps.cells??5e6,B=new M.Work(cap);
 let cells=0,anchors=0,secondAnchors=0,rounds=0,removed=0,binaryFactors=0,constantComponents=0;
 const pay=k=>B.pay(k),reserve=k=>{if(!Number.isSafeInteger(k)||k<0||k>mem-cells)throw Error("palette cells");cells+=k};
 const done=(status,extra={})=>({status,work:cap-B.left,cells,anchors,secondAnchors,rounds,removed,binaryFactors,constantComponents,...extra});
 const canon=x=>{pay(1+x.length);const a=[];return x.map(v=>{let j=a.indexOf(v);if(j<0){j=a.length;a.push(v)}return j}).join("")};
 try{
  ck(Number.isSafeInteger(n)&&n>=0&&Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(mem)&&mem>=0,"limits");pay(1+n+input.length);reserve(3*n);
  const D=new Uint8Array(n).fill(7),parent=Array.from({length:n},(_,i)=>i),size=Array(n).fill(1),F=[];
  function find(i){while(i!==parent[i]){pay(1);parent[i]=parent[parent[i]];i=parent[i]}return i}
  function join(i,j){i=find(i);j=find(j);if(i===j)return;if(size[i]<size[j])[i,j]=[j,i];parent[j]=i;size[i]+=size[j]}
  for(const f of input){ck(Array.isArray(f.scope)&&Array.isArray(f.allow)&&new Set(f.scope).size===f.scope.length&&f.scope.every(i=>Number.isSafeInteger(i)&&i>=0&&i<n),"scope");
   const k=f.scope.length;if(k>6)return done("UNKNOWN",{reason:"local arity"});const A=new Set();pay(1+k);reserve(1+k);
   for(const x of f.allow){ck(x.length===k&&x.every(a=>Number.isInteger(a)&&a>=0&&a<3),"tuple");let p=canon(x);reserve(1+k);A.add(p)}
   if(!A.size)return done("EMPTY",{reason:"empty relation"});for(let j=1;j<k;j++)join(f.scope[0],f.scope[j]);F.push({scope:f.scope.slice(),A});
  }
  // A component in which every factor admits a constant tuple needs no search.
  const hard=new Set(),root=new Map();for(let i=0;i<n;i++){pay(1);let p=find(i);if(!root.has(p))root.set(p,i)}
  for(const f of F){pay(1+f.scope.length);if(f.scope.length&&!f.A.has("0".repeat(f.scope.length)))hard.add(find(f.scope[0]))}
  // Pin one arbitrary colour per connected component; this is safe ONLY
  // because every input relation is fully palette-invariant.
  const degree=Array(n).fill(0);reserve(n);for(const f of F)for(const i of f.scope){pay(1);degree[i]++}
  for(let i=0;i<n;i++){pay(1);let p=find(i);if(degree[i]>degree[root.get(p)])root.set(p,i)}
  for(const [p,i] of root){pay(1);if(hard.has(p)){D[i]=1;anchors++}else constantComponents++}
  for(let i=0;i<n;i++){pay(1);if(!hard.has(find(i)))D[i]=1}
  const firstPins=caps.anchorProof?Array.from({length:n},(_,i)=>i).filter(i=>D[i]===1):[],secondPins=[];
  if(caps.anchorProof){pay(1+n);reserve(1+n)}
  function supportFailure(reason){
   if(!caps.anchorProof)return done('EMPTY',{reason});
   // The proof route is defined for the two-stage stabilized domain path.
   const cert=require('./pnp_palette_anchor_proof_20261208.js').produce(n,input,firstPins,secondPins,compilePalette,M,B,reserve);
   return done('EMPTY',{reason,anchorProof:cert});
  }
  const incident=Array.from({length:n},()=>[]),queue=F.map((_,i)=>i),queued=new Set(queue);reserve(n+2*F.length);
  F.forEach((f,j)=>f.scope.forEach(i=>{pay(1);reserve(1);incident[i].push(j)}));
  function tuples(f,callback){const x=Array(f.scope.length).fill(0);function visit(j){pay(1);if(j===x.length){if(f.A.has(canon(x)))callback(x);return}for(let a=0;a<3;a++)if(D[f.scope[j]]>>a&1){x[j]=a;visit(j+1)}}visit(0)}
  // Exact generalized arc consistency; each removed colour has no local
  // extension in the actual current domain box. Worklist is monotone.
  let head=0;
  function propagate(){for(;head<queue.length;head++){let j=queue[head];queued.delete(j);rounds++;pay(1);const f=F[j],support=new Uint8Array(f.scope.length);let any=false;
   tuples(f,x=>{any=true;pay(x.length);x.forEach((a,k)=>support[k]|=1<<a)});
   if(!any)return "anchored local contradiction";
   for(let k=0;k<f.scope.length;k++){const i=f.scope[k],old=D[i],next=old&support[k];pay(1);if(next===old)continue;D[i]=next;removed+=Number(Boolean((old^next)&1))+Number(Boolean((old^next)&2))+Number(Boolean((old^next)&4));if(!next)return "domain contradiction";for(const t of incident[i]){pay(1);if(!queued.has(t)){queued.add(t);reserve(1);queue.push(t)}}}
  }return null;}
  let failure=propagate();if(failure)return supportFailure(failure);
  if(D.some(a=>a===7))return done("UNKNOWN",{reason:"unreduced palette"});
  if(caps.renamableHorn && caps.secondAnchor!==false){
   // After the first exact closure, the surviving transposition fixes 0
   // and swaps 1/2. Singleton 0 coordinates do not connect live fibres.
   // Refuse unexpected domains rather than assuming an unsound symmetry.
   if(D.some(a=>a!==1&&a!==6))throw Error("residual transposition invariant");
   reserve(3*n+F.length);pay(1+3*n+F.length);
   const rp=Array.from({length:n},(_,i)=>i),rs=Array(n).fill(1);
   function rf(i){while(rp[i]!==i){pay(1);rp[i]=rp[rp[i]];i=rp[i]}return i}
   function rj(i,j){i=rf(i);j=rf(j);if(i===j)return;if(rs[i]<rs[j])[i,j]=[j,i];rp[j]=i;rs[i]+=rs[j]}
   for(const f of F){pay(1+f.scope.length);const live=f.scope.filter(i=>D[i]===6);for(let j=1;j<live.length;j++)rj(live[0],live[j])}
   const roots=new Map();for(let i=0;i<n;i++)if(D[i]===6){pay(1);const p=rf(i);if(!roots.has(p)||degree[i]>degree[roots.get(p)])roots.set(p,i)}
   // Pin one reference per independent residual component. Each component
   // has its own transposition because all other scoped vertices are 0.
   for(const i of roots.values()){pay(1);D[i]=2;secondAnchors++;if(caps.anchorProof){reserve(1);secondPins.push(i)}for(const t of incident[i]){pay(1);if(!queued.has(t)){queued.add(t);reserve(1);queue.push(t)}}}
   failure=propagate();if(failure)return supportFailure("second anchor "+failure);
  }
  const values=Array.from(D,a=>[0,1,2].filter(t=>a>>t&1)),ids=new Map();for(let i=0;i<n;i++){pay(1);if(values[i].length===2)ids.set(i,ids.size+1)}
  const clauses=[],tables=[];let nonbijunctive=false;
  for(const f of F){const vars=f.scope.filter(i=>ids.has(i)),k=vars.length,R=[];tuples(f,x=>{let a=0,j=0;for(let l=0;l<x.length;l++)if(ids.has(f.scope[l])){pay(1);a|=values[f.scope[l]].indexOf(x[l])<<j++}reserve(1);R.push(a)});
   // Reuse original exact Boolean boundary compiler and paid SCC.
   if(caps.renamableHorn){pay(1+k);reserve(1+k);tables.push({vars:vars.map(i=>ids.get(i)),rows:R})}
   const C=M.portBinaryClosure(k,R,B);if(C===null){if(!caps.renamableHorn)return done("UNKNOWN",{reason:"nonbijunctive Boolean residual"});nonbijunctive=true;continue}
   binaryFactors++;for(const c of C){pay(1+c.length);reserve(1+c.length);clauses.push(c.map(l=>Math.sign(l)*ids.get(vars[Math.abs(l)-1])))}
  }
  if(nonbijunctive){
   const H=require("./pnp_renamable_horn_20261208.js").hornAcquire(ids.size,tables,M,B,reserve);
   if(H.status==="UNKNOWN"){
    if(!caps.affineResidual)return done("UNKNOWN",{reason:H.reason});
    // Literal forbidden-tuple Boolean CNF, not a pairwise approximation.
    const R=[];for(const t of tables){const allowed=new Set(t.rows);reserve(1+t.rows.length);pay(1+t.rows.length);
     for(let x=0;x<2**t.vars.length;x++){pay(1+t.vars.length);if(allowed.has(x))continue;
      const c=t.vars.map((v,j)=>x>>j&1?-v:v);reserve(1+c.length);R.push(c)}}
    // Existing exact affine-flat solver, bounded on remaining logical work.
    // Internal solver memory is not measured by palette cells; no total memory claim.
    const q=M.affineFlatSolve(ids.size,R,B.left,true,true);pay(q.work);
    // Positive replay only. Do not promote a semantic negative to anchored LRUP.
    if(q.status!=="WITNESS"){
     if(q.status==="EMPTY"&&caps.anchorProof&&caps.affineResidualProof&&caps.branchNodes>0){
      const cert=require('./pnp_palette_anchor_proof_20261208.js').produce(n,input,firstPins,secondPins,compilePalette,M,B,reserve,caps.branchNodes);
      if(cert)return done("EMPTY",{reason:"checked bounded anchored residual",anchorProof:cert});
     }
     return done("UNKNOWN",{reason:"affine residual "+q.status,affineStatus:q.status});
    }
    const w=BigInt(q.witness);pay(1+ids.size+R.reduce((a,c)=>a+1+c.length,0));
    ck(M.valid(R,w),"affine residual literal replay");
    const colour=values.map((a,i)=>a[ids.has(i)?Number(Boolean(w&(1n<<BigInt(ids.get(i)-1)))):0]);pay(1+n);
    ck(F.every(f=>f.A.has(canon(f.scope.map(i=>colour[i])))),"original affine palette replay");
    return done("WITNESS",{colour,booleanVariables:ids.size,affineResidual:q.stats});
   }
   if(H.status==="EMPTY")return done("EMPTY",{reason:"exact renamed Horn residual",horn:H});
   const colour=values.map((a,i)=>a[ids.has(i)?Number(Boolean(H.x&(1n<<BigInt(ids.get(i)-1)))):0]);pay(1+n);
   ck(F.every(f=>f.A.has(canon(f.scope.map(i=>colour[i])))),"original Horn palette replay");
   return done("WITNESS",{colour,booleanVariables:ids.size,horn:{clauses:H.clauses,orientation:H.orientation,trace:H.trace}});
  }
  const I=M.implicationChart(ids.size,clauses,B);if(I.bad)return done("EMPTY",{reason:"exact Boolean residual"});
  ck(I.binary,"binary");
  const colour=values.map((a,i)=>a[ids.has(i)?Number(Boolean(I.x&(1n<<BigInt(ids.get(i)-1)))):0]);pay(1+n);
  ck(F.every(f=>f.A.has(canon(f.scope.map(i=>colour[i])))),"original palette replay");return done("WITNESS",{colour,booleanVariables:ids.size})
 }catch(e){if(e.constructor.name==="Refusal"||e.message==="palette cells")return done("UNKNOWN",{reason:"budget"});throw e}
}

function paletteGraph(n,E,caps,M,O){
 const q=paletteAcquire(n,E.map(([u,v])=>({scope:[u,v],allow:[[0,1]]})),caps,M,O);if(q.status!=="WITNESS")return q;
 const cost=1+2*n+12*E.length,mem=2*n+E.length;if(q.work+cost>(caps.work??3e7)||q.cells+mem>(caps.cells??5e6))return {...q,status:"UNKNOWN",colour:undefined,reason:"signed replay cap"};
 const mod=x=>(x%3+3)%3,word=q.colour.flatMap(a=>a===0?[1,2]:a===1?[2,2]:[1,1]);for(const [u,v] of E)word.push(mod(q.colour[u]-q.colour[v]));const S=O.colouringSource(n,E);
 if(!word.every(a=>a===1||a===2)||!S.rows.every(row=>mod(row.reduce((s,[j,a])=>s+a*word[j],0))===0))throw Error("signed replay");return {...q,work:q.work+cost,cells:q.cells+mem,word}
}

function languageGadget(allow){
 // Relation given by canonical partition representatives, fixed arity.
 if(!allow.length)return {kind:"empty"};
 if(allow.some(a=>new Set(a).size===1||!a.length))return {kind:"constant"};
 const two=allow.find(a=>new Set(a).size===2);
 return two?{kind:"neq",pattern:two.slice(),existential:false}:{kind:"neq",pattern:allow[0].slice(),existential:true}
}

function compilePalette(n,input,B){
 const ck=(a,s)=>{if(!a)throw Error(s)},canon=x=>{B.pay(1+x.length);const names=[];return x.map(a=>{let i=names.indexOf(a);if(i<0){i=names.length;names.push(a)}return i}).join("")},F=[];
 const lit=(i,a)=>3*i+a+1;
 B.pay(1+n+input.length);
 for(let i=0;i<n;i++){B.pay(10);F.push([lit(i,0),lit(i,1),lit(i,2)]);for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)F.push([-lit(i,a),-lit(i,b)])}
 for(const f of input){const k=f.scope.length;ck(k<=6&&new Set(f.scope).size===k&&f.scope.every(i=>Number.isInteger(i)&&i>=0&&i<n),"scope");const A=new Set(f.allow.map(canon));
  for(let t=0;t<3**k;t++){B.pay(1+k);let x=Array.from({length:k},(_,i)=>Math.floor(t/3**i)%3);if(!A.has(canon(x))){B.pay(1+k);F.push(x.map((a,j)=>-lit(f.scope[j],a)))}}
 }
 return {n:3*n,F}
}
function palettePortfolio(n,input,caps,M,O,Orbit){
 let q=paletteAcquire(n,input,caps,M,O);if(q.status!=="UNKNOWN")return {...q,route:"anchor"};
 const cap=caps.work??3e7,mem=caps.cells??5e6;let a=Orbit.orbitAcquire(n,input,{...caps,work:cap-q.work,cells:mem-q.cells});
 let work=q.work+a.work,cells=q.cells+a.cells;if(a.status!=="UNKNOWN")return {...a,work,cells,route:"orbit"};
 const B=new M.Work(cap-work);try{
  if(input.some(f=>f.scope.length>6))return {status:"UNKNOWN",work,cells,reason:"CNF arity"};
  // Inventory ceiling before allocation; original M cells are not measured.
  const estimate=1+12*n+input.reduce((s,f)=>s+(1+f.scope.length)*3**f.scope.length,0);
  if(estimate>mem-cells)return {status:"UNKNOWN",work,cells,reason:"CNF inventory"};
  const S=compilePalette(n,input,B);cells+=estimate;
  const p=M.frontierLRUPSolve(S.n,S.F,B.left);B.pay(p.work);
  if(p.status==="UNKNOWN")return {status:"UNKNOWN",work:cap-B.left,cells}; // replaced below
  if(p.status==="EMPTY")return {status:"EMPTY",work:cap-B.left,cells,route:"original-LRUP",steps:p.steps.length};
  const x=BigInt(p.witness),colour=Array.from({length:n},(_,i)=>[0,1,2].find(a=>Boolean(x&(1n<<BigInt(3*i+a)))));
  const canon=x=>{B.pay(1+x.length);let names=[...new Set(x)];return x.map(a=>names.indexOf(a)).join("")};
  B.pay(n+1);if(!colour.every(a=>a!==undefined)||!input.every(f=>{let z=canon(f.scope.map(i=>colour[i]));return f.allow.some(a=>canon(a)===z)}))throw Error("original factor replay");
  return {status:"WITNESS",work:cap-B.left,cells,route:"original-LRUP",colour};
 }catch(e){if(e.constructor.name==="Refusal")return {status:"UNKNOWN",work:cap-B.left,cells,reason:"budget"};throw e}
}
function identifyFactor(f,B){
 const scope=[...new Set(f.scope)],positions=scope.map(u=>f.scope.indexOf(u)),allow=[],seen=new Set();
 B.pay(1+f.scope.length**2);
 for(const a of f.allow){
  B.pay(1+f.scope.length**2);if(!f.scope.every((u,j)=>a[j]===a[positions[scope.indexOf(u)]]))continue;
  const x=positions.map(j=>a[j]),names=[...new Set(x)],p=x.map(t=>names.indexOf(t)),k=p.join("");
  if(!seen.has(k)){seen.add(k);allow.push(p)}
 }
 return {scope,allow}
}
function gadgetGraphSource(n,E,A,B){
 const g=languageGadget(A);if(g.kind!=="neq")throw Error("not a hard relation");
 let N=n,F=[];for(const [u,v] of E){B.pay(1+g.pattern.length);const ids=[u,v,g.existential?N++:u];F.push(identifyFactor({scope:g.pattern.map(i=>ids[i]),allow:A},B))}
 return {n:N,F}
}
function campaign(M,O,Old){
 const ck=(b,s)=>{if(!b)throw Error(s)},caps={work:3e7,cells:5e6},R=[[0,0,0],[0,0,1],[0,1,0],[0,1,1],[0,1,2]],key=x=>{let a=[...new Set(x)];return x.map(v=>a.indexOf(v)).join("")};
 let masks=0,hard=0,constant=0,empty=0,graphChecks=0,random=0,admitted=0,refused=0,points=0;
 for(let mask=0;mask<32;mask++){let A=R.filter((_,i)=>mask>>i&1),G=languageGadget(A);masks++;if(G.kind==="empty"){empty++;continue}if(G.kind==="constant"){constant++;continue}hard++;
  for(let x=0;x<3;x++)for(let y=0;y<3;y++){let got=false;for(let z=0;z<3;z++){let t=G.pattern.map(i=>[x,y,z][i]);if(A.some(a=>a.join("")===key(t)))got=true}ck(got===(x!==y),"neq pp gadget")}
 }
 for(let n=1;n<=5;n++){let E=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)E.push([u,v]);for(let m=0;m<2**E.length;m++){let F=E.filter((_,j)=>m>>j&1),yes=false;for(let t=0;t<3**n;t++){let a=Array.from({length:n},(_,i)=>Math.floor(t/3**i)%3);points++;if(F.every(([u,v])=>a[u]!==a[v]))yes=true}let q=paletteGraph(n,F,caps,M,O);if(q.status!=="UNKNOWN"){ck(q.status===(yes?"WITNESS":"EMPTY"),"graph");admitted++}else refused++;graphChecks++}}
 let seed=369112,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
 for(let t=0;t<300;t++){let n=3+rnd(5),F=[];for(let j=0;j<1+rnd(10);j++){let S=new Set();while(S.size<3)S.add(rnd(n));let m=rnd(32);F.push({scope:[...S],allow:R.filter((_,i)=>m>>i&1)})}let yes=false;for(let k=0;k<3**n;k++){let a=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);points++;if(F.every(f=>f.allow.some(x=>x.join("")===key(f.scope.map(i=>a[i])))))yes=true}let q=paletteAcquire(n,F,caps,M,O);if(q.status!=="UNKNOWN"){ck(q.status===(yes?"WITNESS":"EMPTY"),"invariant factors");admitted++}else refused++;random++}
 let portfolio={anchor:0,orbit:0,"original-LRUP":0,UNKNOWN:0};for(let n=1;n<=5;n++){let E=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)E.push([u,v]);for(let m=0;m<2**E.length;m++){let A=E.filter((_,i)=>m>>i&1),F=A.map(scope=>({scope,allow:[[0,1]]}));let yes=false;for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);if(A.every(([u,v])=>x[u]!==x[v]))yes=true}let q=palettePortfolio(n,F,{...caps,width:0},M,O,Old);if(q.status!=="UNKNOWN"){ck(q.status===(yes?"WITNESS":"EMPTY"),"portfolio");portfolio[q.route]++}else portfolio.UNKNOWN++}}
 // A source whose original exact CNF fallback decides at least one case;
 // all five factors are actual graph edges or fixed masks.
 let hardGraphs=0;for(let mask=0;mask<32;mask++){let A=R.filter((_,i)=>mask>>i&1);if(languageGadget(A).kind!=="neq")continue;
 for(let n=1;n<=4;n++){let E=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)E.push([u,v]);for(let m=0;m<2**E.length;m++){let G=E.filter((_,i)=>m>>i&1),S=gadgetGraphSource(n,G,A,new M.Work(100000)),yes=false;
  for(let k=0;k<3**n;k++){let x=Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3);if(G.every(([u,v])=>x[u]!==x[v]))yes=true}
  let q=Old.orbitAcquire(S.n,S.F,{...caps,width:4});ck(q.status===(yes?"WITNESS":"EMPTY"),"actual hard source");if(yes)ck(G.every(([u,v])=>q.colour[u]!==q.colour[v]),"hard source reopening");hardGraphs++
 }}}
 let family=[];
 for(let k of [4,16,32,64]){const n=2*k+1,E=[];for(let i=1;i<n;i++)E.push([0,i]);for(let u=1;u<=k;u++)for(let v=k+1;v<n;v++)E.push([u,v]);
  let p=paletteGraph(n,E,caps,M,O),q=Old.graphOrbit(n,E,{...caps,width:3},O);ck(p.status==="WITNESS"&&q.status==="UNKNOWN","wide apex bipartite");
  let bad=paletteGraph(n,[...E,[1,2]],caps,M,O);ck(bad.status==="EMPTY","wide odd obstruction");family.push({n,edges:E.length,work:p.work,negativeWork:bad.work,anchors:p.anchors,binary:p.booleanVariables,old:q.status})
 }
 // A triangle without an apex need not shrink to two colours everywhere;
 // any refusal is UNKNOWN, never a global negative.
 const no=paletteGraph(3,[[0,1],[0,2],[1,2]],caps,M,O);ck(no.status==="WITNESS","triangle");
 ck(paletteAcquire(1,[],{...caps,work:0},M,O).status==="UNKNOWN","budget");
 return {masks,hard,constant,empty,graphChecks,random,admitted,refused,points,portfolio,hardGraphs,family}
}
module.exports={paletteAcquire,paletteGraph,languageGadget,compilePalette,palettePortfolio,identifyFactor,gadgetGraphSource,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_mixed_source_certificate_20261129.js'),require('./check_pnp_kernel_overlap_20261208.js'),require('./check_pnp_pants_orbit_elimination_20261208.js')),null,2));
