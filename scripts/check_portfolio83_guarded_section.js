// Johl Brown / DASHI, ChatGPT-assisted. Classical GF2 elimination, syndrome DP and exact cover branching. Source donor #1548 2a863f4c and pass82 generator/retained origins. Independent rank-grown bank, not specialist bundle.
function source(){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set;for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}if(!block)throw Error("source");for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}if(n===192&&d===9&&t===1)return C}
}

function suite(L,R){
 const ok=(x,m)=>{if(!x)throw Error(m)},mask=c=>c.reduce((z,r)=>z|(1n<<BigInt(r)),0n),pop=x=>{let k=0;while(x){x&=x-1n;k++}return k};
 function geometry(C,n,X){let U=X.reduce((z,j)=>z|mask(C[j]),0n),forms=[];for(let r=0;r<n;r++)if(!(U>>BigInt(r)&1n))forms.push(1n<<BigInt(r));let h=forms.length;for(let j of X)for(let r of C[j].slice(1))forms.push(mask([C[j][0],r]));let V=C.map(c=>forms.reduce((z,f,i)=>z|(BigInt(pop(f&mask(c))%2)<<BigInt(i)),0n));return {V,b:(1n<<BigInt(h))-1n,d:forms.length}}
 function red(v,D){for(let i=D.length-1;i>=0;i--)if(D[i]&&(v>>BigInt(i)&1n))v^=D[i];return v}
 function ins(v,D){v=red(v,D);if(!v)return false;let i=v.toString(2).length-1;D[i]=v;return true}
 function quotient(C,n,X,B){let g=geometry(C,n,X),D=Array(g.d).fill(0n);for(let j of B)ins(g.V[j],D);let free=D.flatMap((v,i)=>v?[]:[i]);function q(v){v=red(v,D);return free.reduce((z,p,i)=>z|((Number(v>>BigInt(p)&1n))<<i),0)}ok(free.length<=15,"bounded quotient");return {q:g.V.map(q),b:q(g.b),d:free.length}}
 function tables(q,cols,d){let N=1<<d,m=cols.length,T=Array.from({length:m+1},()=>new Int16Array(N).fill(30000));T[m][0]=0;for(let i=m-1;i>=0;i--)for(let s=0;s<N;s++)T[i][s]=Math.min(T[i+1][s],1+T[i+1][s^q[cols[i]]]);return T}
 function sections(C,O,Q,limit,kmax,accept,cap){let T=tables(Q.q,O,Q.d),M=C.map(mask),cnt={nodes:0,dpPrunes:0,conflicts:0,sections:0,cap:false},Y=[],found=null;
  function rec(i,s,used,k){if(cnt.nodes>=cap){cnt.cap=true;return false}cnt.nodes++;if(T[i][s]>k){cnt.dpPrunes++;return false}if(!k){if(s===0){cnt.sections++;if(accept(Y.slice())){found=Y.slice();return true}if(cnt.sections>=limit){cnt.cap=true;return false}}return false}
   for(let j=i;j<O.length;j++){let x=O[j];if(T[j+1][s^Q.q[x]]>k-1){cnt.dpPrunes++;continue}if(used&M[x]){cnt.conflicts++;continue}Y.push(x);if(rec(j+1,s^Q.q[x],used|M[x],k-1))return true;Y.pop();if(cnt.cap)return false}return false}
  let min=T[0][Q.b],last=null;for(let k=min;k<=kmax;k++){last=k;if(rec(0,Q.b,0n,k)||cnt.cap)break}return {min,last,found,...cnt}
 }
 function guardedPredecessor(C,n,B,Y,cap){
 const bit=j=>1n<<BigInt(j),ids=x=>{let a=[];for(let j=0;j<C.length;j++)if(x&bit(j))a.push(j);return a};
 let M=C.map(mask),U=(1n<<BigInt(n))-1n;for(let j of Y){ok((U&M[j])===M[j],"pins");U^=M[j]}
 let post=Array.from({length:n},(_,r)=>C.reduce((a,c,j)=>c.includes(r)?a|bit(j):a,0n)),conf=M.map((m,j)=>C[j].reduce((a,r)=>a|post[r],0n)),bm=B.reduce((a,j)=>a|bit(j),0n),ym=Y.reduce((a,j)=>a|bit(j),0n),nodes=0,D=new Map(),records=[],W=null;
 function rec(u,S){if(nodes>=cap)return null;nodes++;if(!u){W=Y.concat(S);return true}if(D.has(u))return false;let r=-1,opts=null;for(let i=0;i<n;i++)if(u&bit(i)){let a=ids(post[i]&bm).filter(j=>(M[j]&u)===M[j]);if(opts===null||a.length<opts.length){opts=a;r=i}if(!a.length)break}
  let E=post[r];for(let j of opts){let v=rec(u^M[j],S.concat(j));if(v!==false)return v;E=(E&~bit(j))|(D.get(u^M[j])&~conf[j])}D.set(u,E);records.push([u,r,E]);return false}
 let v=rec(U,[]),guard=null,checks=0;if(W){let a=W.flatMap(j=>C[j]).sort((a,b)=>a-b);ok(a.length===n&&a.every((r,i)=>r===i),"original witness")}
 // Independent proof replay in postorder; reconstruct original incidence and demand.
 let F=new Map();for(let [u,r,e] of records){ok(u!==0n&&Boolean(u&bit(r))&&!F.has(u),"record");let E=post[r];for(let j of B)if(C[j].includes(r)&&(M[j]&u)===M[j]){checks++;let h=F.get(u^M[j]);ok(h!==undefined,"missing proof child");E=(E&~bit(j))|(h&~conf[j])}ok(E===e,"independent lift");F.set(u,E)}
 if(v===false){let E=F.get(U);ok(E!==undefined&&!(E&ym),"root demand");let todo=ids(E&bm);let K=[];for(let j of Y){if(todo.some(k=>M[k]&M[j])){K.push(j);todo=todo.filter(k=>!(M[k]&M[j]))}}ok(!todo.length,"complete blockers");for(let j of K.slice())if(ids(E&bm).every(k=>K.some(h=>h!==j&&(M[k]&M[h]))))K=K.filter(h=>h!==j);
  let positive=ids(E&~bm),negative=K;ok(positive.every(j=>!Y.includes(j))&&negative.every(j=>Y.includes(j)),"violated guard");guard={positive,negative}}
 return {status:v===true?"WITNESS":v===false?"REFUSED":"UNKNOWN",nodes,W,guard,records:records.length,checks}
}
function predecessor(C,n,B,Y,cap){let M=C.map(mask),U=(1n<<BigInt(n))-1n;for(let j of Y){ok((U&M[j])===M[j],"disjoint pins");U^=M[j]}let post=Array.from({length:n},(_,r)=>B.filter(j=>C[j].includes(r))),nodes=0,dead=new Set(),W=null;function rec(u,S){if(nodes>=cap)return null;nodes++;if(!u){W=Y.concat(S);return true}if(dead.has(u))return false;let opts=null;for(let r=0;r<n;r++)if(u>>BigInt(r)&1n){let a=post[r].filter(j=>(M[j]&u)===M[j]);if(opts===null||a.length<opts.length)opts=a;if(!a.length)break}for(let j of opts){let v=rec(u^M[j],S.concat(j));if(v!==false)return v}dead.add(u);return false}let v=rec(U,[]);if(W){let a=W.flatMap(j=>C[j]).sort((a,b)=>a-b);ok(a.length===n&&a.every((r,i)=>r===i),"original cover")}return {status:v===true?"WITNESS":v===false?"REFUSED":"UNKNOWN",nodes,W}}
 let seed=83369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},controls={sources:0,subsets:0,sections:0,witness:0,refused:0,relaxGap:0};
 for(let k=0;k<500;k++){let n=3+3*rng(3),C=Array.from({length:1+rng(12)},()=>{let a=[];while(a.length<3){let x=rng(n);if(!a.includes(x))a.push(x)}return a}),X=[],U=0n;C.forEach((c,j)=>{if(rng(2)&&!(U&mask(c))){X.push(j);U|=mask(c)}});let B=C.map((_,j)=>j).filter(j=>X.includes(j)||rng(2)),O=C.map((_,j)=>j).filter(j=>!B.includes(j)),Q=quotient(C,n,X,B),best=Infinity,full=Infinity;for(let s=0;s<(1<<O.length);s++){controls.subsets++;let u=0n,q=0,Y=[],valid=true;O.forEach((j,i)=>{if(s>>i&1){if(u&mask(C[j]))valid=false;u|=mask(C[j]);q^=Q.q[j];Y.push(j)}});if(valid&&q===Q.b){best=Math.min(best,Y.length);if(predecessor(C,n,B,Y,100000).status==="WITNESS")full=Math.min(full,Y.length)}}
 let z=sections(C,O,Q,1e9,O.length,Y=>{controls.sections++;return predecessor(C,n,B,Y,100000).status==="WITNESS"},1e7);ok(!z.cap,"control cap");ok((z.found?z.found.length:Infinity)===full,"min productive section");ok(z.min<=best||z.min===30000&&best===Infinity,"relaxation");if(z.min<best&&z.min!==30000)controls.relaxGap++;if(z.found)controls.witness++;else controls.refused++;controls.sources++}
 let C=source(),hash=2166136261;for(let c of C)for(let r of c)hash=Math.imul(hash^r,16777619)>>>0;ok(hash===2953556593,"source");
 let g=geometry(C,192,L),D=Array(g.d).fill(0n),B=[...new Set([...L,...R])];for(let j of B)ins(g.V[j],D);let added=[];for(let j=0;j<C.length&&D.filter(Boolean).length<122;j++)if(!B.includes(j)&&ins(g.V[j],D)){B.push(j);added.push(j)}let O=C.map((_,j)=>j).filter(j=>!B.includes(j)),Q=quotient(C,192,L,B),root=predecessor(C,192,B,[],100000),stats={witness:0,refused:0,unknown:0,nodes:0},W=root.W,sectionList=[];
 let arms=[];
for(let withGuard of [false,true]){let local={witness:0,refused:0,unknown:0,nodes:0,skips:0,guardChecks:0,records:0,replayChecks:0},guards=[],examples=[],result=null;
 let z=sections(C,O,Q,3000,8,Y=>{let ys=new Set(Y);if(withGuard){for(let g of guards){local.guardChecks++;if(g.negative.every(j=>ys.has(j))&&g.positive.every(j=>!ys.has(j))){local.skips++;return false}}}
 let p=guardedPredecessor(C,192,B,Y,5000);local.nodes+=p.nodes;local[p.status.toLowerCase()]++;local.records+=p.records;local.replayChecks+=p.checks;if(p.guard){guards.push(p.guard);if(examples.length<3)examples.push({Y,guard:p.guard})}if(p.W)result=p.W;return !!p.W},300000);
 arms.push({withGuard,section:z,local,guardCount:guards.length,examples,witness:result});if(result)W=result;
}
let z=arms;
 return {controls,actual:{hash,initial:117,bank:B.length,rank:122,dimension:Q.d,added,root:{status:root.status,nodes:root.nodes},arms:z,witness:W}}
}
console.log(JSON.stringify(suite([2,18,20,30,41,49,56,68,74,90,93,96,112,143,146,148,159,199,209,219,221,228,232,235,239,240,249,254,255,264,268,270,290,316,341,358,360,368,374,384,387,402,406,423,443,455,459,460,467,470,473,496,497,522,530,543,546,549,556,557,563,568,571],[8,50,66,69,78,85,95,99,124,128,139,153,157,159,169,173,204,208,232,236,254,270,278,283,288,290,296,305,309,312,316,319,328,329,334,335,347,385,397,398,409,411,416,420,422,428,442,447,448,451,461,473,480,481,491,496,502,552,559,563,564,566,567]),null,2));
