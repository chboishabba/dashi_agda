// Section102: connected grid obstruction to universal small decomposition depth.
function gridKernel(M){
 const ck=(x,m)=>{if(!x)throw Error(m||"grid")},seq=n=>Array.from({length:n},(_,i)=>i);
 function source(k){
  ck(Number.isSafeInteger(k)&&k>0&&k%3===0);let F=[],id=(i,j)=>1+i*k+j;
  for(let i=0;i<k;i++)for(let j=0;j<k;j++){if(i+1<k)F.push([id(i,j),id(i+1,j)]);if(j+1<k)F.push([id(i,j),id(i,j+1)]);if(j%3===0)F.push([id(i,j),id(i,j+1),id(i,j+2)])}
  return F
 }
 function restrict(F,l){return F.filter(c=>!c.includes(l)).map(c=>c.filter(x=>x!==-l))}
 function groups(F){let D=new Map();function root(i){if(!D.has(i))D.set(i,i);while(D.get(i)!==i)i=D.get(i);return i}
  for(let c of F){if(!c.length)continue;let a=root(c[0]);for(let i of c)D.set(root(i),a)}let A=new Map();for(let c of F){if(!c.length)continue;let a=root(c[0]);if(!A.has(a))A.set(a,[]);A.get(a).push(c)}return [...A.values()]}
 function follow(k,pins){
  let F=source(k),A=new Map(),steps=[],oldCross=null;
  for(let l of pins){
   if(A.has(Math.abs(l))||!F.some(c=>c.includes(Math.abs(l))))return {status:"outside",steps};
   A.set(Math.abs(l),l>0);F=restrict(F,l);
   for(;;){if(F.some(c=>!c.length))return {status:"contradiction",steps};let c=F.find(c=>c.length===1);if(!c)break;A.set(c[0],true);F=restrict(F,c[0])}
   let r=new Set([...A.keys()].map(i=>Math.floor((i-1)/k))),s=new Set([...A.keys()].map(i=>(i-1)%k));
   ck(A.size<=7*(steps.length+1),"bounded unit transport");
   if(r.size===k||s.size===k)return {status:"limit",steps};
   let X=new Set(seq(k*k).map(i=>i+1).filter(i=>!r.has(Math.floor((i-1)/k))||!s.has((i-1)%k)));
   if(oldCross)ck([...X].every(i=>oldCross.has(i)),"nested intact cross");
   let G=groups(F),C=G.find(c=>{let S=new Set(c.flat());return [...X].every(i=>S.has(i))});ck(C&&C.some(c=>c.length===3),"nonbinary intact cross");
   F=C;oldCross=X;steps.push({assigned:A.size,cross:X.size,clauses:F.length,components:G.length});
  }
  return {status:"live",steps,remaining:F,assigned:[...A.keys()]}
 }
 return {source,follow}
}
function campaign(K,M){
 const ck=(x,m)=>{if(!x)throw Error(m||"test")},seq=n=>Array.from({length:n},(_,i)=>i);let seed=102373,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},runs=0,checks=0,contradictions=0,rows=[];
 for(let k of [9,18,36,72]){let F=K.source(k),n=k*k,limit=Math.floor((k-1)/7),live=0,maxAssigned=0;ck(M.valid(F,(1n<<BigInt(n))-1n));for(let t=0;t<24;t++){let pins=[],z={remaining:F,assigned:[]};
   for(let j=0;j<limit;j++){let I=[...new Set(z.remaining.flat())],i=I[rnd(I.length)],l=rnd(2)?i:-i;pins.push(l);z=K.follow(k,pins);
    if(z.status==="contradiction"){contradictions++;break}ck(z.status==="live",JSON.stringify({k,pins,z}));checks++;maxAssigned=Math.max(maxAssigned,z.steps.at(-1).assigned);
   }if(z.status==="live")live++;runs++;
  }rows.push({k,n,clauses:F.length,requiredDepthLower:Math.ceil(k/7),testedDepth:limit,live,maxAssigned,constantOneWitness:true})}
 return {runs,checks,contradictions,rows}
}
module.exports=gridKernel;module.exports.campaign=campaign;
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(gridKernel(M),M),null,2))}
