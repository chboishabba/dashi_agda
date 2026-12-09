// Section101: bounded weak 2-CNF backdoor, original-clause branching and Section76 implication graph.
function kernel(M){
 const ck=(x,m)=>{if(!x)throw Error(m||"backdoor")},seq=n=>Array.from({length:n},(_,i)=>i);
 function solve(n,F,r,B,preflight=false,factor=false){
  ck(Number.isSafeInteger(n)&&n>=1&&Number.isSafeInteger(r)&&r>=0&&F.every(c=>Array.isArray(c)&&c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n)));
  let stats={nodes:0,branches:0,units:0,twoSAT:0,edgeVisits:0,maxDepth:0};
  const cost=1+n+F.reduce((s,c)=>s+1+c.length,0);
  function set(F,l){B.pay(1+F.reduce((s,c)=>s+1+c.length,0));return F.filter(c=>!c.includes(l)).map(c=>c.filter(x=>x!==-l))}
  function close(F,A){for(;;){B.pay(1+F.length);if(F.some(c=>!c.length))return null;let c=F.find(c=>c.length===1);if(!c)return F;let l=c[0],i=Math.abs(l)-1,v=Number(l>0);if(A[i]!==-1&&A[i]!==v)return null;A[i]=v;F=set(F,l);stats.units++}}
  function two(F,A){stats.twoSAT++;let G=seq(2*n).map(()=>[]),H=seq(2*n).map(()=>[]),v=l=>2*(Math.abs(l)-1)+Number(l>0);
   function arc(a,b){G[a].push(b);H[b].push(a)}
   B.pay(1+4*n+F.reduce((s,c)=>s+1+c.length,0));for(let c of F){if(!c.length)return null;ck(c.length<=2);let a=v(c[0]),b=v(c.at(-1));arc(a^1,b);arc(b^1,a)}
   for(let i=0;i<n;i++)if(A[i]!==-1)arc(2*i+(1-A[i]),2*i+A[i]);
   let seen=new Set(),order=[];
   for(let i=0;i<2*n;i++)if(!seen.has(i)){let S=[[i,0]];seen.add(i);while(S.length){B.pay();let z=S.at(-1),j=z[0];if(z[1]===G[j].length){order.push(j);S.pop();continue}let k=G[j][z[1]++];stats.edgeVisits++;if(!seen.has(k)){seen.add(k);S.push([k,0])}}}
   let C=seq(2*n).map(()=>-1),k=0;for(let i of order.reverse())if(C[i]===-1){let S=[i];C[i]=k;while(S.length){B.pay();let j=S.pop();for(let a of H[j]){B.pay();stats.edgeVisits++;if(C[a]===-1){C[a]=k;S.push(a)}}}k++}
   let x=0n;for(let i=0;i<n;i++){B.pay();if(C[2*i]===C[2*i+1])return null;let b=Number(C[2*i+1]>C[2*i]);if(A[i]!==-1)ck(A[i]===b,"pin");if(b)x|=1n<<BigInt(i)}
   ck(M.valid(F,x),"SCC");return x
  }
  function components(F,skip=0){let D=new Map();function root(i){if(!D.has(i))D.set(i,i);while(D.get(i)!==i){B.pay();i=D.get(i)}return i}
   for(let c of F){let I=c.map(Math.abs).filter(i=>i!==skip);B.pay(1+c.length);if(I.length){let a=root(I[0]);for(let i of I)D.set(root(i),a)}}
   let S=new Map();for(let c of F){let i=c.find(l=>Math.abs(l)!==skip);if(i===undefined)continue;let j=root(Math.abs(i));if(!S.has(j))S.set(j,[]);S.get(j).push(c)}return [...S.values()]}
  function articulation(F){let I=[...new Set(F.flatMap(c=>c.map(Math.abs)))],best=F.length,j=0;for(let i of I){let C=components(F,i),m=Math.max(0,...C.map(c=>c.length));if(C.length>1&&m<best){best=m;j=i}}return j}
  function walk(F,A,k,depth){B.pay();stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,depth);F=close(F,A);if(F===null)return null;let C=F.find(c=>c.length>2);
   if(!C){let x=two(F,A);return x===null?null:{x,depth}}
   if(factor){let groups=components(F);if(groups.length>1){stats.splits=(stats.splits??0)+1;let x=A.reduce((s,v,i)=>s|(BigInt(v===1)<<BigInt(i)),0n),d=depth;for(let G of groups){let z=walk(G,A.slice(),k,depth);if(!z)return null;let mask=G.flat().reduce((s,l)=>s|(1n<<BigInt(Math.abs(l)-1)),0n);x=(x&~mask)|(z.x&mask);d=Math.max(d,z.depth)}B.pay(cost);ck(M.valid(F,x),'component merge');return {x,depth:d}}}
   if(!k)return null;
   if(factor){let i=articulation(F);if(i){stats.articulations=(stats.articulations??0)+1;for(let v of [0,1]){stats.branches++;B.pay(1+n);let D=A.slice();D[i-1]=v;let z=walk(set(F,v?i:-i),D,k-1,depth+1);if(z)return z}}}
   let O=seq(n).map(()=>0);for(let c of F)if(c.length===3)for(let l of c){B.pay();O[Math.abs(l)-1]++}
   C=C.slice().sort((a,b)=>O[Math.abs(b)-1]-O[Math.abs(a)-1]);
   for(let l of C)for(let v of [Number(l>0),Number(l<0)]){stats.branches++;B.pay(1+n);let i=Math.abs(l)-1,D=A.slice();D[i]=v;let q=walk(set(F,v?i+1:-i-1),D,k-1,depth+1);if(q)return q}
   return null
  }
  function deletion(C,k,S){B.pay(1+C.length);let c=C.find(c=>c.length>2);if(!c)return S;if(!k)return null;let O=seq(n).map(()=>0);for(let c of C)if(c.length>2)for(let l of c){B.pay();O[Math.abs(l)-1]++}for(let l of c.slice().sort((a,b)=>O[Math.abs(b)-1]-O[Math.abs(a)-1])){let i=Math.abs(l);B.pay(1+C.reduce((s,c)=>s+1+c.length,0));let z=deletion(C.map(c=>c.filter(l=>Math.abs(l)!==i)),k-1,S.concat([i]));if(z)return z}return null}
  function assign(C,S,j,A){B.pay(1+n);if(j===S.length){let z=two(C,A);return z===null?null:{x:z,depth:S.length}}let i=S[j];for(let v of [0,1]){let D=A.slice();D[i-1]=v;let q=assign(set(C,v?i:-i),S,j+1,D);if(q)return q}return null}
  try{B.pay(cost);let C=F.map(c=>[...new Set(c)]).filter(c=>!c.some(l=>c.includes(-l)));if(C.some(c=>c.length>3))return {status:"UNKNOWN",reason:"arity",stats,work:B.cap-B.left};
   let q=null;if(preflight){let S=deletion(C,Math.min(r,n),[]);if(S){stats.deletion=S;q=assign(C,S,0,seq(n).map(()=>-1));if(!q)return {status:'NO_BOUNDED_EXIT',stats,work:B.cap-B.left}}}if(!q)q=walk(C,seq(n).map(()=>-1),Math.min(r,n),0);if(!q)return {status:"NO_BOUNDED_EXIT",stats,work:B.cap-B.left};B.pay(cost);ck(M.valid(F,q.x),"original");return {status:"WITNESS",witness:String(q.x),depth:q.depth,stats,work:B.cap-B.left}
  }catch(e){if(e instanceof M.Refusal)return {status:"UNKNOWN",reason:"cap",stats,work:B.cap-B.left};throw e}
 }
 return {solve}
}
function campaign(K,M){
 const ck=(x,m)=>{if(!x)throw Error(m||"test")},seq=n=>Array.from({length:n},(_,i)=>i);
 let seed=101370,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},fixtures=0,checks=0,exhaustive=0,witnesses=0,noExit=0,refusals=0,large=[];
 function has(F,n,r){let truth=seq(2**n).filter(x=>M.valid(F,BigInt(x)));for(let x of truth)for(let m=0;m<2**n;m++){exhaustive++;let w=0;for(let z=m;z;z&=z-1)w++;if(w>r)continue;
  if(F.every(c=>c.some(l=>m>>(Math.abs(l)-1)&1&&Number(l>0)===(x>>(Math.abs(l)-1)&1))||new Set(c.filter(l=>!(m>>(Math.abs(l)-1)&1))).size<=2))return true}return false}
 for(let n=1;n<=7;n++)for(let t=0;t<25;t++){let F=seq(rnd(2*n+1)).map(()=>{let I=new Set(),d=1+rnd(Math.min(3,n));while(I.size<d)I.add(1+rnd(n));return [...I].map(i=>rnd(2)?i:-i)});fixtures++;
  for(let r=0;r<=Math.min(n,3);r++){let want=has(F,n,r),z=K.solve(n,F,r,new M.Work(20000000));ck(z.status!=="UNKNOWN","unexpected unknown");if(want)ck(z.status==="WITNESS","weak backdoor complete");if(z.status==="WITNESS"){ck(M.valid(F,BigInt(z.witness)));witnesses++}else noExit++;checks++;
   ck(K.solve(n,F,r,new M.Work(0)).status==="UNKNOWN","zero cap");refusals++
  }
 }
 for(let n of [32,64,128,256]){let k=Math.floor(Math.log2(n))-2,F=[],x=seq(n).map(()=>rnd(2));for(let j=0;j<4*n;j++){let h=rnd(k),u=k+rnd(n-k),v=k+rnd(n-k);if(v===u)v=k+(v-k+1)%(n-k);let I=[h,u,v],c=I.map(i=>(rnd(2)?1:-1)*(i+1));if(c.every(l=>Number(l>0)!==x[Math.abs(l)-1]))c[1]=-c[1];F.push(c)}
  let anchor=x.reduce((s,v,i)=>s|(BigInt(v)<<BigInt(i)),0n);ck(M.valid(F,anchor));let z=K.solve(n,F,k,new M.Work(50000000));if(z.status==="WITNESS")ck(M.valid(F,BigInt(z.witness)));else ck(z.status==="UNKNOWN"&&z.reason==="cap");large.push({n,k,status:z.status,depth:z.depth??null,work:z.work,stats:z.stats})}
 let z=K.solve(6,[[1,2,3],[4,5,6]],0,new M.Work(10000));ck(z.status==="NO_BOUNDED_EXIT"&&M.valid([[1,2,3],[4,5,6]],63n),"no exit control");
 return {fixtures,checks,exhaustive,witnesses,noExit,refusals,large}
}
module.exports=kernel;module.exports.campaign=campaign;
if(require.main===module){let M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(kernel(M),M),null,2))}
