// Johl Brown / DASHI, ChatGPT-assisted. Jose Brox project CP093-N1/N2, source blob e6cee35c1fe19c17a59f9d168f6eb12549f3b483. Classical subset DP. New minimum fixed binary routing budgets on supplied correlated free-line grade tuples, not a general derived-category replacement.
function suite(){
 const ok=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((s,x)=>s+x,0),bits=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>x>>i&1);
 function plan(m,R){let n=R[0].length,N=1<<n,rs=Array.from({length:N},(_,x)=>R.map(r=>sum(bits(x,n).map(i=>r[i]))%m)),D=Array(N).fill(Infinity),P=Array(N).fill(0),C=(a,b)=>Math.max(...rs[a].map((v,i)=>Math.floor((v+rs[b][i])/m)));for(let x=1;x<N;x++){if(!(x&(x-1))){D[x]=0;continue}let low=x&-x;for(let a=(x-1)&x;a;a=(a-1)&x){let b=x^a;if(!(a&low)||!b)continue;let d=D[a]+D[b]+C(a,b);if(d<D[x]){D[x]=d;P[x]=a}}}
  function tree(x){if(!P[x])return bits(x,n)[0];let a=P[x],b=x^a;return {cost:C(a,b),left:tree(a),right:tree(b)}}
  let direct=Math.max(...R.map(r=>Math.floor(sum(r)/m))),worst=n-Math.ceil(n/m);
  function audit(t,r){if(typeof t==="number")return [r[t],0,0];let [a,x,ax]=audit(t.left,r),[b,y,by]=audit(t.right,r),k=Math.floor((a+b)/m);ok(k<=t.cost,"node capacity");return [(a+b)%m,x+y+k,ax+by+t.cost]}
  let t=tree(N-1);for(let r of R){let [rr,c,b]=audit(t,r);ok(rr===sum(r)%m&&c===Math.floor(sum(r)/m)&&b===D[N-1],"carry conservation")}
  ok(D[N-1]>=direct,"uniform schedule lower bound");return {direct,treeBudget:D[N-1],unrestrictedDirect:worst,tree:t}
 }
 let seed=85369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},counts={systems:0,tuples:0,strictOverhead:0,equal:0,oracle:0,refinement:0,universal:0},example=null;
 function brute(m,R,ix){if(ix.length===1)return 0;let n=ix.length,best=Infinity;for(let x=1;x<(1<<n)-1;x+=2){let a=ix.filter((_,i)=>x>>i&1),b=ix.filter((_,i)=>!(x>>i&1));let w=Math.max(...R.map(r=>Math.floor(((sum(a.map(i=>r[i]))%m)+(sum(b.map(i=>r[i]))%m))/m)));best=Math.min(best,w+brute(m,R,a)+brute(m,R,b))}return best}
 for(let k=0;k<400;k++){let m=[3,5,6,9][rng(4)],n=2+rng(5),R=Array.from({length:1+rng(8)},()=>{let r=Array.from({length:n-1},()=>rng(m));return r.concat((m-sum(r)%m)%m)}),z=plan(m,R);counts.systems++;counts.tuples+=R.length;ok(z.treeBudget===brute(m,R,Array.from({length:n},(_,i)=>i)),"independent tree oracle");counts.oracle++;if(z.treeBudget>z.direct){counts.strictOverhead++;if(!example)example={m,R,...z}}else counts.equal++;let w=plan(2*m,R.map(r=>r.map(x=>2*x)));ok(w.direct===z.direct&&w.treeBudget===z.treeBudget,"inherited refinement");counts.refinement++}
 for(let m of [3,5,6,9])for(let n=1;n<=6;n++){let R=[];function gen(r){if(r.length===n-1){R.push(r.concat((m-sum(r)%m)%m));return}for(let i=0;i<m;i++)gen(r.concat(i))}gen([]);let z=plan(m,R);ok(z.direct===n-Math.ceil(n/m),"sharp CP093");counts.universal++}
 return {counts,example}
}
console.log(JSON.stringify(suite(),null,2));
