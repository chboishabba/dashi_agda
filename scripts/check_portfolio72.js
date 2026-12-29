// DASHI portfolio 72 exact integer reference; no native or kernel acceptance.
function checker(){
 let seed=369;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};const assert=x=>{if(!x)throw Error("failed")};
 const clash=(a,b)=>a.some((x,i)=>x===b[i]);
 const pack=a=>a.every((x,i)=>a.slice(0,i).every(y=>!clash(x,y)));
 function matching(a,b){let m=Array(b.length).fill(-1);function aug(i,s){for(let j=0;j<b.length;j++)if(clash(a[i],b[j])&&!s.has(j)){s.add(j);if(m[j]<0||aug(m[j],s)){m[j]=i;return true}}return false}return a.reduce((n,_,i)=>n+Number(aug(i,new Set())),0)}
 function conditional(A,B,Q){const common=A.filter(x=>B.some(y=>x.join()==y.join()));let a=A.filter(x=>!common.includes(x)),b=B.filter(x=>!common.some(y=>x.join()==y.join()));if(!pack(Q))return -1;const allowed=x=>Q.every(y=>!clash(x,y));a=a.filter(allowed);b=b.filter(allowed);return Q.length+common.filter(allowed).length+a.length+b.length-matching(a,b)}
 let count=0,suboptimal=0;for(let z=0;z<400;z++){function gen(){let a=[];for(let i=0;i<10;i++){let x=[rand(7),rand(7),rand(7)];if(pack([...a,x]))a.push(x)}return a}let A=gen(),B=gen(),P=gen().filter(x=>![...A,...B].some(y=>x.join()==y.join())),U=[...new Map([...A,...B].map(x=>[x.join(),x])).values()];for(let s=0;s<(1<<P.length);s++){let Q=P.filter((_,i)=>s>>i&1);let best=-1;for(let t=0;t<(1<<U.length);t++){let W=[...Q,...U.filter((_,i)=>t>>i&1)];if(pack(W))best=Math.max(best,W.length)}let v=conditional(A,B,Q);assert(v===best);if(v-Q.length<conditional(A,B,[]))suboptimal++;count++}}
 // An actual two-parent common column blocks two mutually disjoint additions.
 let A=[[0,0,0]],B=[[0,0,0]],Q=[[0,1,1],[1,0,2]];assert(conditional(A,B,Q)===2&&conditional(A,B,[])===1);
 // dyadic equal-mass weighted sign energy: integer-scaled square loss
 function tree(a){if(a.length===1)return {n:1,b:a[0],loss:0};let l=tree(a.slice(0,a.length/2)),r=tree(a.slice(a.length/2)),n=l.n+r.n,b=l.b+r.b;return {n,b,l,r,loss:8*n-8*b*b/n}}
 function dp(t){if(!t.l)return [null,0];let l=dp(t.l),r=dp(t.r),v=[null,0];for(let i=1;i<l.length;i++)for(let j=1;j<r.length;j++){let g=t.loss-t.l.loss-t.r.loss+l[i]+r[j];v[i+j]=Math.max(v[i+j]??-Infinity,g)}return v}
 function update(t,i,val){if(!t.l)return tree([val]);let l=t.l,r=t.r;if(i<l.n)l=update(l,i,val);else r=update(r,i-l.n,val);let n=l.n+r.n,b=l.b+r.b;return {n,b,l,r,loss:8*n-8*b*b/n}}
 function partitions(t){if(!t.l)return [[1,0]];let p=[[1,t.loss]];for(let [i,x] of partitions(t.l))for(let [j,y] of partitions(t.r))p.push([i+j,x+y]);return p}
 for(let z=0;z<250;z++){let a=Array.from({length:8},()=>rand(5)%2?1:-1),t=tree(a),i=rand(8);a[i]*=-1;let u=update(t,i,a[i]),v=tree(a);assert(JSON.stringify(dp(u))===JSON.stringify(dp(v)));for(let [k,g] of dp(u).entries())if(k)assert(g===u.loss-Math.min(...partitions(v).filter(x=>x[0]===k).map(x=>x[1])))}
 // Exact cyclotomic ring Z[zeta9], z^6+z^3+1=0.
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sc=(a,s)=>a.map(x=>x*s),sub=(a,b)=>add(a,sc(b,-1));
 function mul(a,b){let c=Array(11).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));for(let i=10;i>=6;i--){c[i-3]-=c[i];c[i-6]-=c[i]}return c.slice(0,6)}
 const pow=(a,n)=>n===0?[1,0,0,0,0,0]:mul(a,pow(a,n-1)),E=a=>a.map((x,i)=>i%3===0?x:0),eq=(a,b)=>a.every((x,i)=>x===b[i]);
 let probes=[[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0]];
 for(let z=0;z<300;z++){let c=Array.from({length:6},()=>rand(9)-4);for(let d of probes){let v=sub(add(E(pow(add(c,d),3)),E(pow(sub(c,d),3))),sc(E(pow(c,3)),2));assert(eq(v,sc(E(mul(c,pow(d,2))),6)));let u=sub(E(pow(add(c,d),2)),E(pow(sub(c,d),2)));assert(eq(u,sc(E(mul(c,d)),4)))}}
 return {conditionalPackingQueries:count,locallySuboptimalQueries:suboptimal,explicitTradeoff:1,energyReopenFixtures:250,cyclotomicFixtures:300}
}
console.log(JSON.stringify(checker()));
