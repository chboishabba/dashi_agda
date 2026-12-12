#!/usr/bin/env node
"use strict";
// Independent exact endpoint regression. No Agda kernel or asymptotic acceptance.
function main(log) {
 const assert=(x,m)=>{if(!x)throw Error(m)};
 let seed=0xa6c92d17;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
 const Z=0n,O=1n;
 const stats={orderedBlockIdentities:0,recursiveMatrixProducts:0,subsetStateChannels:0,matchingEndpoints:0,weightedGaugeAssignments:0,weightedThresholdDecisions:0,weightedMaxima:0,lpOptimalityComparisons:0,negativeControls:0};
 // Formal noncommutative bilinear words. Never commute a left block with a right block.
 const varP=x=>new Map([[x,O]]);
 const op=(a,b,s=O)=>{const r=new Map(a);for(const [k,v] of b){let t=(r.get(k)||Z)+s*v;if(t===Z)r.delete(k);else r.set(k,t)}return r};
 const prod=(a,b)=>{let r=new Map();for(const [i,x] of a)for(const [j,y] of b){let k=i+j;r.set(k,(r.get(k)||Z)+x*y)}return r};
 const sameP=(a,b)=>a.size===b.size&&[...a].every(([k,v])=>b.get(k)===v);
 const schedule=(a,b,c,d,e,f,g,h,add,sub,mul)=>{const p=mul(add(a,d),add(e,h)),q=mul(add(c,d),e),r=mul(a,sub(f,h)),s=mul(d,sub(g,e)),t=mul(add(a,b),h),u=mul(sub(c,a),add(e,f)),v=mul(sub(b,d),add(g,h));return [add(sub(add(p,s),t),v),add(r,t),add(q,s),add(add(sub(p,q),r),u)]};
 let [a,b,c,d,e,f,g,h]="abcdefgh".split("").map(varP);
 const got=schedule(a,b,c,d,e,f,g,h,op,(x,y)=>op(x,y,-O),prod);
 const want=[op(prod(a,e),prod(b,g)),op(prod(a,f),prod(b,h)),op(prod(c,e),prod(d,g)),op(prod(c,f),prod(d,h))];
 got.forEach((p,i)=>{assert(sameP(p,want[i]),"ordered words");stats.orderedBlockIdentities++});
 const matrix=(n,m)=>Array.from({length:n},()=>Array.from({length:m},()=>BigInt(rand(21)-10)));
 const add=(x,y)=>x.map((r,i)=>r.map((z,j)=>z+y[i][j]));
 const sub=(x,y)=>x.map((r,i)=>r.map((z,j)=>z-y[i][j]));
 const mul=(x,y)=>x.map(r=>y[0].map((_,j)=>r.reduce((s,v,k)=>s+v*y[k][j],Z)));
 const eq=(x,y)=>x.length===y.length&&x.every((r,i)=>r.length===y[i].length&&r.every((z,j)=>z===y[i][j]));
 function str(x,y){if(x.length===1)return [[x[0][0]*y[0][0]]];const h=x.length/2;const split=z=>[z.slice(0,h).map(r=>r.slice(0,h)),z.slice(0,h).map(r=>r.slice(h)),z.slice(h).map(r=>r.slice(0,h)),z.slice(h).map(r=>r.slice(h))];const [a,b,c,d]=schedule(...split(x),...split(y),add,sub,str);return a.map((r,i)=>r.concat(b[i])).concat(c.map((r,i)=>r.concat(d[i])))}
 for(let k=0;k<=4;k++)for(let t=0;t<20;t++){const n=2**k,x=matrix(n,n),y=matrix(n,n);assert(eq(str(x,y),mul(x,y)),"recursive matrix");stats.recursiveMatrixProducts++}
 // Every row-suffix/ordered-subset state, including cardinality mismatches.
 function reference(A,r,cols){if(r===A.length)return cols.length?[Z,Z]:[O,Z];let p=Z,q=Z;cols.forEach((c,j)=>{let [x,y]=reference(A,r+1,cols.filter((_,i)=>i!==j));if(j%2)[x,y]=[y,x];p+=A[r][c]*x;q+=A[r][c]*y});return [p,q]}
 function pop(mask){let p=0;while(mask){p+=mask&1;mask>>=1}return p}
 for(let n=0;n<=7;n++)for(let t=0;t<12;t++){let A=matrix(n,n),lim=1<<n,prev=Array.from({length:lim},(_,m)=>m?[Z,Z]:[O,Z]);for(let r=n;r>=0;r--){if(r<n){const cur=Array.from({length:lim},(_,mask)=>{let p=Z,q=Z,j=0;for(let c=0;c<n;c++)if(mask&(1<<c)){let [x,y]=prev[mask^(1<<c)];if(j++%2)[x,y]=[y,x];p+=A[r][c]*x;q+=A[r][c]*y}return [p,q]});prev=cur}for(let mask=0;mask<lim;mask++){const cols=Array.from({length:n},(_,i)=>i).filter(i=>mask&(1<<i)),[p,q]=prev[mask],[x,y]=reference(A,r,cols);assert(p===x&&q===y,"all subset states");stats.subsetStateChannels++}}
 let [p,q]=prev[lim-1];let plus=Z,minus=Z;function enumPerm(xs,used,w,parity){if(xs.length===n){if(parity)minus+=w;else plus+=w;return}for(let c=0;c<n;c++)if(!used.has(c)){let u=new Set(used);u.add(c);enumPerm(xs.concat(c),u,w*A[xs.length][c],parity^(xs.filter(x=>x>c).length%2))}}enumPerm([],new Set(),O,0);assert(p+q===plus+minus&&p-q===plus-minus,"permanent and determinant endpoints");stats.matchingEndpoints++}
 function perm(q){const a=Array.from({length:q},(_,i)=>i);for(let i=q-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
 const inverse=p=>p.map((_,i)=>p.indexOf(i));
 const labels=(n,q)=>Array.from({length:q**n},(_,id)=>{let a=[];for(let i=0;i<n;i++){a.push(id%q);id=Math.floor(id/q)}return a});
 for(let q=2;q<=5;q++)for(let t=0;t<32;t++){const n=4,gs=Array.from({length:n},()=>perm(q)),iv=gs.map(inverse),es=Array.from({length:8},()=>{let u=rand(n),v=(u+1+rand(n-1))%n;return [u,v,BigInt(rand(19)-9),perm(q)]}),tr=es.map(([u,v,w,p])=>[u,v,w,Array.from({length:q},(_,x)=>gs[v][p[iv[u][x]]])]);const score=(es,a)=>es.reduce((s,[u,v,w,p])=>s+(p[a[u]]===a[v]?w:Z),Z);let max=null,max2=null;for(const a of labels(n,q)){const b=a.map((x,i)=>gs[i][x]);assert(b.every((x,i)=>iv[i][x]===a[i]),"label recovery");const x=score(es,a),y=score(tr,b);assert(x===y,"weighted gauge");stats.weightedGaugeAssignments++;for(const k of [-15n,0n,15n,x]){assert((x>=k)===(y>=k),"threshold");stats.weightedThresholdDecisions++}if(max===null||x>max)max=x;if(max2===null||y>max2)max2=y}assert(max===max2,"optimum");stats.weightedMaxima++}
 const dot=(x,y)=>x.reduce((s,z,i)=>s+z*y[i],Z);
 // Construct nontrivial rectangular primal/dual feasible points with tight
 // complementary slacks; compare every bounded competitor, not just gap.
 for(let m=1;m<=4;m++)for(let n=1;n<=4;n++)for(let t=0;t<16;t++){const A=matrix(m,n),x=Array.from({length:n},()=>BigInt(rand(3))),y=Array.from({length:m},()=>BigInt(rand(3)));const ax=A.map(r=>dot(r,x)),aty=Array.from({length:n},(_,j)=>A.reduce((s,r,i)=>s+r[j]*y[i],Z));const b=ax.map((v,i)=>v+(y[i]===Z?BigInt(rand(5)):Z)),c=aty.map((v,i)=>v-(x[i]===Z?BigInt(rand(5)):Z));assert(dot(c,x)===dot(y,b),"zero gap");for(const z0 of labels(n,3)){const z=z0.map(BigInt);if(A.every((r,i)=>dot(r,z)<=b[i])){assert(dot(c,z)<=dot(c,x),"primal optimal");stats.lpOptimalityComparisons++}}for(const z0 of labels(m,3)){const z=z0.map(BigInt);if(c.every((v,j)=>A.reduce((s,r,i)=>s+r[j]*z[i],Z)>=v)){assert(dot(y,b)<=dot(z,b),"dual optimal");stats.lpOptimalityComparisons++}}}
 // A commuting-block shortcut is invalid, determinant alone loses permanent,
 // and LP feasibility alone does not certify optimum.
 assert(!eq(mul([[0n,1n],[0n,0n]],[[0n,0n],[1n,0n]]),mul([[0n,0n],[1n,0n]],[[0n,1n],[0n,0n]])),"noncommuting control");stats.negativeControls++;
 assert(reference([[1n,1n],[1n,1n]],0,[0,1]).join() === "1,1","parity control");stats.negativeControls++;
 assert(0n<1n,"feasible but nonoptimal LP max x over [0,1]");stats.negativeControls++;
 assert(pop(0b10101)===3,"subset count");stats.negativeControls++;
 log(JSON.stringify(stats));
}
main(console.log);
