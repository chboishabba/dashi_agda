'use strict';
// Exact finite reference controls. No physical or kernel acceptance.
function check73(){
 let seed=173;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},ck=(x,m)=>{if(!x)throw Error(m)};
 // TI3 Jensen, exact rational lambda=p/10, v=vnum/10, rho=rhoNum/100.
 let thermal=0;
 for(let t=0;t<300;t++){
  let p=[10,...Array.from({length:1+rnd(7)},()=>1+rnd(10))],v=BigInt(1+rnd(10)),rho=BigInt(1+rnd(100)),n=2+2*rnd(7);
  let weights=p.map(x=>BigInt(x)**BigInt(n)),Z=weights.reduce((a,b)=>a+b,0n),Z2=weights.reduce((a,b,i)=>a+b*BigInt(p[i])**2n,0n);
  // all min terms denominator 100*rho: 4(10000-v²p²)/(100 rho).
  let den=100n*rho, terms=p.map(x=>4n*(10000n-v*v*BigInt(x)**2n)),min=(a,b)=>a<b?a:b;
  let exact=weights.reduce((a,b,i)=>a+b*min(den,terms[i]),0n);
  let jensen=min(den*Z,4n*(10000n*Z-v*v*Z2));ck(exact<=jensen,"thermal Jensen");thermal++;
 }
 // Fixed 8 leaves, equal weights, signed mass interval. Scaled by 8 for exact scores.
 function build(b,e){if(b.length===1)return {n:1,b:b[0],e:e[0]};let l=build(b.slice(0,b.length/2),e.slice(0,e.length/2)),r=build(b.slice(b.length/2),e.slice(e.length/2));return {n:l.n+r.n,b:l.b+r.b,e:l.e+r.e,l,r}}
 function opts(t){let lo=Math.max(0,Math.abs(t.b)-t.e),hi=Math.abs(t.b)+t.e;let a=[{k:1,lo:8/t.n*lo*lo,hi:8/t.n*hi*hi,paths:[""]}];if(t.l)for(let l of opts(t.l))for(let r of opts(t.r))a.push({k:l.k+r.k,lo:l.lo+r.lo,hi:l.hi+r.hi,paths:l.paths.map(x=>"0"+x).concat(r.paths.map(x=>"1"+x))});return a}
 function score(t,paths){return paths.reduce((s,p)=>{let u=t;for(let c of p)u=c==="0"?u.l:u.r;return s+8/u.n*u.b*u.b},0)}
 let energy=0;
 for(let t=0;t<250;t++){
  let b=Array.from({length:8},()=>rnd(9)-4),e=Array.from({length:8},()=>rnd(3)),v=b.map((x,i)=>x+rnd(2*e[i]+1)-e[i]),est=build(b,e),truth=build(v,e.map(()=>0)),os=opts(est);
  for(let k=1;k<=8;k++){let ps=os.filter(x=>x.k===k),p=ps.reduce((a,b)=>a.lo>=b.lo?a:b),U=Math.max(...ps.map(x=>x.hi)),opt=Math.max(...ps.map(x=>score(truth,x.paths)));ck(score(truth,p.paths)>=p.lo&&opt<=U&&opt-score(truth,p.paths)<=U-p.lo,"energy interval");}energy++;
 }
 // Feasible exact shared-Gram primal-dual gap, M=I, dependent rows allowed.
 let gram=0;const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]);
 for(let t=0;t<300;t++){
  let L=Array.from({length:3},()=>Array.from({length:4},()=>rnd(5)-2));if(t%3===0)L[2]=L[0].map((x,i)=>x+L[1][i]);let y0=Array.from({length:3},()=>rnd(7)-3),y=Array.from({length:3},()=>rnd(7)-3),LT=y=>Array.from({length:4},(_,i)=>L.reduce((s,r,j)=>s+r[i]*y[j],0)),k=LT(y0),d=L.map(r=>dot(r,k)),v=LT(y);let D=2*dot(y,d)-dot(v,v),g=sub(k,v);ck(dot(k,k)-D===dot(g,g)&&D<=dot(k,k),"Gram gap");gram++;
 }
 // Canonical augmented equations over F3, including empty fibres.
 const mod=x=>(x%3+3)%3;
 function key(rows,n){let a=rows.map(r=>r.map(mod)),i=0;for(let j=0;j<n;j++){let k=a.findIndex((r,z)=>z>=i&&r[j]);if(k<0)continue;[a[i],a[k]]=[a[k],a[i]];a[i]=a[i].map(x=>mod(x*a[i][j]));for(let k=0;k<a.length;k++)if(k!==i){let c=a[k][j];a[k]=a[k].map((x,z)=>mod(x-c*a[i][z]))}i++}if(a.some(r=>r.slice(0,n).every(x=>x===0)&&r[n]))return "empty";return JSON.stringify(a.slice(0,i))}
 let prefixes=0;
 for(let t=0;t<300;t++){let n=1+rnd(5),rows=Array.from({length:rnd(8)},()=>Array.from({length:n+1},()=>rnd(3))),r=rows.slice().reverse(),k=key(rows,n);if(rows.length)r.push(rows[0].map(x=>mod(2*x)));ck(k===key(r,n),"canonical key");let points=0,other=0;let canonical=k==="empty"?null:JSON.parse(k);for(let x=0;x<3**n;x++){let v=Array.from({length:n},(_,j)=>Math.floor(x/3**j)%3),sat=a=>a.every(row=>mod(dot(row.slice(0,n),v)-row[n])===0);points+=Number(sat(rows));other+=Number(canonical!==null&&sat(canonical));}ck(points===other,"original fibre count");prefixes++}
 // Exact conductor-nine active four-query reconstruction.
 const sc=(a,s)=>a.map(x=>x*s),mul=(a,b)=>{let c=Array(11).fill(0);for(let i=0;i<6;i++)for(let j=0;j<6;j++)c[i+j]+=a[i]*b[j];for(let i=10;i>=6;i--){c[i-3]-=c[i];c[i-6]-=c[i]}return c.slice(0,6)},E=a=>a.map((x,i)=>i%3===0?x:0),q=a=>E(mul(a,a));
 let arithmetic=0;
 for(let t=0;t<300;t++){let c=Array.from({length:6},()=>rnd(9)-4),base=q(c);for(let j=0;j<3;j++){let d=Array.from({length:6},(_,i)=>Number(i===j)),a=sub(sub(q(add(c,d)),base),q(d));ck(a.every((x,i)=>x===2*E(mul(c,d))[i]),"active probe");}arithmetic++}
 return {thermal,energy,gram,prefixes,arithmetic}
}
console.log(JSON.stringify(check73()));
