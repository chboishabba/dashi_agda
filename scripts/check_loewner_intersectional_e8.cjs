// JMD/DASHI. Original E8 source geometry; exact integer finite controls only.
const fs=require('node:fs'), path=require('node:path');
function audit(source) {
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const mod=x=>(x%3+3)%3, key=x=>x.join(","), id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const mv=(A,x)=>A.map(r=>r.reduce((s,v,i)=>s+v*x[i],0)), mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,i)=>s+v*B[i][j],0)));
 const pow=(A,n)=>{let R=id(A.length);while(n--)R=mm(A,R);return R};
 const U=JSON.parse(source.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 const edges=JSON.parse("["+source.match(/edges = \(\((.*?)\)\)/)[1].replace(/\),\(/g,"],[").replace(/^/,"[").replace(/$/," ]")+"]");
 const G=id(8).map(r=>r.map(x=>2*x)); for(const [i,j] of edges)G[i][j]=G[j][i]=-1;
 const refl=Array.from({length:8},(_,i)=>id(8).map((r,j)=>r.map((v,k)=>v-(i===j?G[i][k]:0))));
 let c=id(8);for(const A of refl)c=mm(A,c);
 const w=pow(c,10),g=pow(c,6),gi=pow(g,4),F=id(8).map((r,i)=>r.map((v,j)=>v+g[i][j]+gi[i][j]));
 const actors=[w,g,F,id(8).map(r=>r.map(x=>-x))];
 const words=n=>Array.from({length:3**n},(_,k)=>Array.from({length:n},(_,i)=>Math.floor(k/3**i)%3));
 const X=words(8),idx=x=>x.reduce((s,v,i)=>s+mod(v)*3**i,0),pi=X.map(x=>idx(mv(U,x))),bins=Array.from({length:81},()=>[]);
 pi.forEach((v,i)=>bins[v].push(i));assert(bins.every(b=>b.length===81),"fibres");
 const roots=[id(8)[0]], seen=new Set([key(roots[0])]);for(let i=0;i<roots.length;i++)for(const A of refl){let y=mv(A,roots[i]);if(!seen.has(key(y))){seen.add(key(y));roots.push(y)}}
 assert(roots.length===240,"roots");
 const h=Array(X.length).fill(0),occupied=new Set();for(const x of roots){let i=idx(x);assert(!occupied.has(i),"distinct root residues");occupied.add(i);h[i]=mv(G,x)[0]}
 const push=f=>bins.map(b=>b.reduce((s,i)=>s+f[i],0)), energy=f=>push(f.map(v=>v*v));
 assert(push(h).every(v=>v===0),"signed cancellation");
 const q=energy(h),total=q.reduce((a,b)=>a+b,0);assert(total===120,"signed energy");
 let actorChecks=0;for(const A of actors){const perm=X.map(x=>idx(mv(A,x)));assert(new Set(perm).size===X.length,"actor bijective"); const coarse=bins.map(b=>pi[perm[b[0]]]);assert(new Set(coarse).size===81,"coarse bijective");assert(perm.every((j,i)=>pi[j]===coarse[pi[i]]),"square");assert(push(perm.map(i=>h[i])).every(v=>v===0),"persistent invisible wave");actorChecks+=X.length}
 // Same mean and energy, different interference against fixed h.
 const minus=h.map(v=>-v); assert(key(energy(minus))===key(q),"energy sign blindness");
 assert(energy(h.map((v,i)=>v+minus[i])).every(v=>v===0),"destructive");
 assert(energy(h.map(v=>2*v)).every((v,i)=>v===4*q[i]),"constructive");
 // Exact integer Eisenstein coordinates. C is top minus middle.
 const C=([a,b])=>{const vals=[a,b,0],order=[0,1,2].sort((i,j)=>vals[i]-vals[j]),j=order[2],d=vals[j]-vals[order[1]];return [[d,0],[0,d],[-d,-d]][j]};
 const sub=(x,y)=>x.map((v,i)=>v-y[i]),neg=x=>x.map(v=>-v), norm=x=>Math.max(...x.map(Math.abs));
 const grid=Array.from({length:33**2},(_,i)=>[i%33-16,Math.floor(i/33)-16]), pair=new Set();
 for(const x of grid){assert(key(sub(C(x),C(neg(x))))===key(x),"antipodal reopening");pair.add(key([...C(x),...C(neg(x))]));}
 assert(pair.size===grid.length,"two-query separation");
 // Lipschitz in sup coefficient norm, exact all 65,536? use full pair loop.
 let lipschitz=0;for(const x of grid)for(const y of grid){assert(norm(sub(C(x),C(y)))<=2*norm(sub(x,y)),"Lipschitz");lipschitz++}
 return {roots:roots.length,coarse:bins.length,fine:X.length,actorChecks,signedMeanNonzero:push(h).filter(Boolean).length,energyNumerator:total,energyNonzeroFibres:q.filter(Boolean).length,constructiveEnergyNumerator:4*total,destructiveEnergyNumerator:0,antipodalStates:grid.length,lipschitzChecks:lipschitz};
}
console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8')),null,2));
