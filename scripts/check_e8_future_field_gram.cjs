"use strict";
function futureGram(t,c,r,source){
 const ck=(x,m)=>{if(!x)throw Error(m)},key=x=>x.join(","),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(A,x)=>A.map(a=>dot(a,x)),mod=x=>(x%3+3)%3;
 const U=JSON.parse(source.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 function perms(a){return !a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p]))}
 const ps=perms([0,1,2,3,4,5,6,7]).filter(p=>p.every((i,a)=>p.every((j,b)=>dot(t.S[i],t.S[j])===4*c.G[a][b])));ck(ps.length===1,"Dynkin chart");
 const p=ps[0],embed=x=>t.S[0].map((_,j)=>x.reduce((s,v,i)=>s+v*t.S[p[i]][j],0)),index=new Map(t.roots.map((x,i)=>[key(x),i])),coords=new Map(c.roots.map(x=>[key(embed(x)),x])),xs=t.roots.map(x=>coords.get(key(x)));ck(xs.every(Boolean),"root chart");
 const canon=a=>{const m=new Map();return a.map(v=>{if(!m.has(v))m.set(v,m.size);return m.get(v)})},part=canon(xs.map(x=>key(mv(U,x).map(mod))));
 const full=t.S.map(a=>t.roots.map(x=>{let v=2*dot(x,a)/dot(a,a);ck(Number.isInteger(v),"reflection");return index.get(key(x.map((z,k)=>z-v*a[k])))})),selected=[...r.perms,...[c.w,c.g].map(M=>xs.map(x=>index.get(key(embed(mv(M,x))))))];
 function rankMod(A){const p=1009,mod=x=>(x%p+p)%p,M=A.map(a=>a.map(mod));let rank=0;
 for(let j=0;j<M[0].length;j++){let i=M.findIndex((row,k)=>k>=rank&&row[j]);if(i<0)continue;[M[i],M[rank]]=[M[rank],M[i]];let v=M[rank][j],iv=1;for(let k=0;k<p-2;k++)iv=iv*v%p;for(let l=j;l<M[0].length;l++)M[rank][l]=M[rank][l]*iv%p;for(let k=rank+1;k<M.length;k++){let u=M[k][j];if(u)for(let l=j;l<M[0].length;l++)M[k][l]=mod(M[k][l]-u*M[rank][l])}rank++}return rank}
 ck(rankMod(t.roots)===8,"coordinate rank");
 function orbit(gens,expected){ck(gens.every(g=>new Set(g).size===240&&g.every(Number.isInteger)),"permutations");const seen=new Set([key(part)]),q=[part];
 for(let k=0;k<q.length;k++)for(const g of gens){const b=[];g.forEach((j,i)=>b[j]=q[k][i]);let a=canon(b),s=key(a);if(!seen.has(s)){seen.add(s);q.push(a)}ck(q.length<=10000,"orbit cap")}
 ck(q.length===expected,"orbit count");const A=Array.from({length:240},()=>Array(240).fill(0));let triples=0;
 for(const a of q){let groups=[];for(let i=0;i<240;i++)(groups[a[i]]??=[]).push(i);for(const g of groups){ck(g.length===3&&t.roots[0].every((_,k)=>g.reduce((s,i)=>s+t.roots[i][k],0)===0),"zero triple");triples++;for(const i of g)for(const j of g)A[i][j]++}}
 let separated=0;const pairCounts={};for(let i=0;i<240;i++)for(let j=0;j<240;j++){let k=dot(t.roots[i],t.roots[j]);(pairCounts[k]??=new Set()).add(A[i][j]);if(i<j&&A[i][j]<q.length)separated++}
 ck(rankMod(A)===232&&separated===28680,"rank and separation");return {orbit:q.length,triples,exactRank:232,kernel:8,separated,pairCounts:Object.fromEntries(Object.entries(pairCounts).map(([k,v])=>[k,[...v]]))}
 }
 return {selected:orbit(selected,1120),full:orbit(full,2240),coordinateRank:8}
}
const fs=require("node:fs"),path=require("node:path"),read=p=>fs.readFileSync(path.join(__dirname,p),"utf8");
const {build}=require("./check_t5_antipodal5_e8_chevalley.cjs"),{audit}=require("./check_e8_coxeter_golden_phase_weld.cjs"),{liftAudit}=require("./check_t5_antipodal5_e8_rotation_lift.cjs");
const t=read("check_tetracode_e8_explicit_map.py"),c=read("exceptional_e8_centralizer_transport.py");
console.log(JSON.stringify(futureGram(build(t),audit(c,true),liftAudit(t,build,true),c),null,2));
