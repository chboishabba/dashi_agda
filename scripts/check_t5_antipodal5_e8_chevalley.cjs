// DASHI / Johl Brown: selected T5+Q5 chart and transported E8 bracket.
// Reuses standard Eisenstein/tetracode donor in this repository. No native T5 product equivalence.
// Exact integer regression; Gaussian solve is only a candidate generator, every coordinate is reconstructed exactly.
// Run: node scripts/check_t5_antipodal5_e8_chevalley.cjs
const fs = require('node:fs');
const path = require('node:path');
function build(source) {
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const mod=x=>((x%3)+3)%3, tr=[0,1,2], key=x=>x.join(","), dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0), add=(a,b)=>a.map((x,i)=>x+b[i]), neg=a=>a.map(x=>-x);
 const prod=(n)=>n===0?[[]]:prod(n-1).flatMap(a=>tr.map(t=>[...a,t]));
 const G1=source.match(/G1 = \(([^)]+)\)/)[1].split(",").map(Number),G2=source.match(/G2 = \(([^)]+)\)/)[1].split(",").map(Number);
 const M=[...source.match(/M = \(\n([\s\S]*?)\n\)/)[1].matchAll(/\(([^)]+)\)/g)].map(m=>m[1].split(",").map(Number));
 const map=z=>M.map(row=>{let n=dot(row,z.flat());assert(n%3===0,"matrix divisibility");return n/3});
 const norm=([a,b])=>a*a-a*b+b*b, res=([a,b])=>mod(a+b);
 const small=[];for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)small.push([a,b]);
 const units=small.filter(z=>norm(z)===1&&res(z)===1);
 const axial=small.filter(z=>norm(z)===3&&res(z)===0&&(z[0]>0||z[0]===0&&z[1]>0));
 const dirs=prod(2).filter(z=>z.find(x=>x!==0)===1);
 assert(units.length===3&&axial.length===3&&dirs.length===4,"local fibres");
 const roots=[],labels=[],grades=[],eisenstein=[],index=new Map(),labelIndex=new Map();
 for(const x of prod(5)){
   const t=x[4], [u,v,a,b]=x.slice(0,4).map(y=>mod(y-t));
   if([u,v,a,b].every(z=>z===0))continue;
   const c=G1.map((g,i)=>mod(u*g+v*G2[i]));let z=Array.from({length:4},()=>[0,0]);
   if(u||v){let j=0;for(let i=0;i<4;i++)if(c[i]){const s=c[i]===1?1:-1;z[i]=units[mod(s*[a,b,t][j++])].map(q=>s*q)}assert(j===3,"weight three")}
   else {const s=(a||b)===1?1:-1;const d=dirs.findIndex(q=>key(q)===key([mod(s*a),mod(s*b)]));assert(d>=0,"projective chart");z[d]=axial[mod(s*t)].map(q=>s*q)}
   const r=map(z);assert(!index.has(key(r)),"collision");index.set(key(r),roots.length);labelIndex.set(key(x),roots.length);roots.push(r);labels.push(x);grades.push([u,v]);eisenstein.push(z);
 }
 const standard=new Set();for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let a of [-2,2])for(let b of [-2,2]){let r=Array(8).fill(0);r[i]=a;r[j]=b;standard.add(key(r))}
 for(let m=0;m<256;m++){let r=Array.from({length:8},(_,i)=>m>>i&1?-1:1);if(r.filter(x=>x<0).length%2===0)standard.add(key(r))}
 assert(roots.length===240&&roots.every(r=>standard.has(key(r))),"root recognition");
 for(let i=0;i<240;i++)assert(labelIndex.get(key(labels[i].map(x=>mod(-x))))===index.get(key(neg(roots[i]))),"antipode");
 // Simple E8 roots in doubled coordinates; integral coordinates checked by reconstruction.
 const S=[[1,-1,-1,-1,-1,-1,-1,1],[2,2,0,0,0,0,0,0]];
 for(let i=0;i<6;i++){let r=Array(8).fill(0);r[i]=-2;r[i+1]=2;S.push(r)}
 const coords=(basis,r,scale)=>{let a=Array.from({length:8},(_,i)=>[...basis.map(v=>v[i]),r[i]*scale]);for(let j=0;j<8;j++){let k=a.findIndex((row,i)=>i>=j&&Math.abs(row[j])>1e-9);assert(k>=0,"basis singular");[a[k],a[j]]=[a[j],a[k]];let p=a[j][j];a[j]=a[j].map(x=>x/p);for(let i=0;i<8;i++)if(i!==j){let c=a[i][j];a[i]=a[i].map((x,k)=>x-c*a[j][k])}}let out=a.map(row=>Math.round(row[8]));assert(r.every((x,j)=>basis.reduce((s,v,i)=>s+out[i]*v[j],0)===scale*x),"integral coordinate reconstruction");return out};
 const sc=roots.map(r=>coords(S,r,1));
 // A2 Cartan basis: two independent roots in each zero-grade block.
 const H=[];for(let d=0;d<4;d++){let z=Array.from({length:4},()=>[0,0]);z[d]=axial[0];let h=map(z);z[d]=axial[1];let k=map(z);assert(Math.abs(dot(h,k))===4,"A2 block");H.push(h,k)}
 const hc=roots.map(r=>coords(H,r,3));
 // Cartan labels: three diagonal states go to H0,H2,H4; Q5 centre to H6; four directions to H1,H3,H5,H7.
 const cartanLabels=H.map((_,i)=>i%2===1?["Q5",...dirs[(i-1)/2]]:i===6?["Q5",0,0]:["diagonal",i/2]);
 const epsilon=(a,b)=>{let n=0;for(let i=0;i<8;i++){n+=a[i]*b[i];for(let j=0;j<i;j++)n+=a[i]*b[j]*(dot(S[i],S[j])/4)}return n%2===0?1:-1};
 // All coefficients stored as 3 times their value: uniform scale leaves Jacobi invariant.
 const N=248,T=Array.from({length:N},()=>Array.from({length:N},()=>[]));
 let gradePairs=0,rootPairs=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   let out=[];
   if(j<240){let r=add(roots[i],roots[j]),k=index.get(key(r)),e=epsilon(sc[i],sc[j]);
     if(k!==undefined){out=[[k,3*e]];assert(key(grades[k])===key(add(grades[i],grades[j]).map(mod)),"grade");gradePairs+=2}
     else if(r.every(x=>x===0)){out=hc[i].flatMap((v,k)=>v?[[240+k,e*v]]:[]);assert(add(grades[i],grades[j]).every(v=>mod(v)===0),"opposite grade");rootPairs++}
   } else if(i<240){let n=-3*dot(H[j-240],roots[i])/4;assert(Number.isInteger(n),"Cartan integer");if(n)out=[[i,n]]}
   T[i][j]=out;T[j][i]=out.map(([k,c])=>[k,-c]);
 }
 assert(gradePairs===13440&&rootPairs===120,"root pair count");
 return {assert,mod,key,dot,add,neg,prod,G1,G2,M,map,units,axial,dirs,roots,labels,grades,eisenstein,index,labelIndex,S,coords,sc,H,hc,cartanLabels,epsilon,N,T,gradePairs,rootPairs};
}
function audit(source){
 const {assert,roots,N,T,gradePairs,rootPairs,cartanLabels}=build(source);
 const acc=new Int32Array(N);let triples=0,active=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++){
   let touched=[];for(const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]])for(const [l,v] of T[b][c])for(const [m,w] of T[a][l]){acc[m]+=v*w;touched.push(m)}
   for(const m of touched){assert(acc[m]===0,`Jacobi ${i},${j},${k},${m}: ${acc[m]}`);acc[m]=0}triples++;if(touched.length)active++;
 }
 const receipt={roots:roots.length,antipodal:240,ordered_root_sum_grade_pairs:gradePairs,opposite_pairs:rootPairs,cartan:8,dimension:N,distinct_basis_triples:triples,nontrivial_jacobi_triples:active,cartanLabels,central_grade_dimension:32,nonzero_grades:8,dimension_per_nonzero_grade:27};
 return receipt;
}
module.exports={build,audit};
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8')),null,2));
