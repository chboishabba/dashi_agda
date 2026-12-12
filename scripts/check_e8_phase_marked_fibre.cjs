// Johl Brown / DASHI, ChatGPT-assisted. Classical cyclic DFT and finite character orthogonality. Original root/U geometry reused.
function phaseAudit(source,c){
 const ck=(x,m)=>{if(!x)throw Error(m)},mod=x=>(x%3+3)%3,key=x=>x.join(","),dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),mv=(A,x)=>A.map(a=>dot(a,x)),eq=(a,b)=>key(a)===key(b);
 const U=JSON.parse(source.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 const {roots,w,D}=c,Q=x=>mv(U,x).map(mod),by=new Map(),e=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j)));
 for(const x of roots){let k=key(Q(x));if(!by.has(k))by.set(k,[]);by.get(k).push(x)}
 ck(by.size===80,"original 80 fibres");
 const triples=[...by.values()].map(g=>{const x=g[0],y=mv(w,x),z=mv(w,y);ck(g.length===3&&g.some(a=>eq(a,y))&&g.some(a=>eq(a,z))&&eq(mv(w,z),x),"actual C3 orbit");return [x,y,z]});
 const directions=triples.map(([x,y,z])=>{let d=y.map((v,i)=>mod(v-x[i]));ck(eq(z.map((v,i)=>mod(v-y[i])),d)&&d.some(Boolean),"affine line");return d});
 ck(new Set(directions.map(key)).size===80,"all 80 nonzero directions");
 ck(directions.every(d=>Q(d).every(v=>v===0)),"directions in original kernel");
 let choices=null;for(let a=0;a<8&&!choices;a++)for(let b=a+1;b<8&&!choices;b++)for(let c=b+1;c<8&&!choices;c++)for(let d=c+1;d<8;d++)if(directions.every(v=>[a,b,c,d].some(i=>v[i]))){choices=[a,b,c,d];break}
 ck(choices,"four coordinate marks span dual kernel");
 const probes=[Array(8).fill(0),...choices.flatMap(i=>[e[i],e[i].map(v=>-v)])];
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],omega=[[1,0],[0,1],[-1,-1]],conj=([a,b])=>[a-b,-b],norm=([a,b])=>a*a-a*b+b*b;
 const sum=a=>a.reduce(add,[0,0]),weight=(p,x)=>omega[mod(dot(p,x))];
 let coeff=0,reopen=0,energy=0,normalizerChecks=0;const selectorCounts=choices.map(()=>0);
 for(let i=0;i<triples.length;i++){
  const g=triples[i],d=directions[i],j=choices.findIndex(k=>d[k]);selectorCounts[j]++;
  const selected=[probes[0],probes[1+2*j],probes[2+2*j]];
  const rows=selected.map(p=>g.map(x=>weight(p,x)));
  for(let a=0;a<3;a++)for(let b=0;b<3;b++){ck(eq(sum(rows.map(row=>mul(conj(row[a]),row[b]))),[a===b?3:0,0]),"actual Fourier matrix inverse");coeff++}
  for(let s=0;s<17;s++){const f=g.map((_,k)=>[(i*11+s*3+k*7)%23-11,(i*5+s*7+k*3)%19-9]),y=rows.map(row=>sum(row.map((a,k)=>mul(a,f[k]))));
   for(let k=0;k<3;k++){ck(eq(sum(rows.map((row,l)=>mul(conj(row[k]),y[l]))),f[k].map(v=>3*v)),"reopen");reopen++}
   ck(y.reduce((s,x)=>s+norm(x),0)===3*f.reduce((s,x)=>s+norm(x),0),"Parseval");energy++;
  }
 }
 // In symmetric 0,± character schedules, <=3 pairs cannot separate
 // all lines: exhaust every three-coordinate subset (general linear lower
 // bound is dimension of K, not a claim about arbitrary unsymmetric sets).
 let failures=0;for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=b+1;c<8;c++){ck(directions.some(v=>!v[a]&&!v[b]&&!v[c]),"three coordinates insufficient");failures++}
 // Full diagonal μ3 character group on Λ/3Λ. Each distinct root residue
 // separates by a coordinate, including antipodes. Orthogonality implies
 // all-character twirl of each fibre projection is I/3.
 const residues=new Set(roots.map(x=>key(x.map(mod))));ck(residues.size===240,"distinct root residues");
 let twirl=0;for(const g of triples)for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  let counts=[0,0,0];for(let k=0;k<3**8;k++){let p=e.map((_,h)=>Math.floor(k/3**h)%3);counts[mod(dot(p,g[i].map((v,h)=>v-g[j][h]))) ]++}
  ck(eq(counts,i===j?[6561,0,0]:[2187,2187,2187]),"all character twirl");twirl++;
 }
 return {fibres:triples.length,nonzeroKernelDirections:directions.length,coordinateMarks:choices,selectorCounts,globalProbeRows:probes.length,adaptiveRowsPerFibre:3,inverseCoefficientChecks:coeff,reconstructionChecks:reopen,parsevalChecks:energy,threeCoordinateNegativeControls:failures,fullTorusTwirlEntries:twirl,distinctRootResidues:residues.size};
}
const fs=require('node:fs'),path=require('node:path');
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const s=fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8');
console.log(JSON.stringify(phaseAudit(s,audit(s,true)),null,2));
