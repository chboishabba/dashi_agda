// Johl Brown / DASHI: independent exact regression of the original
// Table-I lattice inverse and constructive root-descent certificates.
// Classical E8, Elser/Sloane 1987 retain attribution. Supplementary to
// check_e8_elser_sloane_window.cjs; no replacement window or prover run.
function audit(source,coxeterAudit){
 const c=coxeterAudit(source,true);
 const C=[[-1,0,-1,1,1,0,0,0],[1,-2,1,-1,1,0,0,0],[-1,2,-1,-1,1,0,0,0],[-1,0,1,-1,1,0,-2,0],[1,0,-1,-1,1,0,0,2],[-1,0,1,-1,-1,2,0,0],[-1,0,-1,1,-1,0,0,2],[-1,0,1,-1,1,-2,2,0]];
 const B=[[0,-2,-2,0,2,0,-2,0],[1,-5,-3,1,3,1,-3,1],[2,-6,-6,2,4,2,-4,2],[3,-5,-5,1,3,1,-3,1],[3,-3,-3,1,3,1,-3,1],[2,-2,-2,0,2,2,-2,0],[1,-1,-1,-1,1,1,-1,1],[1,-3,-3,1,3,1,-1,1]];
 const S=[[2,0,0,0,1,1,1,1],[0,2,0,0,-1,1,1,-1],[0,0,2,0,-1,-1,1,1],[0,0,0,2,-1,1,-1,1],[1,-1,-1,-1,0,0,0,0],[1,1,-1,1,0,0,0,0],[1,1,1,-1,0,0,0,0],[1,-1,1,1,0,0,0,0]];
 const I=C.map((r,i)=>r.map((_,j)=>+(i===j))),T=a=>a[0].map((_,j)=>a.map(r=>r[j])),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(a,x)=>a.map(r=>dot(r,x)),mm=(a,b)=>a.map(r=>T(b).map(s=>dot(r,s))),scale=(a,k)=>a.map(r=>r.map(x=>k*x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(p,m)=>{if(!p)throw Error(m)};
 const K=S.map((r,i)=>r.map((x,j)=>x-I[i][j]));
 ok(eq(mm(B,C),scale(I,4))&&eq(mm(C,B),scale(I,4)),"literal chart inverse");
 ok(eq(mm(T(C),C),scale(c.G,4)),"original source metric");
 ok(eq(mm(S,C),scale(mm(C,c.F),2)),"original golden action");
 ok(eq(mm(K,K),scale(I,5))&&eq(T(K),K),"literal complementary projectors");
 const mod=(n,p)=>(n%p+p)%p,lat=x=>x.every(a=>mod(a,2)===mod(x[0],2))&&mod(x.reduce((s,a)=>s+a,0),4)===0;
 const roots=new Set();let pairRoots=0,halfRoots=0;
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let a of [-2,2])for(let b of [-2,2]){let v=I[i].map((_,k)=>k===i?a:k===j?b:0);ok(lat(v)&&dot(v,v)===8,"pair root");roots.add(v.join(","));pairRoots++}
 for(let n=0;n<256;n++){let v=I[0].map((_,i)=>n>>i&1?-1:1);if(lat(v)){ok(dot(v,v)===8,"half root");roots.add(v.join(","));halfRoots++}}
 ok(roots.size===240&&c.roots.every(r=>roots.has(mv(C,r).join(","))),"exact original root set");
 let residueChecks=0,admittedResidues=0;
 for(let n=0;n<65536;n++){let x=I[0].map((_,i)=>n>>(2*i)&3),valid=lat(x),integral=mv(B,x).every(a=>mod(a,4)===0);
  ok(valid===integral,"all residue classes chart iff");residueChecks++;if(valid)admittedResidues++}
 let points=0,steps=0,reconstructionChecks=0,maxSteps=0;
 function step(x){for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)if(Math.abs(x[i])+Math.abs(x[j])>=4)return I[0].map((_,k)=>k===i?(x[i]>=0?2:-2):k===j?(x[j]>=0?2:-2):0);ok(x.every(a=>Math.abs(a)===1),"remaining nonzero root");return x.slice()}
 function descend(x){ok(lat(x),"input lattice");let v=x.slice(),sum=Array(8).fill(0),n=0;
  let u=mv(B,x);ok(u.every(a=>a%4===0)&&eq(mv(C,u.map(a=>a/4)),x),"integer reverse witness");reconstructionChecks++;
  while(v.some(Boolean)){let r=step(v),a=dot(v,v),d=dot(v,r);ok(roots.has(r.join(","))&&d>=8,"root step");let y=v.map((a,i)=>a-r[i]);ok(lat(y)&&dot(y,y)<=a-8,"norm descent");sum=sum.map((a,i)=>a+r[i]);v=y;steps++;n++}
  ok(eq(x,sum)&&8*n<=dot(x,x),"constructive root sum inequality");maxSteps=Math.max(maxSteps,n);points++;
 }
 // Entire box [-2,2]^8 intersected with the original lattice.
 for(let n=0;n<390625;n++){let j=n,v=I[0].map(()=>{let x=j%5-2;j=Math.floor(j/5);return x});if(lat(v))descend(v)}
 // Independent larger original lattice points.
 for(let n=0;n<256;n++){let v=I[0].map((_,i)=>((n*17+i*31+n*i*7)%21)-10);descend(mv(C,v))}
 return {pairRoots,halfRoots,residueChecks,admittedResidues,points,steps,reconstructionChecks,maxSteps};
}
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeterAudit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
if(require.main===module)console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8'),coxeterAudit),null,2));
module.exports={audit};
