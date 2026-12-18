// Johl Brown / DASHI. Independent exact polynomial/matrix audit of original
// native Bishop Coxeter phase receiver; classical cyclotomic data retained.
// Arithmetic only, not an Agda or Lean kernel receipt.
const fs=require('node:fs'),path=require('node:path');
const audit=function audit(source){
 const assert=(p,m)=>{if(!p)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),phi=[1,1,0,-1,-1,-1,0,1,1],one=[1,0,0,0,0,0,0,0],zero=one.map(()=>0);
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)),neg=a=>a.map(x=>-x),mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c},plus=n=>{let p=Array(n+1).fill(0);p[0]=p[n]=1;return p},reduce=a=>{let c=a.slice();for(let i=c.length-1;i>=8;i--){let k=c[i];for(let j=0;j<=8;j++)c[i-8+j]-=k*phi[j]}return Array.from({length:8},(_,i)=>c[i]||0)};
 const xp=n=>{let p=Array(n+1).fill(0);p[n]=1;return reduce(p)},modes=[1,7,11,13,17,19,23,29],units=[];
 assert(eq(mul(mul(plus(3),plus(5)),phi),mul(plus(1),plus(15))),"factorization");
 let roots=0,earlier=0,modeReductions=0,goldenChecks=0;
 const infl=m=>add(add(one,xp(6*m)),xp(24*m)),gold=infl(1);
 for(let k=1;k<=30;k++){if(eq(xp(k),one)){assert(k===30,"primitive");roots++}else earlier++}
 for(const m of modes){const x=xp(m),pows=phi.map((c,k)=>xp(k*m).map(v=>c*v));assert(eq(pows.reduce(add,zero),zero),"mode root");assert(eq(xp(15*m),neg(one)),"half");for(const k of [3,5,6,15,24]){assert(eq(xp(k*m),xp(k*m%30)),"mode reduction");modeReductions++}assert(![0,15].includes(3*m%30)&&![0,15].includes(5*m%30),"apart");const y=infl(m);assert(eq(reduce(add(add(mul(y,y),neg(y)),neg(one))),zero),"golden poly");assert(eq(y,[1,11,19,29].includes(m)?gold:add(one,neg(gold))),"split");goldenChecks+=2;units.push({m,power6:6*m%30,power24:24*m%30,physical:[1,11,19,29].includes(m)})}
 const readMatrix=name=>{const marker=name+" (v8 a b c d e f g h) = v8\n",i=source.indexOf(marker);assert(i>=0,name);const rows=source.slice(i+marker.length).split("\n").slice(0,8).map(x=>x.trim());return rows.map(row=>{let e=row.replace(/\(-\[1\+ (\d+) \]\)/g,(_,n)=>`(-${+n+1})`).replace(/\(\+ (\d+)\)/g,(_,n)=>`(${n})`);assert(/^[a-h0-9+*()\s-]+$/.test(e),"matrix expression");let fun=new Function(...'abcdefgh',`return ${e}`);return Array.from({length:8},(_,j)=>fun(...Array.from({length:8},(_,k)=>+(k===j))))})};
 const step=readMatrix("zetaStep"),F=readMatrix("goldenPolynomial"),B=readMatrix("toLattice"),Bi=readMatrix("fromLattice"),c=readMatrix("coxeter"),cols=A=>Array.from({length:8},(_,j)=>A.map(r=>r[j])),mm=(A,B)=>A.map(r=>cols(B).map(col=>r.reduce((s,a,i)=>s+a*col[i],0))),I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j))),ma=(A,B)=>A.map((r,i)=>r.map((v,j)=>v+B[i][j]));
 assert(eq(mm(B,Bi),I)&&eq(mm(Bi,B),I),"chart inverse");assert(eq(mm(c,B),mm(B,step)),"original Coxeter weld");
 let matrixComparisons=0;
 for(let k=0;k<8;k++){assert(eq(cols(step)[k],xp(k+1)),"companion column");assert(eq(cols(F)[k],reduce(mul(gold,xp(k)))),"golden column");matrixComparisons+=2;}
 let power=I;for(let k=1;k<=30;k++){power=mm(step,power);if(k>=2){assert(eq(power,readMatrix("zetaPower"+k)),"source power matrix "+k);matrixComparisons+=64;}}
 assert(eq(F,ma(ma(I,readMatrix("zetaPower6")),readMatrix("zetaPower24"))),"golden actor decomposition");
 return {primitiveIdentity:roots,earlierNonidentity:earlier,primitiveModes:modes.length,modeReductions,goldenChecks,matrixComparisons,chartInverse:true,originalCoxeterWeld:true,units};
};
if(require.main===module) console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'../DASHI/Cognition/Teleodynamics/T5E8CoxeterCyclotomicChartExact.agda'),'utf8')),null,2));
module.exports={audit};
