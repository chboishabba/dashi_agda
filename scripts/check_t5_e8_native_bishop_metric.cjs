// Johl Brown / DASHI. Replay the literal committed Agda polynomial
// coefficients and quotient certificates, including lengths.
// Exact integer arithmetic; not an Agda kernel receipt.
const fs=require('node:fs'),path=require('node:path');
const audit=function audit(s){
 const phi=[1,1,0,-1,-1,-1,0,1,1],zero=Array(8).fill(0),modes=[1,7,11,13,17,19,23,29];
 const parse=(name,arity)=>{let result=[];for(const l of s.split("\n"))if(l.startsWith(name+" ")&&l.includes(" = (P.real ")){let [lhs,rhs]=l.split(" = ");let vals=[...rhs.matchAll(/P\.real \(\((?:\+ (\d+)|-\[1\+ (\d+) \])\) \/ 1\)/g)].map(m=>m[1]!==undefined?+m[1]:-1-+m[2]);if(!vals.length)throw Error(l);result.push(vals)}if(result.length!==8**arity)throw Error(name+" "+result.length);return arity===2?Array.from({length:8},(_,i)=>result.slice(i*8,i*8+8)):result};
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)),mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c},sum=a=>a.reduce(add,[]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),assert=(v,m)=>{if(!v)throw Error(m)},mon=n=>Array.from({length:Math.max(9,n+1)},(_,i)=>+(i===n));
 const V=parse("forward",2),U=parse("conjugateForward",2),L=parse("inverse15",2),W=parse("weight",1),G=parse("metricTarget",2);let checks=0;
 for(const [name,a,b] of [["left",L,V],["right",V,L],["metric",null,null]]){let Q=parse(name+"Quotient",2),T=parse(name+"Target",2);for(let i=0;i<8;i++)for(let j=0;j<8;j++){let p=sum(Array.from({length:8},(_,k)=>name==="metric"?mul(mul(W[k],V[k][i]),U[k][j]):mul(a[i][k],b[k][j])));assert(eq(p,add(T[i][j],mul(Q[i][j],phi))),name+" "+i+","+j);checks++}}
 for(const [name,A,reverse] of [["forward",V,false],["conjugateForward",U,true]]){const Q=parse(name+"PowerQuotient",2);for(let i=0;i<8;i++)for(let j=0;j<8;j++){let n=modes[i]*j%30;if(reverse)n=(30-n)%30;assert(eq(mon(n),add(A[i][j],mul(Q[i][j],phi))),name+" power");checks++}}
 for(let i=0;i<8;i++)for(let j=0;j<8;j++){assert(eq(U[i][j],V[7-i][j]),"conjugate");checks++}
 return {exactSourceCoefficientCertificates:320,oppositeModeChecks:64,total:checks};
};
if(require.main===module) console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'../DASHI/Cognition/Teleodynamics/T5E8NativeBishopMetricDataExact.agda'),'utf8')),null,2));
module.exports={audit};
