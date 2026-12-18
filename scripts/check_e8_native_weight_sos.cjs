// Johl Brown / DASHI, ChatGPT-assisted. Original trace weights and classical sum-of-squares prior art.
function audit(data){
 const I=Array.from({length:8},(_,i)=>i),phi=[1,1,0,-1,-1,-1,0,1,1],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(v,s)=>{if(!v)throw Error(s)},add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)),scale=(a,n)=>a.map(t=>t*n),mul=(a,b)=>{if(!a.length)return [];let c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c},sum=a=>a.reduce(add,[]),red=a=>{let c=a.slice();for(let i=c.length-1;i>=8;i--){let v=c[i];for(let j=0;j<9;j++)c[i-8+j]-=v*phi[j]}return I.map(i=>c[i]||0)},pow=n=>red([...Array(n).fill(0),1]),u=red(add(pow(1),pow(29))),um=n=>{let x=[1];while(n--)x=red(mul(x,u));return x},fromT=c=>red(sum(c.map((v,i)=>scale(um(i),v))));
 const parse=(name,n)=>{let a=data.split("\n").filter(l=>l.startsWith(name+" ")&&l.includes(" = (P.real"));ok(a.length===n,name);return a.map(l=>Array.from(l.matchAll(/P\.real \(\((?:\+ (\d+)|-\[1\+ (\d+) \])\) \/ 1\)/g),m=>m[1]!==undefined?+m[1]:-1-Number(m[2])))};
 const rows=parse("forward",64),V=I.map(i=>rows.slice(i*8,i*8+8)),W=parse("weight",8);
 const lower=[[264,[0,4,0,-1]],[1,[1,-8,0,2]],[4,[4,-8,-1,2]]].map(([c,v])=>[c,fromT(v)]),upper=[[6285,[4,0,-1,1]],[14521,[4,1,-1,0]],[3471,[5,0,-2,1]],[1851,[5,1,-2,0]]].map(([c,v])=>[c,fromT(v)]);
 const factor=(v,i)=>sum(I.map(j=>scale(V[i][j],v[j]))),norm=(v,i)=>mul(factor(v,i),factor(v,7-i));
 let checks=0;const witnesses={lower:[],upper:[]};
 for(const [name,terms,a,b,c] of [["lower",lower,-300,300,3],["upper",upper,582000,-58200,582]])for(const i of I){
  const pos=add([c],sum(terms.map(([n,v])=>scale(norm(v,i),n)))),gap=add([a],scale(W[i],b)),diff=add(pos,scale(gap,-1)),work=diff.slice(),quot=Array(7).fill(0);
  for(let j=work.length-1;j>=8;j--){const t=work[j];if(j-8>=quot.length)ok(t===0,"degree");else quot[j-8]=t;for(let k=0;k<9;k++)work[j-8+k]-=t*phi[k]}
  ok(work.every(v=>v===0),"remainder "+name+i);ok(eq(pos,add(gap,mul(quot,phi))),"literal padding "+name+i);checks+=2;witnesses[name].push(quot);
 }
 for(const [c,v] of [...lower,...upper])for(const i of I){ok(c>0&&eq(red(factor(v,i)),red(factor(v,7-i))),"real norm factor");checks++}
 return {lower,upper,witnesses,checks,scope:"exact integer polynomial identities against literal Agda source tables; no Agda kernel execution"};
}
const fs=require('node:fs'),path=require('node:path');console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'../DASHI/Cognition/Teleodynamics/T5E8NativeBishopMetricDataExact.agda'),'utf8')),null,2));
