// Johl Brown / DASHI, ChatGPT-assisted. Classical cyclotomic trace and Elser–Sloane geometry.
function audit(data){
 const assert=(b,s)=>{if(!b)throw Error(s)},I=Array.from({length:8},(_,i)=>i), modes=[1,7,11,13,17,19,23,29],phi=[1,1,0,-1,-1,-1,0,1,1];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)),scale=(a,s)=>a.map(x=>x*s);
 const mul=(a,b)=>{if(!a.length)return [];let c=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const sum=a=>a.reduce(add,[]),red=a=>{let c=a.slice();for(let i=c.length-1;i>=8;i--){let t=c[i];for(let j=0;j<9;j++)c[i-8+j]-=t*phi[j]}return I.map(i=>c[i]||0)},am=(a,b)=>red(mul(a,b)),k=n=>red([n]),mod=n=>(n%30+30)%30,pow=n=>red([...Array(n).fill(0),1]);
 const parse=(name,count)=>{let l=data.split("\n").filter(l=>l.startsWith(name+" ")&&l.includes(" = (P.real"));assert(l.length===count,"table "+name+" "+l.length);return l.map(l=>Array.from(l.matchAll(/P\.real \(\((?:\+ (\d+)|-\[1\+ (\d+) \])\) \/ 1\)/g),m=>m[1]!==undefined?+m[1]:-1-Number(m[2])))};
 const matrix=name=>{let a=parse(name,64);return I.map(i=>a.slice(i*8,i*8+8))};
 const V=matrix("forward"),B=matrix("inverse15"),Vc=matrix("conjugateForward"),W=parse("weight",8),L=matrix("leftTarget"),R=matrix("rightTarget"),G=matrix("metricTarget"),Lq=matrix("leftQuotient"),Rq=matrix("rightQuotient"),Gq=matrix("metricQuotient"),Fq=matrix("forwardPowerQuotient"),Cq=matrix("conjugateForwardPowerQuotient");
 const gram=[[2,-1,0,1,-1,1,0,-1],[-1,2,-1,0,1,-1,1,0],[0,-1,2,-1,0,1,-1,1],[1,0,-1,2,-1,0,1,-1],[-1,1,0,-1,2,-1,0,1],[1,-1,1,0,-1,2,-1,0],[0,1,-1,1,0,-1,2,-1],[-1,0,1,-1,1,0,-1,2]];
 let literal=0,field=0,weight=0,projection=0;
 const check=(a,b,label)=>{assert(eq(a,b),label+" "+JSON.stringify(a)+" != "+JSON.stringify(b));literal++};
 for(let i of I)for(let j of I){
 check(sum(I.map(t=>mul(B[i][t],V[t][j]))),add(L[i][j],mul(Lq[i][j],phi)),"literal left");
 check(sum(I.map(t=>mul(V[i][t],B[t][j]))),add(R[i][j],mul(Rq[i][j],phi)),"literal right");
 check(sum(I.map(t=>mul(mul(W[t],V[t][i]),Vc[t][j]))),add(G[i][j],mul(Gq[i][j],phi)),"literal metric");
 check(add([...Array(mod(modes[i]*j)).fill(0),1],Array(31).fill(0)),add(V[i][j],mul(Fq[i][j],phi)),"literal forward power");
 check(add([...Array(mod(-modes[i]*j)).fill(0),1],Array(31).fill(0)),add(Vc[i][j],mul(Cq[i][j],phi)),"literal inverse power");
 assert(eq(red(V[i][j]),pow(mod(modes[i]*j)))&&eq(red(Vc[i][j]),pow(mod(-modes[i]*j))),"powers");field+=2;
 assert(eq(L[i][j],[15*(i===j)])&&eq(R[i][j],[15*(i===j)])&&eq(G[i][j],[15*gram[i][j]]),"targets");field+=3;
 }
 for(let i of I){const w=red(W[i]),w2=am(w,w),w3=am(w2,w),w4=am(w3,w);assert(eq(red(sum([w4,scale(w3,-15),scale(w2,60),scale(w,-90),[45]])),k(0)),"quartic");weight++;assert(eq(red(sum(w.map((a,j)=>scale(pow(mod(-j)),a)))),w),"real weight");weight++}
 // Scale projectors by 10 to preserve literal integer polynomial arithmetic.
 const eye=I.map(i=>I.map(j=>+(i===j))),step=I.map(i=>I.map(j=>j<7?+(i===j+1):-phi[i])),mm=(a,b)=>I.map(i=>I.map(j=>I.reduce((s,t)=>s+a[i][t]*b[t][j],0))),ma=(a,b)=>a.map((row,i)=>row.map((x,j)=>x+b[i][j])),ms=(a,k)=>a.map(row=>row.map(x=>x*k)),mp=(a,n)=>{let b=eye;while(n--)b=mm(a,b);return b};
 const F=ma(eye,ma(mp(step,6),mp(step,24))),s=red(add(scale(red(sum([[1],pow(6),pow(24)])),2),[-1]));
 assert(eq(am(s,s),k(5)),"squared golden");projection++;
 const rm=a=>a.map(row=>row.map(k)),aa=(a,b)=>red(add(a,b)),mmr=(a,b)=>I.map(i=>I.map(j=>I.reduce((t,u)=>aa(t,am(a[i][u],b[u][j])),k(0)))),msr=(a,b)=>a.map(row=>row.map(x=>am(x,b))),mar=(a,b)=>a.map((row,i)=>row.map((x,j)=>aa(x,b[i][j])));
 const N=sign=>mar(rm(ms(eye,5)),msr(rm(ma(ms(F,2),ms(eye,-1))),scale(s,sign))),np=N(1),nm=N(-1);
 const mc=(a,b,label)=>{assert(eq(a,b),label);projection+=64};
 mc(mmr(np,np),msr(np,k(10)),"P+");mc(mmr(nm,nm),msr(nm,k(10)),"P-");mc(mmr(np,nm),rm(ms(eye,0)),"orthogonal");mc(mar(np,nm),rm(ms(eye,10)),"complete");
 for(const [n,physical] of [[np,true],[nm,false]]){
 const sel=t=>[1,11,19,29].includes(modes[t])===physical;
 mc(mmr(V,n),V.map((row,i)=>row.map(a=>scale(a,sel(i)?10:0))),"mode selection");
 const moment=I.map(i=>I.map(j=>I.filter(sel).reduce((s,t)=>aa(s,am(am(W[t],V[t][i]),Vc[t][j])),k(0))));
 mc(msr(moment,k(2)),msr(mmr(rm(gram),n),k(3)),"split weighted trace");
 }
 return {literalPolynomialCertificates:literal,fieldChecks:field,weightChecks:weight,projectorChecks:projection,strictWeightBounds:[1,10],weightQuartic:[45,-90,60,-15,1],scope:"exact coefficient and polynomial list arithmetic; no Agda kernel run"};
}
const fs=require('fs'),path=require('path');console.log(JSON.stringify(audit(fs.readFileSync(path.join(__dirname,'../DASHI/Cognition/Teleodynamics/T5E8NativeBishopMetricDataExact.agda'),'utf8')),null,2));
