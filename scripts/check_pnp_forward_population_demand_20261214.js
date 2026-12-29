'use strict';
// Johl Brown / DASHI, agent-assisted. Classical 2-SAT implication SCC (Aspvall, Plass, Tarjan 1979), original labelled positive requirements.
function forwardDemand(n,C,U,B,cap=10000000){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(b,m)=>{if(!b)throw Error(m)};
 let clauses=0,vertices=2*U.length;
 try{
 const bs=new Set(B),post=Array.from({length:n},()=>[]),m=U.length,g=Array.from({length:2*m},()=>[]),rev=Array.from({length:2*m},()=>[]);
 ck(Number.isSafeInteger(cap)&&cap>=0&&new Set(U).size===U.length&&bs.size===B.length&&B.every(r=>Number.isInteger(r)&&r>=0&&r<n),"parameters");pay(n+2*vertices+U.length+B.length);
 for(let i=0;i<m;i++){let j=U[i];ck(Number.isInteger(j)&&j>=0&&j<C.length&&C[j].length===3&&new Set(C[j]).size===3,"original triple");for(let r of C[j]){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");post[r].push(i)}}
 function edge(a,b,r){pay();g[a].push([b,r]);rev[b].push(a)}
 function clause(a,b,r){clauses++;edge(a^1,b,r);edge(b^1,a,r)}
 for(let r=0;r<n;r++){pay();let a=post[r];if(!bs.has(r)){if(!a.length)return {status:"REFUSED",work,clauses,core:[r]};ck(a.length<=2,"nonbinary interior");clause(2*a[0]+1,2*(a[1]??a[0])+1,r)}
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)clause(2*a[i],2*a[j],-1)}
 let seen=new Uint8Array(vertices),order=[];pay(vertices);
 for(let i=0;i<vertices;i++){pay();if(seen[i])continue;let st=[[i,0]];seen[i]=1;while(st.length){pay();let a=st[st.length-1],x=a[0];if(a[1]===g[x].length){order.push(x);st.pop();continue}let y=g[x][a[1]++][0];if(!seen[y]){seen[y]=1;st.push([y,0])}}}
 let comp=new Int32Array(vertices).fill(-1),cc=0;pay(vertices);
 for(let k=order.length-1;k>=0;k--){pay();let i=order[k];if(comp[i]>=0)continue;let q=[i];comp[i]=cc;for(let a=0;a<q.length;a++){pay();for(let y of rev[q[a]]){pay();if(comp[y]<0){comp[y]=cc;q.push(y)}}}cc++}
 for(let i=0;i<m;i++){pay();let a=2*i,b=a+1;if(comp[a]!==comp[b])continue;let core=new Set();
  function path(s,t){let prev=new Int32Array(vertices).fill(-1),label=new Int32Array(vertices).fill(-1),q=[s];pay(2*vertices);prev[s]=s;
   for(let k=0;k<q.length&&prev[t]<0;k++){let x=q[k];pay();for(let [y,r] of g[x]){pay();if(comp[y]===comp[s]&&prev[y]<0){prev[y]=x;label[y]=r;q.push(y)}}}
   ck(prev[t]>=0,"SCC path");for(let x=t;x!==s;x=prev[x]){pay();if(label[x]>=0)core.add(label[x])}
  }
  path(a,b);path(b,a);ck(core.size>0,"all negative clauses satisfiable");return {status:"REFUSED",work,clauses,core:[...core].sort((a,b)=>a-b),components:cc}
 }
 let chosen=[],rows=new Uint8Array(n);pay(n);
 for(let i=0;i<m;i++){pay();if(comp[2*i+1]>comp[2*i]){chosen.push(U[i]);for(let r of C[U[i]]){pay();rows[r]++}}}
 for(let r=0;r<n;r++){pay();ck(rows[r]<=1&&(bs.has(r)||rows[r]===1),"forward original replay")}
 return {status:"WITNESS",work,clauses,components:cc,chosen,missing:[...rows].flatMap((v,r)=>v?[]:[r])}
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,clauses};throw e}
}
function campaign(){
 let s=369991,rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return(s>>>8)%n};let T={fixtures:0,queries:0,subsets:0,capChecks:0,coreChecks:0,coreSubsets:0,witnesses:0,refusals:0};
 for(let t=0;t<600;t++){
  let n=3*(2+rnd(3)),m=2+rnd(9),C=[];for(let j=0;j<m;j++){let a=new Set();while(a.size<3)a.add(rnd(n));C.push([...a])}let U=C.map((_,j)=>j),B=new Set();for(let r=0;r<n;r++)if(C.filter(a=>a.includes(r)).length>2||rnd(3)===0)B.add(r);
  for(let q=0;q<3;q++){
   let all=[];for(let mask=0;mask<2**m;mask++){T.subsets++;let p=new Uint8Array(n);for(let j=0;j<m;j++)if(mask>>j&1)for(let r of C[j])p[r]++;if(p.every(v=>v<=1))all.push(p)}
   let yes=all.some(p=>p.every((v,r)=>B.has(r)||v===1));let z=forwardDemand(n,C,U,[...B]);if((z.status==="WITNESS")!==yes||z.status==="UNKNOWN")throw Error("oracle");if(forwardDemand(n,C,U,[...B],z.work-1).status!=="UNKNOWN")throw Error("cap");T.capChecks++;T.queries++;T.witnesses+=Number(yes);T.refusals+=Number(!yes);
   if(!yes){if(z.core.some(r=>B.has(r)))throw Error("boundary core");for(let p of all){T.coreSubsets++;if(z.core.every(r=>p[r]===1))throw Error("unsound demand")}T.coreChecks++;for(let r of z.core)B.add(r)}else B.add(rnd(n))
  }T.fixtures++;
 }
 return T
}
module.exports={forwardDemand,campaign};if(require.main===module)console.log(JSON.stringify(campaign()));
