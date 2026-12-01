#!/usr/bin/env node
"use strict";
// Finite semantic oracle, not Agda kernel acceptance. n<=3 all frames;
// n=4 reflexive/transitive frames only. No CI dependency.
function regression(){
 const assert=(p,msg)=>{if(!p)throw Error(msg)};
 let maskCases=0,modelWorlds=0,s4Worlds=0,s5Worlds=0,nonS4Drift=0,maskPairs=0;
 const mask=xs=>xs.reduce((m,x)=>m|(1<<x),0);
 const literal=xs=>[0,1,2,3].every(x=>xs.some(y=>y!==x));
 const diverse=m=>(m&(m-1))!==0;
 for(let m=0;m<16;m++){let xs=[0,1,2,3].filter(x=>m&(1<<x));assert(mask(xs)===m&&literal(xs)===diverse(m),"mask");maskCases++;for(let n=0;n<16;n++){let ys=[0,1,2,3].filter(x=>n&(1<<x));assert(mask(xs.concat(ys))===(m|n),"union");maskPairs++;}}
 const evalT=(R,v)=>R.map(row=>literal(v.filter((_,j)=>row[j])));
 const same=(a,b)=>a.every((x,i)=>x===b[i]);
 let modelCount=0;
 for(let n=1;n<=4;n++){
  const limit=1<<(n*n);
  for(let code=0;code<limit;code++){
   const R=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Boolean(code&(1<<(i*n+j)))));
   const refl=R.every((row,i)=>row[i]);
   if(n===4&&!refl)continue;
   const tr=R.every((row,i)=>row.every((a,j)=>!a||R[j].every((b,k)=>!b||R[i][k])));
   if(n===4&&!tr)continue;
   const sym=R.every((row,i)=>row.every((a,j)=>a===R[j][i]));
   for(let vcode=0;vcode<(1<<(2*n));vcode++){
    const v=Array.from({length:n},(_,i)=>(vcode>>(2*i))&3);
    const a=evalT(R,v),b=evalT(R,a.map(Number)),c=evalT(R,b.map(Number)),d=evalT(R,c.map(Number));
    modelCount++;
    for(let i=0;i<n;i++){const xs=v.filter((_,j)=>R[i][j]);assert(a[i]===diverse(mask(xs)),"literal mismatch");modelWorlds++;}
    if(refl&&tr){assert(same(b,c)&&same(c,d),"S4");s4Worlds+=n;if(sym){assert(b.every(x=>!x),"S5");s5Worlds+=n;}}
    else if(!same(b,c))nonS4Drift++;
   }
  }
 }
 // negative controls: pooling collision, incomplete observation, empty fibre.
 assert((1|2)===(3|3)&&literal([0,1])&&!literal([2,2]),"pool collision");
 assert(!literal([0])&&literal([0,1]),"incomplete observation");
 assert(!literal([]),"empty fibre");
 assert(nonS4Drift>0,"non-S4 control");
 return {maskCases,maskPairs,modelCount,modelWorlds,s4Worlds,s5Worlds,nonS4Drift,negativeControls:4};
}
console.log(JSON.stringify(regression(),null,2));
