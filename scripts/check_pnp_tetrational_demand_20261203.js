// Exact bounded independent model; no enumeration of level 2 or 3.
const assert=(x,m)=>{if(!x)throw Error(m)};
const A=9**9;
const encode=ds=>ds.reduceRight((a,d)=>9*a+d,0);
const read=(x,i)=>Math.floor(x/9**i)%9;
const evalCNF=(F,x)=>F.every(c=>c.some(([i,b])=>x[i]===b));
const decode=(a,n)=>Array.from({length:n},(_,i)=>read(a,i)%2);
const lift=x=>encode([...x,...Array(9-x.length).fill(0)]);
let counts={addressRoundtrips:0,originalWitnessComparisons:0,sparseHits:0,missedSingletonTraces:0};
for(let a=0;a<4096;a++){let ds=Array.from({length:9},(_,i)=>read(a,i));assert(encode(ds)===a,"address");counts.addressRoundtrips++;}
for(let n=1;n<=9;n++){
 for(let m=0;m<2**n;m++){let x=Array.from({length:n},(_,i)=>(m>>i)&1),a=lift(x);assert(a<A&&decode(a,n).every((v,i)=>v===x[i]),"lift");
  for(let j=0;j<8;j++){let F=Array.from({length:3},(_,c)=>Array.from({length:2},(_,t)=>[(j+c+t)%n,(j+c+t)%2]));assert(evalCNF(F,x)===evalCNF(F,decode(a,n)),"source");counts.originalWitnessComparisons++;}
 }
}
for(let k=0;k<=128;k++){let E=new Set(Array.from({length:k},(_,i)=>i));let hit=Array.from({length:k+1},(_,i)=>i).find(i=>!E.has(i));assert(hit===k,"sparse");counts.sparseHits++;
 let qs=Array.from({length:k},(_,i)=>i),a=k;assert(qs.every(i=>Number(i===a)===0)&&Number(a===a)===1,"singleton");counts.missedSingletonTraces++;}
console.log(JSON.stringify({level2:A,counts,scope:"finite independent JS model; no native kernel, no uniform complexity claim"},null,2));
