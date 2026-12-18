// Exact integer reference checks for rooted chart and exceptional Gram. No Wilson continuum integration.
function checkTranche(){
 let n=0; const check=x=>{if(!x)throw Error("failed at "+n);n++};
 let state=185184n;const rng=k=>{state=(state*1664525n+1013904223n)%4294967296n;return Number((state>>8n)%BigInt(k));};
 for(let trial=0;trial<512;trial++){
  const k=3+rng(7), w=Array.from({length:k},()=>BigInt(1+rng(9))), F=Array.from({length:k},()=>[BigInt(rng(19)-9),BigInt(rng(19)-9),BigInt(rng(19)-9)]),bad=Array.from({length:k},(_,i)=>i===0||(i!==k-1&&rng(2)===0));
  const S=w.reduce((a,b)=>a+b), P=w.reduce((a,b,i)=>a+(bad[i]?b:0n),0n), G=S-P;
  for(const c of [[1,0,0],[0,1,0],[0,0,1],[1,-2,3],[2,1,-1],[1,1,1]]){
   const f=F.map(x=>x.reduce((a,b,i)=>a+b*BigInt(c[i]),0n)), M=f.reduce((a,x,i)=>a+w[i]*x,0n), z=f.map(x=>S*x-M);
   const K=z.reduce((a,x,i)=>a+(bad[i]?w[i]*x*x:0n),0n), B=z.reduce((a,x,i)=>a+(bad[i]?w[i]*x:0n),0n), V=z.reduce((a,x,i)=>a+w[i]*x*x,0n);
   const Vg=z.reduce((a,x,i)=>a+(!bad[i]?w[i]*x*x:0n),0n);
   const loss=G*V-(G*Vg-B*B);
   check(loss===G*K+B*B);check(B*B<=P*K);check(loss>=G*K);check(loss<=S*K);
  }
 }
 const mul=(a,b)=>{const s=(a<0?-1:1)*(b<0?-1:1),i=Math.abs(a),j=Math.abs(b);if(i===1)return s*j;if(j===1)return s*i;if(i===j)return -s;return s*((i===2&&j===3)||(i===3&&j===4)||(i===4&&j===2)?1:-1)*(9-i-j);};
 const inv=a=>Math.abs(a)===1?a:-a;
 const key=(v,i)=>v.join(",")+":"+i;
 for(let trial=0;trial<16;trial++){
  const d=4,R=2,vs=[];for(let i=0;i<=R;i++)for(let j=0;j<=R;j++)for(let k=0;k<=R;k++)for(let l=0;l<=R;l++)vs.push([i,j,k,l]);
  const U=new Map();for(const v of vs)for(let i=0;i<d;i++)if(v[i]<R)U.set(key(v,i),[1,-1,2,-2,3,-3,4,-4][rng(8)]);
  const path=steps=>{let v=[0,0,0,0],a=1;for(const i of steps){a=mul(a,U.get(key(v,i)));v[i]++;}return a;};
  const canonical=v=>v.flatMap((n,i)=>Array(n).fill(i));
  for(const v of vs)for(let i=0;i<d;i++)if(v[i]<R){
   const w=[...v];w[i]++;let steps=[...canonical(v),i],j=steps.length-1,swaps=0,prod=1;
   const target=path(canonical(w)),start=path(steps);
   while(j>0&&steps[j-1]>i){const old=path(steps);[steps[j-1],steps[j]]=[steps[j],steps[j-1]];const fresh=path(steps);prod=mul(prod,mul(old,inv(fresh)));j--;swaps++;}
   check(steps.join(",")===canonical(w).join(","));check(swaps===v.slice(i+1).reduce((a,b)=>a+b,0));check(mul(prod,target)===start);
  }
 }
 for(const k of [4n,8n,16n,32n,64n]){const N=(k*k-1n)**k,D=(k*k)**k;check((D-N)**2n*k*(k-1n)<=N*D);}
 return n;
}
console.log('PASS: '+checkTranche()+' exact integer assertions');
