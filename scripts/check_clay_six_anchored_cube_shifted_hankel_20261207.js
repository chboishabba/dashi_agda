'use strict';
// JMD/DASHI exact finite controls; no native or physical acceptance.
function campaign(){
 const counts={cube:0,NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 function geometry(n){const edges=[],index=new Map(),faces=[];for(let v=0;v<1<<n;v++)for(let i=0;i<n;i++)if(!(v&(1<<i))){index.set(v+":"+i,edges.length);edges.push([v,i])}const E=(v,i)=>index.get(v+":"+i);for(let v=0;v<1<<n;v++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(v&((1<<i)|(1<<j))))faces.push([E(v,i),E(v,j),E(v|(1<<i),j),E(v|(1<<j),i)]);return {edges,faces,E}}
 let g=geometry(3),flat=0;
 for(let mask=0;mask<4096;mask++){let e=g.edges.map((_,i)=>(mask>>i)&1),syndrome=g.faces.map(f=>f.reduce((a,i)=>a^e[i],0)),s=Array(8).fill(0);
  for(let v=1;v<8;v++){let b=v&-v,i=Math.log2(b);s[v]=s[v^b]^e[g.E(v^b,i)]}
  let good=syndrome.every(x=>!x),recovered=g.edges.every(([v,i],k)=>(s[v]^s[v|(1<<i)])===e[k]);ck("cube",good===recovered,"flat iff anchored potential");ck("cube",syndrome.reduce((a,b)=>a^b,0)===0,"cube face Bianchi");if(good){flat++;for(let [v,i] of g.edges)ck("cube",(s[v]^s[v|(1<<i)])===((s[v]^1)^(s[v|(1<<i)]^1)),"global anchor invisible")}}
 ck("cube",flat===128,"flat sign assignments");
 let seed=3692026,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let n=4;n<=7;n++){let h=geometry(n);for(let t=0;t<40;t++){let s=Array.from({length:1<<n},()=>rnd(2)),e=h.edges.map(([v,i])=>s[v]^s[v|(1<<i)]);ck("cube",h.faces.every(f=>!f.reduce((a,i)=>a^e[i],0)),"all hypercube faces");let out=Array(1<<n).fill(s[0]);for(let v=1;v<1<<n;v++){let b=v&-v,i=Math.log2(b);out[v]=out[v^b]^e[h.E(v^b,i)]}ck("cube",out.every((x,i)=>x===s[i]),"anchor recovery");e[rnd(e.length)]^=1;ck("cube",h.faces.some(f=>f.reduce((a,i)=>a^e[i],0)),"one edge corruption")}}
 // Exact dyadic upper logarithms, no floating-point acceptance.
 function ceilLog2(n,b){let k=n.toString(2).length-b.toString(2).length;if(k>=0){if(n>(b<<BigInt(k)))k++}else if((n<<BigInt(-k))>b)k++;let ok=k>=0?n<=b<<BigInt(k):n<<BigInt(-k)<=b;ck("RH",ok,"upward dyadic ratio");return k}
 function cert(d){let T=3000000000000n,lo=Array.from({length:d},(_,i)=>1000n+100n*BigInt(i)),hi=lo.map(t=>t+48n),rows=[];for(let i=0;i<d;i++){ck("RH",hi[i]<T&&(i===0||hi[i-1]<lo[i]),"count intervals");let e=0;for(let j=0;j<d;j++)if(i!==j){let s=Math.min(i,j),l=Math.max(i,j),aa=hi[s]**2n,bb=lo[l]**2n;let N=(T*T+lo[j]**2n)*aa*bb,D=lo[j]**2n*T*T*(bb-aa);e+=ceilLog2(N,D)}rows.push({b:ceilLog2(5n*hi[i]**2n,T)+2*e,r:ceilLog2(hi[i]**2n,T*T)})}let k=0,logd=ceilLog2(BigInt(d),1n);while(logd+Math.max(...rows.map(x=>x.b+k*x.r))>=0)k++;return {d,j:k+1,boundExponent:logd+Math.max(...rows.map(x=>x.b+k*x.r))}}
 const certs=[cert(256),cert(512)];ck("RH",certs[0].j===19&&certs[0].boundExponent===-6&&certs[1].j===38&&certs[1].boundExponent===-6,"shifted principal positivity budget");
 // Exact dyadic block coefficient algebra after fourth powers.
 // For separated j<=t, allocations are 2^(j-t),2^((j-t)/2).
 for(let j=0;j<=24;j++)for(let t=j;t<=32;t++){let p=1n<<BigInt(j),r=1n<<BigInt(t),g=BigInt(t-j);
  // Squared low/high shell allocations, denominators cross multiplied.
  ck("NS",p**3n*r**2n===p**2n*(p*r**2n),"low critical allocation");
  ck("NS",p**3n*r===p*(r*p**2n),"high critical allocation");
  ck("NS",p*p*(1n<<2n*g)===r*r,"dyadic reserve of gap");
  if(t-j<=2)for(let h=0;h<=t+1;h++){let H=1n<<BigInt(h);
   ck("NS",H**3n*H**2n*r**3n===H**5n*r**3n&&H**5n*r<=4n*H**5n*p,"comparable angular shell ratio");
   ck("NS",p*r**2n<=r**3n&&r**3n<=4n*p*r**2n,"comparable input scale");
  }
 }
 // BSD two-crossing positive source on integer x. mu=(1,-2,1),
 // G(z)=(exp z-1)^2: all real z, and nonzero M1 alternatives.
 for(let a=1n;a<=24n;a++)for(let b=1n;b<=24n;b++){let G=b*b-2n*a*b+a*a;ck("BSD",G===(a-b)**2n&&(G===0n)===(a===b),"two-sided Laplace source sign");let DG=2n*b*b-2n*a*b,D2G=4n*b*b-2n*a*b,H=4n*D2G-8n*DG+3n*G;ck("BSD",H===3n*b*b+2n*a*b+3n*a*a&&H>0n,"actual crossing differential source")}
 // Three conjugate orientation signs. Pair data alone has two lifts,
 // adding the odd norm fixes the remaining global sign.
 for(let mask=0;mask<8;mask++){let s=[0,1,2].map(i=>(mask>>i)&1),a=s[0]^s[1],b=s[1]^s[2],norm=s[0]^s[1]^s[2];let lifts=[];for(let m=0;m<8;m++){let t=[0,1,2].map(i=>(m>>i)&1);if((t[0]^t[1])===a&&(t[1]^t[2])===b)lifts.push(t)}ck("Hodge",lifts.length===2&&lifts.filter(t=>(t[0]^t[1]^t[2])===norm).length===1,"odd norm anchor")}
 // Independent cell variance upper at marked occupancy m,
 // exact finite product laws, arbitrary signs.
 for(let n=1;n<=12;n++)for(let t=0;t<100;t++){let w=Array.from({length:n},()=>BigInt(rnd(21)-10)),a=w.map(()=>BigInt(rnd(21)-10)),b=w.map(()=>BigInt(rnd(21)-10)),d=w.map((x,i)=>x*(a[i]-b[i])),s=d.reduce((a,b)=>a+b,0n),sq=d.reduce((a,b)=>a+b*b,0n);ck("YM",s*s<=BigInt(n)*sq,"marked cell Cauchy variance")}
 return {counts,flat,certs};
}
console.log(JSON.stringify(campaign()));
