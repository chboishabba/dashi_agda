'use strict';
// Johl Brown (JMD) / DASHI. Exact finite arithmetic controls, no PDE,
// actual zero census, motive, Wilson continuum or native acceptance.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,msg)=>{if(!c)throw Error(lane+" "+msg);counts[lane]++};
 // Original divergence-free integer Fourier incidences and high/high
 // weighted allocation; no numerical time trajectory.
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],norm=a=>Math.max(...a.map(Math.abs));
 let seed=1207369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,vec=()=>Array.from({length:3},()=>rnd(41)-20);
 let tails=0;
 for(let i=0;i<12000;i++){let p=vec(),q=vec(),k=p.map((x,j)=>x+q[j]),u=cross(p,vec());ck("NS",dot(q,u)===dot(k,u),"output derivative");for(let R=1;R<=10;R++){let K=2*R;if(norm(k)<=R&&Math.max(norm(p),norm(q))>K){tails++;ck("NS",Math.min(norm(p),norm(q))>K/2,"actual omitted high/high support")}}}
 for(let K=1;K<=8;K++)for(let p=K;p<=12;p++)for(let q=K;q<=12;q++)for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)ck("NS",2*K*K*a*b<=p*p*a*a+q*q*b*b,"dissipation allocation");
 // Tail convolution weights after clearing denominators: sum_{t>R}
 // 2^(j-t) <= 2^(j-R) for j<=R, <=2 for j>R.
 for(let n=1;n<=16;n++)for(let R=0;R<n;R++)for(let j=0;j<n;j++){let v=0n;for(let t=Math.max(j,R+1);t<n;t++)v+=1n<<BigInt(n+j-t);let b=j<=R?1n<<BigInt(n+j-R):2n<<BigInt(n);ck("NS",v<=b,"parent rate tail weight")}
 // Real square probe at nonreal atom and conjugate partner.
 for(let a=-12;a<=12;a++)for(let b=-12;b<=12;b++)if(b){let [u,v]=a<0?[1,0]:a>0?[0,1]:[1,Math.sign(b)];ck("RH",a*(u*u-v*v)-2*b*u*v<0,"negative probe")}
 // Exact finite complex polynomial p=x^n times a real interpolation
 // polynomial. Nodes i,-i (bad), 1 (good of equal radius), 1/2 (tail).
 // p=(x-1)*(u+v*x)*x^n, choose u,v to make p(i) have real-part
 // square witness. Check directly with denominator scaling 2^n.
 const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],cp=(a,n)=>{let x=[1n,0n];for(let i=0;i<n;i++)x=mul(x,a);return x};
 for(let n=0;n<=20;n++){let p=mul(mul([-1n,1n],[1n,0n]),cp([0n,1n],n));let q=mul([0n,1n],mul(p,p))[0]*2n;ck("RH",q===((n%2)?-4n:4n),"conjugate pair sign");}
 // Select n odd: negative atom pair, positive equal-radius node killed,
 // positive tail term (1/2)*(1/2-1)^2*(1/2)^(2n).
 for(let n=1;n<=19;n+=2)ck("RH",-4n*(2n**BigInt(2*n+3))+1n<0n,"finite negative witness with positive tail");
 // Exact polynomial convex secants on two-crossing finite signed
 // measures. x^m for m>=2 (strict convex) is a positive cosh series leaf.
 for(let a=1;a<=5;a++)for(let b=a+2;b<=10;b++)for(let x=0;x<=b+4;x++)for(let m=2;m<=6;m++){let A=BigInt(a),B=BigInt(b),X=BigInt(x),d=(B-A)*(X**BigInt(m)-A**BigInt(m))-(B**BigInt(m)-A**BigInt(m))*(X-A);ck("BSD",x<a||x>b?d>0n:x>a&&x<b?d<0n:d===0n,"strict secant");}
 // Same actual cubic companion. For arbitrary rational integer
 // coefficient b, its multiplication matrix has char polynomial.
 const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,i)=>s+x*b[i][j],0n))),ma=(a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j])),ms=(a,c)=>a.map(r=>r.map(x=>x*c)),tr=a=>a.reduce((s,r,i)=>s+r[i],0n),eq=(a,b)=>a.every((r,i)=>r.every((x,j)=>x===b[i][j])),I=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],M=[[0n,0n,1n],[1n,0n,2n],[0n,1n,-1n]],G=[[3n,-1n,5n],[-1n,5n,-4n],[5n,-4n,13n]],J=[[49n,-7n,-21n],[-7n,14n,7n],[-21n,7n,14n]];
 ck("Hodge",eq(mm(G,J),ms(I,49n))&&eq(mm(J,G),ms(I,49n)),"scalar trace inverse");
 const det=a=>a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
 for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++){let B=ma(ma(ms(I,BigInt(a)),ms(M,BigInt(b))),ms(mm(M,M),BigInt(c))),c2=-tr(B),c1=(tr(B)**2n-tr(mm(B,B)))/2n,c0=-det(B),Z=ma(ma(mm(B,B),ms(B,c2)),ms(I,c1));ck("Hodge",eq(mm(B,ms(Z,-1n)),ms(I,c0)),"cubic inverse numerator");if(a||b||c)ck("Hodge",c0!==0n,"sample nonzero field norm")}
 // Exact cyclic trace derivative numerator for actual symmetric
 // K'=(BK+KB)/2, avoiding division by 2 in the local comparator.
 for(let trial=0;trial<100;trial++){let K=Array.from({length:3},()=>Array.from({length:3},()=>BigInt(rnd(5)-2))),B=Array.from({length:3},()=>Array.from({length:3},()=>BigInt(rnd(5)-2)));K=ma(K,K[0].map((_,i)=>K.map(r=>r[i])));B=ma(B,B[0].map((_,i)=>B.map(r=>r[i])));let K2=ma(mm(B,K),mm(K,B)),powers=[I];for(let m=1;m<=8;m++)powers.push(mm(powers[m-1],K));for(let m=2;m<=8;m++){let sum=0n;for(let j=0;j<m;j++)sum+=tr(mm(mm(powers[j],K2),powers[m-1-j]));ck("YM",sum===2n*BigInt(m)*tr(mm(B,powers[m])),"same transfer cyclic derivative")}}
 return {counts,tails}
}
console.log(JSON.stringify(campaign()));
