"use strict";
function campaign(){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 let roots=0,poly=0,energy=0,cosets=0,singer=0,gevrey=0;
 const key=x=>x.slice().sort((a,b)=>a-b).join(","),add=(p,k,v)=>{let z=(p.get(k)||0n)+v;if(z)p.set(k,z);else p.delete(k);};
 const idx=(b,i,j)=>9*b+3*i+j,perms=[[0,1,2,1],[0,2,1,-1],[1,0,2,-1],[1,2,0,1],[2,0,1,1],[2,1,0,-1]];
 let N=new Map();for(let b=0;b<3;b++)for(let [i,j,k,s] of perms)add(N,key([idx(b,0,i),idx(b,1,j),idx(b,2,k)]),BigInt(s));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)add(N,key([idx(0,i,j),idx(1,j,k),idx(2,k,i)]),-1n);
 let G=new Map();for(let b=0;b<3;b++){let p=(b+2)%3;G.set(idx(b,1,0),[idx(p,0,2),-1n]);G.set(idx(b,2,0),[idx(p,0,1),1n]);}
 let all=new Set();for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
 let t=[a,b,c],move=i=>{let q=Math.floor(i/9),j=i%9;return idx(q,(Math.floor(j/3)+t[q])%3,(j%3+t[(q+1)%3])%3)};
 let A=new Map([...G].map(([i,[j,s]])=>[move(i),[move(j),s]]));
 for(let M of [A,new Map([...A].map(([i,[j,s]])=>[j,[i,s]]))]){
  let p=new Map();for(let [k,v] of N){let xs=k.split(",").map(Number);for(let i=0;i<3;i++)if(M.has(xs[i])){let [j,s]=M.get(xs[i]),ys=xs.slice();ys[i]=j;add(p,key(ys),v*s);}}
  ck(p.size===0,"norm root");poly++;
  for(let [i,[j,s]] of M){let k=i+","+j;ck(!all.has(k),"disjoint root support");all.add(k);roots++;}
 }}
 ck(all.size===324,"54 nonblock roots");
 for(let a=0;a<=30;a++)for(let b=0;b<=a;b++)for(let l=0;l<=b;l++){
  ck(a*a-b*b-2*l*(a-b)===(a-b)*(a+b-2*l),"Stieltjes jump");ck(a+b-2*l>=0,"energy gap");energy++;
 }
 // Reciprocal disk inequality after clearing denominators:
 // for |v|<=a, Re (a+v)^-1 >= 1/(2a).
 for(let a=1;a<=20;a++)for(let x=-a;x<=a;x++)for(let y=-a;y<=a;y++)if(x*x+y*y<=a*a&&(a+x||y)){
  ck(2*a*(a+x)>=(a+x)**2+y*y,"disk reciprocal");gevrey++;
 }
 // Four independent F3 coordinates: exact character orthogonality via counts.
 let V=[];for(let a=0;a<81;a++)V.push([a%3,Math.floor(a/3)%3,Math.floor(a/9)%3,Math.floor(a/27)%3]);
 for(let w of V){let n=[0,0,0];for(let v of V)n[v.reduce((s,x,j)=>s+x*w[j],0)%3]++;ck(n.join()===(w.every(x=>x===0)?"81,0,0":"27,27,27"),"radix-3 orthogonality");cosets++;}
 for(let p of [31,127]){let seen=new Set(),sizes=[];for(let i=1;i<13;i++)if(!seen.has(i)){let j=i,n=0;do{seen.add(j);j=j*p%13;n++}while(j!==i);sizes.push(n)}ck(sizes.join()===(p===31?"4,4,4":"6,6"),"Singer field blocks");singer+=sizes.length;}
 return {roots,poly,energy,gevrey,cosets,singer};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign()));
