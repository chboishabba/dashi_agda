'use strict';
// Exact independent line histograms and joint block reference on the actual 95-state donor polynomial inventory.
function actualLine76(){
 const mod=x=>(x%3+3)%3,word=i=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3],idx=a=>a[0]+3*a[1]+9*a[2],dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0)),add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]],z=[[1n,0n],[0n,1n],[-1n,-1n]],blocks=[];
 for(let i=0;i<95;){let pair=i%3===0&&i+1<95,G=[];for(let a=0;a<3;a++)for(let b=0;b<(pair?3:1);b++){let v=[0,0,0];v[i%3]=a*a%3;if(pair)v[(i+1)%3]=mod(b*b+a*b);G.push(v)}blocks.push(G);i+=pair?2:1}
 let F=Array.from({length:27},()=>[0n,0n]),mass=3n**95n,lines=0,offset=[0,1,2];F[0]=[mass,0n];
 for(let i=1;i<27;i++){let s=word(i);if(s.find(x=>x)!==1)continue;let h=[0n,0n,0n];h[dot(s,offset)]=1n;for(let G of blocks){let p=[0n,0n,0n];for(let v of G)p[dot(s,v)]++;let t=[0n,0n,0n];for(let a=0;a<3;a++)for(let b=0;b<3;b++)t[(a+b)%3]+=h[a]*p[b];h=t}if(h.reduce((a,b)=>a+b,0n)!==mass)throw Error("line mass");let a=h[0]-h[2],b=h[1]-h[2];F[i]=[a,b];F[idx(s.map(x=>mod(-x)))]=[a-b,-b];lines++}
 let H=Array(27).fill(0n);H[idx(offset)]=1n;for(let G of blocks){let T=Array(27).fill(0n);for(let i=0;i<27;i++)for(let v of G)T[idx(word(i).map((x,j)=>mod(x+v[j])))]+=H[i];H=T}
 let butterflies=0;for(let d=0;d<3;d++){let step=3**d;for(let b=0;b<27;b+=3*step)for(let j=0;j<step;j++){let a=[F[b+j],F[b+j+step],F[b+j+2*step]];for(let k=0;k<3;k++){let q=[0n,0n];for(let t=0;t<3;t++)q=add(q,mul(a[t],z[mod(-k*t)]));F[b+j+k*step]=q}butterflies++}}
 for(let i=0;i<27;i++)if(F[i][1]!==0n||F[i][0]!==27n*H[i])throw Error("independent line inversion");
 return {mass:String(mass),lines,butterflies,blocks:blocks.length,bins:27}
}
console.log(JSON.stringify(actualLine76()));
