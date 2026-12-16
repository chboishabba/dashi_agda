'use strict';
// Exact finite controls. Actual 95-state forms from #1597 check_history_joint_phase.py, blob 60cbae6788e4b9b3dec9946201ff1199b255822d.
function check76(){
 const ck=(x,m)=>{if(!x)throw Error(m)};let seed=763691,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},mod=x=>(x%3+3)%3;
 // Sharp ternary affinity inequality on rational square-root populations.
 let ym=0,equalities=0;for(let t=0;t<1000;t++){let x=Array.from({length:3},()=>BigInt(rnd(25)));if(t%10===0)x=[2n,1n,1n];let M=x.reduce((a,b)=>a+b*b,0n),F=x[0]*x[1]+x[1]*x[2]+x[2]*x[0],p=x.map(v=>v*v),chi=p.reduce((a,b)=>a+b*b,0n)-p[0]*p[1]-p[1]*p[2]-p[2]*p[0];ck(3n*M*(M-F)>=2n*chi,"sharp character");let s=x.reduce((a,b)=>a+b,0n),d=x.map(v=>3n*v-s),s2=d.reduce((a,b)=>a+b*b,0n),s3=d.reduce((a,b)=>a+b*b*b,0n);ck(s2**3n>=6n*s3*s3,"centered cubic");equalities+=Number(M>0n&&chi>0n&&3n*M*(M-F)===2n*chi);ym++}
 // Exact inverse Fourier on selected independent phase rows; Z[zeta3] pairs.
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]],z=[[1n,0n],[0n,1n],[-1n,-1n]],word=(i,r)=>Array.from({length:r},(_,j)=>Math.floor(i/3**j)%3),idx=(a)=>a.reduce((s,x,i)=>s+x*3**i,0),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),addIndex=(a,b,r)=>idx(word(a,r).map((x,i)=>mod(x+word(b,r)[i])));
 function invert(H,r){let N=3**r,A=Array.from({length:N},()=>[0n,0n]),M=H.reduce((s,x)=>s+x,0n),lines=0;
 A[0]=[M,0n];for(let s=1;s<N;s++){let a=word(s,r);if(a.find(x=>x)!==1)continue;let h=[0n,0n,0n];for(let y=0;y<N;y++)h[mod(dot(a,word(y,r)))]+=H[y];let q=[h[0]-h[2],h[1]-h[2]],j=idx(a.map(x=>mod(-x)));A[s]=q;A[j]=[q[0]-q[1],-q[1]];lines++}
 let butterfly=0;for(let d=0;d<r;d++){let step=3**d;for(let b=0;b<N;b+=3*step)for(let j=0;j<step;j++){let x=[A[b+j],A[b+j+step],A[b+j+2*step]];for(let k=0;k<3;k++){let q=[0n,0n];for(let t=0;t<3;t++)q=plus(q,mul(x[t],z[mod(-k*t)]));A[b+j+k*step]=q}butterfly++}}
 for(let i=0;i<N;i++)ck(A[i][1]===0n&&A[i][0]===BigInt(N)*H[i],"inverse FFT");return {lines,butterfly}}
 let fft=0;for(let t=0;t<300;t++){let r=1+rnd(5),n=1+rnd(5),N=3**r,H=Array(N).fill(0n),A=Array.from({length:r},()=>Array.from({length:n},()=>Array.from({length:n},()=>rnd(3)))),b=Array.from({length:r},()=>Array.from({length:n},()=>rnd(3))),c=Array.from({length:r},()=>rnd(3));for(let x=0;x<3**n;x++){let w=word(x,n);let y=A.map((Q,j)=>mod(c[j]+dot(b[j],w)+Q.reduce((s,row,i)=>s+w[i]*dot(row,w),0)));H[idx(y)]++}invert(H,r);fft++}
 // Actual #1597 95 free-state quadratic forms, independent blocks: (i,i+1) cross contribution equals x_i*x_(i+1) mod3.
 let H=Array(27).fill(0n);H[idx([0,1,2])]=1n;let blocks=0;
 for(let i=0;i<95;){let pair=i%3===0&&i+1<95,G=Array(27).fill(0n);for(let a=0;a<3;a++)for(let b=0;b<(pair?3:1);b++){let v=[0,0,0];v[i%3]=a*a%3;if(pair)v[(i+1)%3]=mod(b*b+a*b);G[idx(v)]++}let next=Array(27).fill(0n);for(let a=0;a<27;a++)for(let b=0;b<27;b++)next[addIndex(a,b,3)]+=H[a]*G[b];H=next;i+=pair?2:1;blocks++}ck(H.reduce((a,b)=>a+b,0n)===3n**95n&&H.every(x=>x>0n),"literal history");let large=invert(H,3);
 // JMD actual integer 27 projection vs mod3 reduction.
 let keys=new Map(),modKeys=new Map(),scaledKeys=new Map();for(let x=-1;x<=1;x++)for(let y=-1;y<=1;y++)for(let w=-1;w<=1;w++){let a=x-w,b=y-w,k=a+","+b,m=mod(a)+","+mod(b),q=[3*x-x-y-w,3*y-x-y-w,3*w-x-y-w].map(mod).join(",");keys.set(k,(keys.get(k)||0)+1);modKeys.set(m,(modKeys.get(m)||0)+1);scaledKeys.set(q,(scaledKeys.get(q)||0)+1)}ck(keys.size===19&&modKeys.size===9&&[...modKeys.values()].every(x=>x===3)&&scaledKeys.size===3&&[...scaledKeys.values()].every(x=>x===9),"projection modulus");
 // NS exact telescoping split gains across each pruning.
 let ns=0;function tree(x,a){if(x.length===1)return {x:x[0],a:a[0]};let k=x.length/2,l=tree(x.slice(0,k),a.slice(0,k)),r=tree(x.slice(k),a.slice(k));return {x:l.x+r.x,a:l.a+r.a,l,r}}
 // Equal masses, integer common denominator 8.
 function plans(t){let base=8*t.x*t.x/t.a,ret=[{score:base,gain:0,k:1}];if(t.l){let split=8*t.l.x*t.l.x/t.l.a+8*t.r.x*t.r.x/t.r.a-base;for(let l of plans(t.l))for(let r of plans(t.r))ret.push({score:l.score+r.score,gain:split+l.gain+r.gain,k:l.k+r.k})}return ret}
 for(let t=0;t<300;t++){let q=tree(Array.from({length:8},()=>rnd(9)-4),Array(8).fill(1));for(let p of plans(q))ck(p.score===q.x*q.x+p.gain&&p.gain>=0,"split telescoping");ns++}
 // GR symmetric Newton residual square, noncommuting matrices.
 let gr=0;let mm=(A,B)=>A.map(a=>B[0].map((_,j)=>a.reduce((s,x,i)=>s+x*B[i][j],0))),sub=(A,B)=>A.map((a,i)=>a.map((x,j)=>x-B[i][j])),sc=(A,c)=>A.map(a=>a.map(x=>x*c)),eq=(A,B)=>A.every((a,i)=>a.every((x,j)=>x===B[i][j])),I=[[1,0],[0,1]];
 for(let t=0;t<300;t++){let a=rnd(9)-4,b=rnd(9)-4,c=rnd(9)-4,d=rnd(9)-4,e=rnd(9)-4,f=rnd(9)-4,g=[[a,b],[b,c]],X=[[d,e],[e,f]],R=sub(I,mm(g,X)),Y=sub(sc(X,2),mm(mm(X,g),X));ck(eq(sub(I,mm(g,Y)),mm(R,R))&&Y[0][1]===Y[1][0],"symmetric Newton");gr++}
 // Finite shared Gram: exact norm of one-dimensional coordinate update.
 let gram=0;for(let t=0;t<300;t++){let r=Array.from({length:4},()=>rnd(9)-4),a=Array.from({length:4},()=>rnd(7)-3);let A=dot(a,a);if(!A){a[0]=1;A=1}let b=dot(a,r),p=r.map((x,i)=>A*x-b*a[i]);ck(dot(p,p)===A*A*dot(r,r)-A*b*b&&dot(p,a)===0,"coordinate residual");gram++}
 return {ym,equalities,fft,large:{...large,blocks,mass:String(3n**95n),bins:H.map(String)},projection:{integer:keys.size,modular:modKeys.size,scaledModulo:scaledKeys.size},ns,gr,gram}
}
console.log(JSON.stringify(check76()));
