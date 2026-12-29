'use strict';
// Original literal first-Tits inventory from pass64 checker blob 358ba75f3d6ecf975de5ddc30bd6d2224792c4b4; 95-state inventory from #1597. Exact finite controls.
function check77(){
 const ck=(x,m)=>{if(!x)throw Error(m)},mod=x=>(x%3+3)%3;let seed=771369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 // Exact Euclidean square-root population amplitude stability. Integer amplitudes and
 // squared reverse triangle checked without square roots.
 let ym=0;for(let t=0;t<500;t++){let x=Array.from({length:9},()=>rnd(20)),y=x.map(a=>Math.max(0,a+rnd(7)-3)),d=(v)=>{let s=0;for(let j=0;j<3;j++){let a=v.slice(3*j,3*j+3);for(let i=0;i<3;i++)s+=(a[i]-a[(i+1)%3])**2}return s},A=d(x),B=d(y),C=d(x.map((a,i)=>a-y[i])),ell=dot(x.map((a,i)=>a-y[i]),x.map((a,i)=>a-y[i]));ck(C<=3*ell,"phase gradient norm");let k=A+B-C;ck(k<=0||k*k<=4*A*B,"reverse triangle");ym++}
 // Exact sharp uncut q^2/54 algebra and cut quarter-deficit threshold.
 // At ell=q² M/324, 3ell/2 = q² M/216 = (q² M/54)/4.
 ck(3*216===2*324&&54*4===216,"cut constants");
 // Actual literal 27 x 45 first-Tits support, as pinned pass64 checker.
 let H=[];const id=(b,i,j)=>9*b+3*i+j,perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 for(let b=0;b<3;b++)for(let p of perms)H.push(p.map((j,i)=>id(b,i,j)));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)H.push([id(0,i,j),id(1,j,k),id(2,k,i)]);
 const apply=r=>{let v=Array(27).fill(0);for(let j=0;j<45;j++)for(let i of H[j])v[i]+=r[j];return v},transpose=v=>H.map(t=>t.reduce((s,i)=>s+v[i],0));
 let cubic=0,feasible=0;for(let t=0;t<400;t++){let r=t%4===0?transpose(Array.from({length:27},()=>rnd(11)-5)):Array.from({length:45},()=>rnd(11)-5),v=apply(r),sum=r.reduce((a,b)=>a+b,0),d=v.map(x=>15*x-sum),p=transpose(d),e=r.map((x,i)=>90*x-p[i]),dist=30*dot(r,r)-5*dot(v,v)+sum*sum;ck(dot(e,e)===270*dist&&apply(e).every(x=>x===0)&&dist>=0,"actual projection distance");if(t%4===0)ck(dist===0,"compatible");feasible+=Number(dist===0);cubic++}
 // Exact robust regret for any fixed pruning under independently supplied split gain intervals.
 function plans(depth,i=1){if(!depth)return [{k:1,s:[]}];let p=[{k:1,s:[]}];for(let l of plans(depth-1,2*i))for(let r of plans(depth-1,2*i+1))p.push({k:l.k+r.k,s:[i,...l.s,...r.s]});return p}
 let ps=plans(3),ns=0;for(let t=0;t<300;t++){let lo=Array.from({length:8},()=>rnd(5)),hi=lo.map(x=>x+rnd(5)),k=1+rnd(8),P=ps.filter(x=>x.k===k),q=P[rnd(P.length)],S=new Set(q.s),v=lo.map((x,i)=>S.has(i)?x:hi[i]),score=(p,w)=>p.s.reduce((a,b)=>a+w[b],0),bound=Math.max(...P.map(p=>score(p,v)-score(q,v))),old=Math.max(...P.map(p=>score(p,hi)))-score(q,lo);ck(bound>=0&&bound<=old,"regret improvement");for(let mask=0;mask<128;mask++){let w=lo.map((x,i)=>mask>>(i-1)&1?hi[i]:x);ck(Math.max(...P.map(p=>score(p,w)-score(q,w)))<=bound,"robust regret")};ns++}
 // GR symmetric approximate inverse homotopy determinant identity, exact integer t denominator.
 let gr=0,mm=(A,B)=>A.map(a=>B[0].map((_,j)=>a.reduce((s,x,i)=>s+x*B[i][j],0))),det=A=>A[0][0]*A[1][1]-A[0][1]*A[1][0],sub=(A,B)=>A.map((a,i)=>a.map((x,j)=>x-B[i][j]));
 for(let t=0;t<300;t++){let a=rnd(9)-4,b=rnd(9)-4,c=rnd(9)-4,g=[[a,b],[b,c]],D=det(g);if(!D)continue;let J=[[c,-b],[-b,a]],X=[[rnd(9)-4,b],[b,rnd(9)-4]],R=sub([[1,0],[0,1]],mm(g,X)),v=rnd(11),T=J.map((row,i)=>row.map((x,j)=>(10-v)*x+v*D*X[i][j])),W=[[10,0],[0,10]].map((row,i)=>row.map((x,j)=>x-v*R[i][j]));ck(det(T)===D*det(W),"homotopy det");gr++}
 // Exact cached dual-line invariance on the actual 95-state phase polynomial blocks, edit one local term.
 let blocks=[];for(let i=0;i<95;){let pair=i%3===0&&i+1<95,opts=[];for(let a=0;a<3;a++)for(let b=0;b<(pair?3:1);b++){let v=[0,0,0];v[i%3]=a*a%3;if(pair)v[(i+1)%3]=mod(b*b+a*b);opts.push({v,edit:i===0?a:0})}blocks.push(opts);i+=pair?2:1}
 const hist=(s,edit)=>{let h=[0n,1n,0n]; // reset constant from actual c=(0,1,2)
 h=[0n,0n,0n];h[mod(dot(s,[0,1,2]))]=1n;
 for(let opts of blocks){let b=[0n,0n,0n];for(let {v,edit:e} of opts)b[mod(dot(s,v)+(edit?s[0]*e:0))]++;let q=[0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)q[(i+j)%3]+=h[i]*b[j];h=q}return h};
 let same=0,recompute=0,accidental=0;for(let i=1;i<27;i++){let s=[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3];if(s.find(x=>x)!==1)continue;let a=hist(s,false),b=hist(s,true),eq=a.every((x,i)=>x===b[i]);if(!s[0]){ck(eq,"unchanged line");same++}else{recompute++;accidental+=Number(eq)}}ck(same===4&&recompute===9,"line counts");
 // General arbitrary vector-valued coefficient edit checks with constant translation.
 let phase=0;for(let t=0;t<300;t++){let r=1+rnd(4),n=1+rnd(4),m=Array.from({length:r},()=>Array.from({length:n},()=>rnd(3))),e=Array.from({length:r},()=>Array.from({length:n},()=>rnd(3))),c=Array.from({length:r},()=>rnd(3)),s=Array.from({length:r},()=>rnd(3)),z=mod(dot(s,c));if(Array.from({length:n},(_,j)=>mod(s.reduce((a,b,i)=>a+b*e[i][j],0))).some(Boolean))continue;
 let a=[0,0,0],b=[0,0,0];for(let x=0;x<3**n;x++){let v=Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3),q=mod(s.reduce((a,b,i)=>a+b*dot(m[i],v),0));a[q]++;b[mod(q+z+s.reduce((a,b,i)=>a+b*dot(e[i],v),0))]++}ck(a.every((v,i)=>v===b[(i+z)%3]),"constant shift");phase++}
 return {ym,cubic,feasible,ns,gr,actualLines:{same,recompute,accidental,blocks:blocks.length},phase}
}
console.log(JSON.stringify(check77()));
