'use strict';
// Portfolio75 exact finite reference; original 17 stage edges from #1597 pinned 921bda42a2ffed7a266f5214cef72cfc5263d4bc (stage checker blob 06f18880e7bf737c3a9dfc83b0deae3139deb062).
function check75(E){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let seed=753691,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 // Actual guarded adjacency Fourier matrix in Z[z]/(z^4-z^2+1).
 const zero=()=>[0,0,0,0],add=(a,b)=>a.map((x,i)=>x+b[i]),scale=(a,k)=>a.map(x=>x*k),eq=(a,b)=>a.every((x,i)=>x===b[i]),mul=(a,b)=>{let c=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)c[i+j]+=a[i]*b[j];for(let i=6;i>=4;i--){c[i-2]+=c[i];c[i-4]-=c[i]}return c.slice(0,4)};
 let pow=Array.from({length:12},()=>zero());pow[0]=[1,0,0,0];for(let i=1;i<12;i++)pow[i]=mul(pow[i-1],[0,1,0,0]);ck(eq(mul(pow[11],[0,1,0,0]),pow[0]),"order12");
 const z=k=>pow[(k%12+12)%12],adj=Array.from({length:12},(_,a)=>Array.from({length:12},(_,b)=>Number(E.some(([i,j])=>i===a&&j===b))));
 let F=Array.from({length:12},(_,k)=>Array.from({length:12},(_,l)=>E.reduce((s,[a,b])=>add(s,z(-k*a+l*b)),zero()))),diag=0,off=0,checks=0;
 for(let k=0;k<12;k++)for(let l=0;l<12;l++)if(!eq(F[k][l],zero())){if(k===l)diag++;else off++}
 for(let a=0;a<12;a++)for(let b=0;b<12;b++){let y=zero();for(let k=0;k<12;k++)for(let l=0;l<12;l++)y=add(y,mul(F[k][l],z(k*a-l*b)));ck(eq(y,[144*adj[a][b],0,0,0]),"literal Fourier inverse");checks++}
 // Diagonal Fourier retention gives the actual translation average, not the guarded graph.
 let displacement=Array(12).fill(0);for(let [a,b] of E)displacement[(b-a+12)%12]++;
 for(let a=0;a<12;a++)for(let b=0;b<12;b++){let y=zero();for(let k=0;k<12;k++)y=add(y,mul(F[k][k],z(k*(a-b))));ck(eq(y,[12*displacement[(b-a+12)%12],0,0,0]),"twirl inverse");checks++}
 // Chronological guards: exact forward/backward counts with arbitrary time-specific unary guards.
 let history=0,empty=0;for(let t=0;t<300;t++){let T=1+rnd(10),allowed=Array.from({length:T+1},()=>Array.from({length:12},()=>rnd(4)!==0));allowed[0]=Array.from({length:12},(_,i)=>i===0);let f=Array.from({length:T+1},()=>Array(12).fill(0n)),b=Array.from({length:T+1},()=>Array(12).fill(0n));f[0][0]=1n;for(let i=0;i<T;i++)for(let [a,v] of E)if(allowed[i+1][v])f[i+1][v]+=f[i][a];for(let i=0;i<12;i++)b[T][i]=allowed[T][i]?1n:0n;for(let i=T-1;i>=0;i--)for(let [a,v] of E)if(allowed[i][a])b[i][a]+=b[i+1][v];let paths=[[0]];for(let i=0;i<T;i++)paths=paths.flatMap(p=>E.filter(([a,v])=>a===p[p.length-1]&&allowed[i+1][v]).map(([a,v])=>p.concat(v)));ck(f[T].reduce((s,x)=>s+x,0n)===BigInt(paths.length),"guarded count");for(let i=0;i<=T;i++)for(let j=0;j<12;j++)ck(f[i][j]*b[i][j]===BigInt(paths.filter(p=>p[i]===j).length),"guarded checkpoint");history++;empty+=Number(!paths.length)}
 // Conditional mixed Hessian response: independent side samples on the SAME fixed middle-slice pin.
 let ym=0;const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),matv=(A,v)=>A.map(a=>dot(a,v)),tr=A=>A.reduce((s,a,i)=>s+a[i],0),matmul=(A,B)=>A.map(a=>B[0].map((_,j)=>a.reduce((s,x,i)=>s+x*B[i][j],0)));
 for(let t=0;t<300;t++){let n=2+rnd(3),a=Array.from({length:n},()=>rnd(7)-3),c=Array.from({length:n},()=>rnd(7)-3),u=Array.from({length:n},()=>rnd(5)-2),v=Array.from({length:n},()=>rnd(5)-2),H=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i;j<n;j++)H[i][j]=H[j][i]=rnd(7)-3;let x=dot(a,matv(H,c)),vals=[];for(let i of [-1,1])for(let j of [-1,1])vals.push(dot(a.map((q,k)=>q+i*u[k]),matv(H,c.map((q,k)=>q+j*v[k]))));let var4=vals.reduce((s,q)=>s+(q-x)**2,0);ck(vals.reduce((s,q)=>s+q,0)===4*x&&var4===4*(dot(u,matv(H,v))**2+dot(a,matv(H,v))**2+dot(u,matv(H,c))**2),"mixed conditional variance");ym++}
 // NS exact extrema of linear split numerator over integral box and sum guard.
 let ns=0,nsEmpty=0;
 for(let t=0;t<300;t++){let l=rnd(7)-4,u=l+rnd(5),r=rnd(7)-4,v=r+rnd(5),p=l+r+rnd(5),q=p+rnd(5),A=1+rnd(5),B=1+rnd(5),pts=[];for(let x=l;x<=u;x++)for(let y=r;y<=v;y++)if(x+y>=p&&x+y<=q)pts.push(B*x-A*y);let vertices=[];const take=(x,y)=>{if(x>=l&&x<=u&&y>=r&&y<=v&&x+y>=p&&x+y<=q)vertices.push(B*x-A*y)};for(let x of [l,u]){for(let y of [r,v])take(x,y);for(let s of [p,q])take(x,s-x)}for(let y of [r,v])for(let s of [p,q])take(s-y,y);ck(Boolean(vertices.length)===Boolean(pts.length),"split feasibility");if(pts.length){ck(Math.min(...pts)===Math.min(...vertices)&&Math.max(...pts)===Math.max(...vertices),"split extrema");let lo=Math.min(...vertices),hi=Math.max(...vertices),sq=lo<=0&&hi>=0?0:Math.min(lo*lo,hi*hi);ck(pts.every(x=>x*x>=sq&&x*x<=Math.max(lo*lo,hi*hi)),"split interval gain")}else nsEmpty++;ns++}
 // Actual finite orthogonal panel: P onto first coordinate block; unchanged complement contributes constant and gap.
 let panel=0;
 for(let t=0;t<300;t++){let a=Array.from({length:3},()=>rnd(7)-3),b=Array.from({length:3},()=>rnd(7)-3),c=Array.from({length:3},()=>rnd(7)-3),x=rnd(9)-4,y=rnd(9)-4;let r=a.map((q,i)=>q*x-b[i]),s=c.map(q=>q*y),full=dot(r,r)+dot(s,s),cost=dot(r,r),constant=dot(s,s);ck(full===cost+constant,"orthogonal panel");let z=rnd(9)-4,R=a.map((q,i)=>q*z-b[i]);ck(full-(dot(R,R)+constant)===cost-dot(R,R),"constant argmin");panel++}
 // exact approximate inverse error identity using noncommuting integer matrices with unimodular g.
 let gr=0;const I=[[1,0],[0,1]],sub=(A,B)=>A.map((a,i)=>a.map((x,j)=>x-B[i][j])),same=(A,B)=>A.every((a,i)=>a.every((x,j)=>x===B[i][j]));
 for(let t=0;t<300;t++){let a=rnd(9)-4,b=rnd(9)-4,g=[[1,a],[b,1+a*b]],gi=[[1+a*b,-a],[-b,1]],X=Array.from({length:2},()=>Array.from({length:2},()=>rnd(9)-4)),R=sub(I,matmul(g,X));ck(same(sub(gi,X),matmul(gi,R)),"inverse residual");gr++}
 return {fourier:{checks,diag,off,displacement,falseEdgeWeight:displacement[1],rawEdges:E.length},history,empty,ym,ns,nsEmpty,panel,gr}
}
console.log(JSON.stringify(check75([[0,1],[1,2],[2,3],[3,4],[4,5],[4,1],[5,6],[5,3],[5,0],[6,7],[6,6],[7,8],[8,9],[9,9],[9,10],[10,11],[10,1]])));
