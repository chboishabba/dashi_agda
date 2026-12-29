// Canyellas et al. doi:10.1038/s41567-024-02551-8; Slater-Koster and Pauli SOC prior art.
// Reuses committed Bi reference; Maxwell link orientation/gauge/work prior art from
// master scripts/check_sc_tdgl_maxwell_braking.py and F10 signed ports.
// Synthetic pz and link field, not source-fitted or self-consistent material.
// Run: node scripts/bi_fractal_369_atomic_maxwell_audit.cjs
function atomicGaugeAudit(R){
 const {cell,graph,matrix,zero,sub,solve,mul,inverse,ldos,delta}=R;
 let counts={},worst={};
 function check(k,e,t=1e-9){if(!Number.isFinite(e)||e>t)throw Error(k+": "+e);counts[k]=(counts[k]||0)+1;worst[k]=Math.max(worst[k]||0,e)}
 function id(n){let a=zero(n);for(let i=0;i<n;i++)a[i][2*i]=1;return a}
 function adj(a){let b=zero(a[0].length/2,a.length);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){b[j][2*i]=a[i][2*j];b[j][2*i+1]=-a[i][2*j+1]}return b}
 function scale(a,s){return a.map(r=>r.map(v=>v*s))}
 function add(a,b){return a.map((r,i)=>r.map((v,j)=>v+b[i][j]))}
 function conj(a){return a.map(r=>r.map((v,j)=>j%2?-v:v))}
 function kron(a,b){let c=zero(a.length*b.length,a[0].length*b[0].length/4);for(let i=0;i<a.length;i++)for(let j=0;j<a[0].length/2;j++)for(let k=0;k<b.length;k++)for(let l=0;l<b[0].length/2;l++){let x=a[i][2*j],y=a[i][2*j+1],u=b[k][2*l],v=b[k][2*l+1],row=i*b.length+k,col=j*b[0].length/2+l;c[row][2*col]=x*u-y*v;c[row][2*col+1]=x*v+y*u}return c}
 function diagPhase(xs){let a=zero(xs.length);xs.forEach((v,i)=>{a[i][2*i]=Math.cos(v);a[i][2*i+1]=Math.sin(v)});return a}
 function real(a){return a.map(r=>r.flatMap(v=>[v,0]))}
 function norm(a){return Math.max(...a.flatMap(r=>r.map(Math.abs)))}
 const sx=real([[0,1],[1,0]]),sy=[[0,0,0,-1],[0,1,0,0]],sz=real([[1,0],[0,-1]]);
 // Real Cartesian p-vector representation, with s a trivial summand.
 function L(axis){let a=zero(4),j=(axis+1)%3+1,k=(axis+2)%3+1;a[j][2*k+1]=-1;a[k][2*j+1]=1;return a}
 const lx=L(0),ly=L(1),lz=L(2),S=add(add(kron(lx,sx),kron(ly,sy)),kron(lz,sz));
 const keep=[0,1,2,3,4,5],omit=[6,7],A=sub(S,keep,keep),B=sub(S,keep,omit);
 check("atomic projected SOC",delta(A,kron(sub(lz,[0,1,2],[0,1,2]),sz)));
 check("atomic omitted SOC is nonzero",Math.abs(norm(B)-1));
 check("atomic full SOC Hermitian",delta(S,adj(S)));
 const orbital=real([[1,0,0,0],[0,-.5,-Math.sqrt(3)/2,0],[0,Math.sqrt(3)/2,-.5,0],[0,0,0,1]]);
 const theta=2*Math.PI/3, spin=diagPhase([-theta/2,theta/2]),U=kron(orbital,spin);
 check("spinful C3 double cover",delta(mul(mul(U,U),U),scale(id(8),-1)));
 check("full atomic SOC covariance",delta(mul(mul(U,S),adj(U)),S));
 const F=zero(4);F[0][0]=1;F[3][6]=1;F[1][2]=1/Math.sqrt(2);F[2][3]=1/Math.sqrt(2);F[1][4]=1/Math.sqrt(2);F[2][5]=-1/Math.sqrt(2);
 check("atomic magnetic basis unitarity",delta(mul(adj(F),F),id(4)));
 check("atomic C3 character diagonalization",delta(mul(mul(adj(F),orbital),F),diagPhase([0,-theta,theta,0])));
 check("atomic Lz magnetic basis",delta(mul(mul(adj(F),lz),F),real([[0,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,0]])));
 const T=kron(id(4),real([[0,1],[-1,0]]));
 check("Kramers T squared",delta(mul(T,conj(T)),scale(id(8),-1)));
 check("atomic time reversal",delta(mul(mul(T,conj(S)),adj(T)),S));
 // Fit is a projected SOC operator, not a paid atomic downfolding.
 // Synthetic omitted pz energy and full SOC: demonstrate correction and reopening.
 for(let gap of [.3,1,3])for(let E of [-.1,.138,.22]){
   const H=scale(S,.1);for(let i of omit)H[i][2*i]+=gap;
   const z=scale(id(8),E);for(let i=0;i<8;i++)z[i][2*i+1]=.04;
   const M=add(z,scale(H,-1)),aa=sub(M,keep,keep),bb=sub(M,keep,omit),cc=sub(M,omit,keep),dd=sub(M,omit,omit);
   const corr=mul(bb,solve(dd,cc)),Q=add(aa,scale(corr,-1));
   check("atomic pz Schur parity",delta(inverse(Q),sub(inverse(M),keep,keep)));
   check("atomic projection not downfold",norm(corr)>1e-5?0:1);
 }
 function phase(a,x){return [a[0]*Math.cos(x)-a[1]*Math.sin(x),a[0]*Math.sin(x)+a[1]*Math.cos(x)]}
 // Directed a_ij phase for H_ij. All units hbar=charge=1.
 function gauge(H,ph){let a=zero(H.length);for(let i=0;i<H.length;i++)for(let j=0;j<H.length;j++){let z=phase([H[i][2*j],H[i][2*j+1]],ph(Math.floor(i/3),Math.floor(j/3)));a[i][2*j]=z[0];a[i][2*j+1]=z[1]}return a}
 for(let g of [0,1,2]){
  const c=cell(g),G=graph(c),n=G.pts.length,idx=new Map(G.pts.map((p,i)=>[p,i]));
  const coords=G.pts.map(p=>p.split(",").map(Number)),edges=G.edges.map(([p,q])=>[idx.get(p),idx.get(q)]);
  const H=scale(matrix(G,[0,0],1,.1),-1),Hd=scale(matrix(G,[0,0],-1,.1),-1);
  check("Bi spinful TR block",delta(conj(H),Hd));
  const chi=coords.map(([x,y])=>.13*Math.sin(x+2*y)),dchi=coords.map(([x,y])=>.08*Math.cos(x-y));
  const raw=(i,j)=>.07*(coords[i][0]*coords[j][1]-coords[i][1]*coords[j][0]);
  const Hf=gauge(H,raw),H2=gauge(H,(i,j)=>raw(i,j)+chi[i]-chi[j]),D=diagPhase(chi.flatMap(x=>[x,x,x]));
  check("Bi electromagnetic gauge covariance",delta(H2,mul(mul(D,Hf),adj(D))));
  check("Bi gauge hermiticity",delta(H2,adj(H2)));
  const psi=coords.flatMap(([x,y],i)=>[0,1,2].map(k=>[Math.sin(i+1.1*k)/(3*n)**.5,Math.cos(i-.7*k)/(3*n)**.5]));
  const p2=mul(D,psi);
  const z=scale(id(H.length),.138);for(let i=0;i<H.length;i++)z[i][2*i+1]=.04;
  const G1=inverse(add(z,scale(Hf,-1))),G2=inverse(add(z,scale(H2,-1)));
  for(let i=0;i<n;i++)check("Bi LDOS gauge invariance",Math.abs(ldos(G1,i)-ldos(G2,i)));
  function currents(a,p){let J=[],div=Array(n).fill(0);for(let [i,j] of edges){let v=0;for(let k=0;k<3;k++)for(let l=0;l<3;l++){let [x,y]=p[3*i+k],[u,w]=p[3*j+l],r=a[3*i+k][2*(3*j+l)],s=a[3*i+k][2*(3*j+l)+1];v+=x*(r*w+s*u)-y*(r*u-s*w)}let out=-2*v;J.push(out);div[i]+=out;div[j]-=out}return {J,div}}
  let j=currents(Hf,psi),j2=currents(H2,p2),hp=mul(Hf,psi);
  for(let i=0;i<n;i++){let dr=0;for(let k=0;k<3;k++){let [x,y]=psi[3*i+k],[u,v]=hp[3*i+k];dr+=2*(x*v-y*u)}check("Bi local charge continuity",Math.abs(dr+j.div[i]))}
  for(let k=0;k<edges.length;k++)check("Bi link current gauge invariance",Math.abs(j.J[k]-j2.J[k]));
  check("Bi global charge conservation",Math.abs(j.div.reduce((a,b)=>a+b,0)));
  const set=new Set(edges.flatMap(([i,j])=>[`${i},${j}`,`${j},${i}`]));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(set.has(`${i},${j}`))for(let k=j+1;k<n;k++)if(set.has(`${j},${k}`)&&set.has(`${k},${i}`)){
    let grad=(i,j)=>chi[i]-chi[j];check("Bi oriented loop curl-grad",Math.abs(grad(i,j)+grad(j,k)+grad(k,i)));
    let flux=raw(i,j)+raw(j,k)+raw(k,i),flux2=raw(i,j)+grad(i,j)+raw(j,k)+grad(j,k)+raw(k,i)+grad(k,i);check("Bi magnetic holonomy invariant",Math.abs(flux-flux2));
  }
  let dot=(i,j)=>.02*(coords[i][0]*coords[j][1]-coords[i][1]*coords[j][0]),phi=coords.map(([x,y])=>.03*x-.04*y);
  for(let [i,j] of edges){let e=-dot(i,j)-phi[i]+phi[j],e2=-(dot(i,j)+dchi[i]-dchi[j])-(phi[i]-dchi[i])+(phi[j]-dchi[j]);check("Bi electric link gauge invariance",Math.abs(e-e2))}
  const energy=a=>mul(adj(psi),mul(a,psi))[0][0],eps=1e-5;
  const plus=gauge(H,(i,j)=>raw(i,j)+eps*dot(i,j)),minus=gauge(H,(i,j)=>raw(i,j)-eps*dot(i,j));
  const work=edges.reduce((s,[i,k],l)=>s+j.J[l]*dot(i,k),0);
  check("Bi link work derivative",Math.abs((energy(plus)-energy(minus))/(2*eps)-work),1e-8);
  check("Bi flux nontrivial control",norm(add(Hf,scale(H,-1)))>1e-6?0:1);
 }
 return {checks:Object.values(counts).reduce((a,b)=>a+b,0),counts,worst,scope:"numerical finite projected model; synthetic pz and electromagnetic phases; no measured Maxwell or atomic calibration"};
}
console.log(JSON.stringify(atomicGaugeAudit(require("./bi_fractal_369_reference.cjs")),null,2));
