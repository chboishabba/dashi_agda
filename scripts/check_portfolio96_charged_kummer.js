/* Portfolio96. Exact finite F3 A2/S3 paired and ramified socle tensor controls. Source-identified comparison, not original arithmetic identification. */
function run(){
 const m=x=>(x%3+3)%3;
 const vec=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
 const rot=([q,h])=>[q,m(h-q)],ref=([q,h])=>[m(-q),h];
 const psi=(u,v)=>m(u[1]*v[0]-u[0]*v[1]);
 const gram=(u,v)=>m(2*u[0]*v[0]);
 let checks={kummerPairTests:0,hiddenGramTests:0,scalarInvariantForms:0,chargedInvariantForms:0,cyclotomicTensorTests:0,tensorDualBasisTests:0,integralChecks:0};
 for(let u of vec)for(let v of vec){
   if(psi(rot(u),rot(v))!==psi(u,v)||psi(ref(u),ref(v))!==m(-psi(u,v)))throw Error("charge");
   if(gram(rot(u),rot(v))!==gram(u,v)||gram(ref(u),ref(v))!==gram(u,v))throw Error("gram");
   if(psi(u,v)!==m(-psi(v,u)))throw Error("alternating");
   checks.kummerPairTests+=3;checks.hiddenGramTests+=2;
 }
 for(let [q,h] of vec){
  if(psi([q,h],[1,0])!==h||psi([q,h],[0,1])!==m(-q))throw Error("readback");
  if(gram([0,1],[q,h])!==0)throw Error("radical");
  checks.hiddenGramTests+=3;
 }
 const T=[[0,2],[1,2]],S=[[1,0],[1,2]];
 const prod=(A,B)=>[[m(A[0][0]*B[0][0]+A[0][1]*B[1][0]),m(A[0][0]*B[0][1]+A[0][1]*B[1][1])],[m(A[1][0]*B[0][0]+A[1][1]*B[1][0]),m(A[1][0]*B[0][1]+A[1][1]*B[1][1])]];
 const transpose=A=>[[A[0][0],A[1][0]],[A[0][1],A[1][1]]];
 const same=(A,B,sgn)=>[0,1].every(i=>[0,1].every(j=>A[i][j]===m(sgn*B[i][j])));
 const det=A=>m(A[0][0]*A[1][1]-A[0][1]*A[1][0]);
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++){
   const A=[[a,b],[c,d]];
   if(same(prod(prod(transpose(T),A),T),A,1)){
    if(same(prod(prod(transpose(S),A),S),A,1)){
     if(det(A)!==0)throw Error("unexpected perfect invariant scalar");
     checks.scalarInvariantForms++;
    }
    if(same(prod(prod(transpose(S),A),S),A,-1)){
      if((a!==0||b!==0||c!==0||d!==0)&&det(A)===0)throw Error("singular charged form");
      checks.chargedInvariantForms++;
    }
   }
 }
 if(checks.scalarInvariantForms!==3||checks.chargedInvariantForms!==3)throw Error("form classification");
 for(let n=0;n<=4;n++){
  const e=2*3**n;
  for(let u of vec)for(let v of vec)for(let j=0;j<e;j++){
    const l=e-1-j;
    const source=psi(u,v);
    const transformed=m(psi(ref(u),ref(v))*(j%2?-1:1)*(l%2?-1:1));
    if(transformed!==source)throw Error("diagonal charge mismatch");
    checks.cyclotomicTensorTests++;
  }
  for(let j=0;j<e;j++)for(let type=0;type<2;type++){
    const u=type===0?[1,0]:[0,1],v=type===0?[0,1]:[1,0],l=e-1-j;
    if(psi(u,v)===0||l+j!==e-1)throw Error("dual basis");
    checks.tensorDualBasisTests++;
  }
 }
 const G=[[2,-1],[-1,2]],ti=[[0,-1],[1,-1]],si=[[1,0],[1,-1]],j=[[0,1],[-1,0]];
 const mul=(A,B)=>[[A[0][0]*B[0][0]+A[0][1]*B[1][0],A[0][0]*B[0][1]+A[0][1]*B[1][1]],[A[1][0]*B[0][0]+A[1][1]*B[1][0],A[1][0]*B[0][1]+A[1][1]*B[1][1]]];
 const tp=A=>[[A[0][0],A[1][0]],[A[0][1],A[1][1]]];
 const eq=(A,B)=>JSON.stringify(A)===JSON.stringify(B);
 if(!eq(mul(mul(tp(ti),G),ti),G)||!eq(mul(mul(tp(si),G),si),G))throw Error("integral gram");
 if(!eq(mul(mul(tp(ti),j),ti),j)||!eq(mul(mul(tp(si),j),si),[[0,-1],[1,0]]))throw Error("integral det");
 if(G[0][0]*G[1][1]-G[0][1]*G[1][0]!==3)throw Error("disc");
 let v=[1,2],dv=[-v[0]-v[1],v[0]-2*v[1]];
 if(dv[0]!==-3||dv[1]!==-3||m(dv[0]/3+dv[1]/3)===0)throw Error("Bockstein");
 checks.integralChecks+=5;
 return checks;
}
console.log(JSON.stringify(run()));
