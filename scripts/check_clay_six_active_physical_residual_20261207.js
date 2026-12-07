'use strict';
// Johl Brown / DASHI, finite exact integer/rational controls only.
// PNP actual-source differential has independent receipt on #1548.
function campaign(){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0};
 const ck=(lane,x,m)=>{if(!x)throw Error(lane+": "+m);counts[lane]++};
 const absN=x=>x<0n?-x:x;
 function gcd(a,b){a=absN(a);b=absN(b);while(b){let t=a%b;a=b;b=t}return a}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>q(a[0]**BigInt(n),a[1]**BigInt(n)),abs=a=>q(absN(a[0]),a[1]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],sum=xs=>xs.reduce(add,q(0)),min=(a,b)=>le(a,b)?a:b;
 // Exact half-gap budgets, active cone, high-shell dissipation.
 for(let j=0;j<=6;j++)for(let t=j;t<=7;t++)for(let a=0;a<=5;a++)for(let b=0;b<=5;b++)for(let c=0;c<=5;c++)for(let D=0;D<=3;D++){
  let L=q(4**j),H=q(4**t),g=q(2**j,2**t),d=q(D,3),zs=[q(a,2),q(b,2),q(c,2)],z=zs.reduce(min),A=mul(mul(d,g),z);
  ck("NS",eq(mul(mul(d,pow(g,2)),z),mul(A,g))&&eq(mul(mul(d,pow(g,4)),z),mul(A,pow(g,3))),"retained half-gap");
  let E=add(div(pow(zs[0],2),L),div(add(pow(zs[1],2),pow(zs[2],2)),H)),eps=q(1,2);
  if(!le(A,eps)){
   ck("NS",le(mul(pow(eps,2),H),mul(E,pow(L,2))),"active scale cone");
   ck("NS",le(div(mul(pow(eps,2),pow(H,2)),L),mul(H,pow(zs[2],2))),"active high-shell dissipation");
  }
 }
 // Sum of actual selected high-shell indicator budgets, finite rational
 // profiles only. No flow or regularity claim.
 for(let mask=0;mask<256;mask++){
  let ds=[],active=[];for(let j=0;j<8;j++){let H=4**j,z=(mask>>j&1)?q(3,2):q(1,4);ds.push(mul(q(H),pow(z,2)));active.push((mask>>j&1)?q(H):q(0))}
  ck("NS",le(sum(active),sum(ds)),"disjoint dissipation payment");
 }
 // Lacunary exact shear energy mass at initial time. The actual vanishing
 // nonlinearity is from the source geometry, not established by this sum.
 for(let n=1;n<=40;n++){let E=sum(Array.from({length:n},(_,j)=>q(8,4n**BigInt(j+1))));ck("NS",le(E,q(8,3)),"uniform lacunary initial energy")}
 // Centered reflected pair exact finite geometric remainder.
 for(let r=-16;r<=16;r++)for(let z=-12;z<=12;z++)if(r&&z!==r&&z!==-r)for(let n=0;n<=8;n++){
  let K=add(add(q(1,z-r),q(1,r)),add(q(1,z+r),q(-1,r)));
  let P=q(2*z,z*z-r*r),x=q(z*z,r*r),part=mul(q(-2*z,r*r),sum(Array.from({length:n},(_,h)=>pow(x,h))));
  ck("RH",eq(K,P)&&eq(P,add(part,mul(pow(x,n),P))),"reflected canonical pair");
  ck("RH",eq(abs(sub(P,part)),mul(pow(abs(x),n),abs(P))),"exact pair remainder");
 }
 // BSD torsion triangle on the actual abstract four-point table:
 // check cancellation hypotheses and exact observable order on separated
 // finite measures, not elliptic-group or real-period proof.
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)if((a^b)===c&&(a^c)===b)ck("BSD",(a^a)===0,"torsion triangle");
 for(let l=0;l<=8;l++)for(let r=l+1;r<=16;r++)for(let p=0;p<=12;p++)for(let t=0;t<=12;t++){
  let delta=q(p-t,12),m1=mul(delta,q(r-l)),obs=mul(delta,q(r*r-l*l));
  ck("BSD",eq(m1,q(0))===eq(obs,q(0))&&le(abs(m1),abs(obs)),"monotone separated observable");
 }
 // Original cubic companion, existing trace dual, actual pi inverse and
 // orientation trace decoder.
 const M=[[0,0,1],[1,0,2],[0,1,-1]].map(r=>r.map(v=>q(v))),I=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>q(i===j?1:0)));
 const matmul=(a,b)=>a.map(row=>b[0].map((_,j)=>sum(row.map((x,k)=>mul(x,b[k][j]))))),matadd=(a,b)=>a.map((r,i)=>r.map((x,j)=>add(x,b[i][j]))),scale=(a,c)=>a.map(r=>r.map(x=>mul(c,x))),mateq=(a,b)=>a.every((r,i)=>r.every((x,j)=>eq(x,b[i][j]))),trace=a=>sum(a.map((r,i)=>r[i]));
 const powers=[I];for(let j=1;j<=4;j++)powers.push(matmul(powers[j-1],M));
 const G=[[3,-1,5],[-1,5,-4],[5,-4,13]].map(r=>r.map(v=>q(v))),Gd=[[49,-7,-21],[-7,14,7],[-21,7,14]].map(r=>r.map(v=>q(v,49)));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)ck("Hodge",eq(G[i][j],trace(powers[i+j])),"actual companion trace");
 const P=matadd(scale(I,q(2)),scale(M,q(-1))),Pi=scale(matadd(matadd(powers[2],scale(M,q(3))),scale(I,q(4))),q(1,7));
 const En=scale(matmul(G,P),q(-20)),De=scale(matmul(Pi,Gd),q(-1,20));
 ck("Hodge",mateq(matmul(P,Pi),I)&&mateq(matmul(Pi,P),I),"pi inverse");
 ck("Hodge",mateq(matmul(En,De),I)&&mateq(matmul(De,En),I),"actual trace decoder");
 for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++){
  let v=[[q(a)],[q(b)],[q(c)]];ck("Hodge",mateq(matmul(De,matmul(En,v)),v),"orientation coordinates");
 }
 // Exact factorized Hellinger finite source with normalized square-root
 // probabilities given by Pythagorean triples; nonidentical separator
 // marginals have a uniform midpoint law by reversed roots.
 const roots=[[q(3,5),q(4,5)],[q(5,13),q(12,13)],[q(8,17),q(15,17)],[q(4,5),q(3,5)]];
 const aff=(a,b)=>sum(a.map((x,i)=>mul(x,b[i])));
 for(const ps of roots){const qs=[ps[1],ps[0]],AS=aff(ps,qs);
  for(let seed=0;seed<256;seed++){
   let pp=Array.from({length:2},(_,s)=>Array.from({length:3},(_,i)=>roots[(seed+3*s+i*7)%4]));
   let qq=Array.from({length:2},(_,s)=>Array.from({length:3},(_,i)=>roots[(Math.floor(seed/(i+1))+s+i*3)%4]));
   let As=pp.map((p,s)=>p.map((r,i)=>aff(r,qq[s][i])).reduce(mul,q(1)));
   let full=q(0);
   for(let s=0;s<2;s++)for(let x=0;x<8;x++){
    let term=mul(ps[s],qs[s]);for(let i=0;i<3;i++){let b=x>>i&1;term=mul(term,mul(pp[s][i][b],qq[s][i][b]))}full=add(full,term);
   }
   let exact=add(mul(mul(ps[0],qs[0]),As[0]),mul(mul(ps[1],qs[1]),As[1]));
   ck("YM",eq(full,exact)&&le(full,AS),"conditional affinity factorization");
   let m=div(full,AS);
   ck("YM",le(mul(As[0],As[1]),pow(m,2)),"midpoint-law Jensen equivalent");
  }
 }
 // Total conditional score variance: finite independent Bernoulli
 // components given separator; all exact integer weights.
 for(let w=1;w<=4;w++)for(let x=-3;x<=3;x++)for(let y=-3;y<=3;y++)for(let z=-3;z<=3;z++){
  let ps=[q(w,5),q(5-w,5)],means=[],vars=[],E=q(0),E2=q(0);
  for(let s=0;s<2;s++){let a=x+s,b=y-2*s,c=z+s;let vals=[a,a+b,a+c,a+b+c].map(v=>q(v));let m=div(sum(vals),q(4)),v=sub(div(sum(vals.map(v=>pow(v,2))),q(4)),pow(m,2));means.push(m);vars.push(v);E=add(E,mul(ps[s],m));E2=add(E2,mul(ps[s],div(sum(vals.map(v=>pow(v,2))),q(4))))}
  let lhs=sub(E2,pow(E,2)),rhs=add(sum(ps.map((p,s)=>mul(p,vars[s]))),sub(sum(ps.map((p,s)=>mul(p,pow(means[s],2)))),pow(E,2)));
  ck("YM",eq(lhs,rhs),"retained connected score variance");
 }
 return counts
}
console.log(JSON.stringify(campaign()));
