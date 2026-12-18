/* Portfolio97 exact integer A2 / Kummer cyclic H1 / discriminant source regression.
 * Pure integer arithmetic, all original matrices, deterministic exhaustive controls.
 * Classical root-weight and cyclic cohomology; no syntax-only acceptance claim. */
"use strict";
const I=[[1,0],[0,1]],T=[[0,-1],[1,-1]],S=[[1,0],[1,-1]];
const Delta=[[-1,-1],[1,-2]],U=[[-1,1],[0,-1]],G=[[2,-1],[-1,2]];
const J=[[1,-1],[0,-1]],Tinverse=[[-1,1],[-1,0]];
const mul=(A,B)=>[[A[0][0]*B[0][0]+A[0][1]*B[1][0],A[0][0]*B[0][1]+A[0][1]*B[1][1]],[A[1][0]*B[0][0]+A[1][1]*B[1][0],A[1][0]*B[0][1]+A[1][1]*B[1][1]]];
const tr=A=>[[A[0][0],A[1][0]],[A[0][1],A[1][1]]];
const mv=(A,x)=>[A[0][0]*x[0]+A[0][1]*x[1],A[1][0]*x[0]+A[1][1]*x[1]];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ok=(x,msg)=>{if(!x)throw Error(msg)};
const mod=(x,n)=>((x%n)+n)%n;
const qDelta=x=>mod(x[0]+x[1],3),qG=x=>mod(x[0]-x[1],3);
const weightNumerator=x=>[-2*x[0]+x[1],-x[0]-x[1]];
function check(){
const c={matrix:0,integer:0,dual:0,cohomology:0,precision:0,discriminant:0,negative:0};
for(const [A,B] of [[mul(U,Delta),G],[mul(Delta,S),mul(J,Delta)],[mul(Delta,T),mul(T,Delta)],[mul(T,T),Tinverse],[mul(J,J),I],[mul(S,S),I],[mul(mul(S,T),S),Tinverse],[mul(mul(J,T),J),Tinverse],[mul(mul(tr(T),G),T),G],[mul(mul(tr(S),G),S),G]]){
 ok(eq(A,B),"integral matrix identity"); c.matrix++;
}
ok(G[0][0]*G[1][1]-G[0][1]*G[1][0]===3,"discriminant index");
ok(U[0][0]*U[1][1]-U[0][1]*U[1][0]===1,"unimodular");
ok(eq(mul(T,mul(T,T)),I),"cyclic norm");
c.matrix+=3;
for(let x=-15;x<=15;x++)for(let y=-15;y<=15;y++){
 const a=[x,y],Da=mv(Delta,a),Ga=mv(G,a),Ua=mv(U,a),Ja=mv(J,a),Sa=mv(S,a),Ta=mv(T,a),n=weightNumerator(a);
 ok(eq(mv(U,Da),Ga),"G=U Delta at original vector");
 ok(qDelta(Da)===0&&qG(Ga)===0,"original image annihilator");
 ok(qG(Ua)===mod(-qDelta(a),3),"induced quotient map");
 ok(qDelta(Ja)===qDelta(a),"twisted reflection charge");
 ok(qDelta(Sa)===mod(-qDelta(a),3),"naive reflection mismatch");
 ok(qDelta(Ta)===qDelta(a),"C3 acts trivially on H1");
 c.integer+=6;
 ok(eq(mv(Delta,n),a.map(v=>3*v)),"weight denominator Delta inverse");
 ok(eq(mv(G,n),Ua.map(v=>3*v)),"weight denominator Gram inverse");
 ok(eq(mv(S,n),weightNumerator(Ja)),"exact S3 twisted intertwiner");
 ok(eq(mv(T,n),weightNumerator(Ta)),"C3 intertwined");
 c.dual+=4;
}
for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++){
const z=[x,y],d=mv(Delta,[a,b]),g=mv(G,[a,b]);
ok(qDelta([x+d[0],y+d[1]])===qDelta(z),"well-defined H1");
ok(qG([x+g[0],y+g[1]])===qG(z),"well-defined discriminant");
c.cohomology+=2;
}
for(const N of [3,9,27,81,243]){
 let fixed=0;
 for(let x=0;x<N;x++)for(let y=0;y<N;y++){
  const d=mv(Delta,[x,y]);
  if(mod(d[0],N)===0&&mod(d[1],N)===0){
    fixed++;
    ok((x===0&&y===0)||
      (x===N/3&&y===2*N/3)||
      (x===2*N/3&&y===N/3),"original fixed-point line");
  }
  c.precision++;
 }
 ok(fixed===3,"exact fixed-count at each power");c.precision++;
}
const fixed=[1,2],dv=mv(Delta,fixed),b=dv.map(t=>t/3),Gv=mv(G,fixed),Ub=mv(U,b),w=weightNumerator(b);
ok(eq(dv,[-3,-3])&&eq(b,[-1,-1]),"Bockstein lift");
ok(eq(Gv,[0,3])&&eq(Ub,[0,1]),"fundamental covector");
ok(eq(w,fixed),"Bockstein maps to weight numerator");
ok(qDelta(b)===1&&qG(Ub)===2,"nonzero cyclic class / discriminant");
ok(fixed[0]*Gv[0]+fixed[1]*Gv[1]===6,"linking form 2/3");
ok(mv(T,fixed).every((t,i)=>mod(t-fixed[i],3)===0),"weight T class fixed");
ok(mv(S,fixed).every((t,i)=>mod(t-fixed[i],3)===0),"weight S class fixed");
c.discriminant+=7;
ok(qDelta(mv(S,[1,0]))!==qDelta([1,0]),"ordinary S action cannot replace crossed action");
ok(qDelta(mv(J,[1,0]))===qDelta([1,0]),"correct crossed action");
ok(qG([0,1])===2,"nonzero discriminant");
c.negative+=3;
return c;
}
const result=check();
if(typeof console!=="undefined")console.log(JSON.stringify(result));
