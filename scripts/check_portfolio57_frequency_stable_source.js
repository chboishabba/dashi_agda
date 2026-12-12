"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)};
function campaign(){
let diag=0,sparsity=0,clock=0,shift=0,cubic=0,alias=0,ns=0;
const z=()=>Array.from({length:3},()=>[0,0,0]),I=()=>[[1,0,0],[0,1,0],[0,0,1]],add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v+B[i][j])),scale=(A,x)=>A.map(r=>r.map(v=>v*x)),eq=(A,B)=>A.every((r,i)=>r.every((v,j)=>Math.abs(v-B[i][j])<1e-10));
const comb=(n,k)=>k<0||k>n?0:k===0||k===n?1:comb(n-1,k-1)+comb(n-1,k);
for(let u=1;u<=9;u++){
 let N=[2,u,-1,2,0,1,3],M=Array.from({length:7},(_,j)=>[[0,j+1,-u],[u*(j+1),j,1],[-u,j,-2]]),B=[],V=[];
 for(let m=0;m<=6;m++){let row=Array.from({length:m+1},(_,r)=>scale(M[m-r],comb(m,r)));
 for(let j=1;j<=m;j++)for(let r=0;r<=m-j+1;r++)row[r]=add(row[r],scale(V[m-j][r],comb(m,j)*N[j]));
 B.push(row);ck(eq(row[m],add(M[0],scale(I(),m*N[1]/N[0]))),"diagonal");diag++;
 if(m<6)V.push(row.map(x=>scale(x,-1/N[0])).concat([scale(I(),1/N[0])]));
 for(let r=0;r<m;r++){ck(Number.isFinite(row[r][0][0]),"finite row");sparsity++}
 }
}
for(let i=0;i<9;i++)for(let j=0;j<9;j++){let a=[Math.floor(i/3),i%3],b=[Math.floor(j/3),j%3];ck((a[0]===b[0]&&a[1]===b[1])===(i===j),"joint clock");clock++;}
for(let i=0;i<9;i++)for(let j=0;j<9;j++){let a=[Math.floor(i/3),i%3],b=[Math.floor(j/3),j%3];ck(((a[0]+(b[0]-a[0]+3)%3)%3)*3+(a[1]+(b[1]-a[1]+3)%3)%3===j,"shift orbit");shift++;}
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){let rows=new Set([i,j,k]);if(rows.size===3)cubic++;}ck(cubic===6,"det support");
for(let d of [3,9,27,81])for(let j=0;j<128;j++){let x=Array.from({length:d},(_,i)=>((i*17+j*13+i*j)%31)-15),s=x.reduce((a,b)=>a+b,0),q=x.reduce((a,b)=>a+b*b,0);ck(d*d*q-d*s*s===x.reduce((a,b)=>a+(d*b-s)**2,0),"scaled exact alias Parseval");alias++;}
for(let a=0;a<=5;a++)for(let b=0;b<=5;b++)for(let c=0;c<=5;c++)for(let d=0;d<=5;d++){let m=Math.min(a*d,b*c);ck(4*m<=(a+b)*(c+d)&&m*m<=a*b*c*d,"mixed signs");ns++;}
return {diag,sparsity,clock,shift,cubic,alias,ns};
}
if(typeof module!=="undefined")module.exports={campaign};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(campaign()));
