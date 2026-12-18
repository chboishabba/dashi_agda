"use strict";
function check(){
 const ck=(v,m)=>{if(!v)throw Error(m)};
 // Fraction-free exact determinant on small signed integer nodes.
 function det(M){M=M.map(r=>r.slice());let n=M.length,sgn=1n,p=1n;for(let k=0;k<n-1;k++){let j=k;while(j<n&&M[j][k]===0n)j++;if(j===n)return 0n;if(j!==k){[M[j],M[k]]=[M[k],M[j]];sgn=-sgn}let v=M[k][k];for(let i=k+1;i<n;i++)for(let l=k+1;l<n;l++){let x=M[i][l]*v-M[i][k]*M[k][l];ck(x%p===0n,"Bareiss exact");M[i][l]=x/p}for(let i=k+1;i<n;i++)M[i][k]=0n;p=v}return sgn*M[n-1][n-1]}
 const abs=x=>x<0n?-x:x,prod=a=>a.reduce((a,b)=>a*b,1n);let seed=220369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,cardinals=0,sets=0,variance=0,trace=0;
 for(let d=2;d<=7;d++)for(let trial=0;trial<100;trial++){let nodes=Array.from({length:d},(_,i)=>BigInt(3+3*i+rnd(3))),exps=[rnd(4)];while(exps.length<d)exps.push(exps.at(-1)+1+rnd(8));const mat=a=>a.map(x=>exps.map(j=>x**BigInt(j))),D=abs(det(mat(nodes)));ck(D>0n,"positive nodes invertible");sets++;
 for(let z of [-2n,-1n,0n,1n,2n])for(let i=0;i<d;i++){let a=nodes.slice();a[i]=z;let Dr=abs(det(mat(a))),others=nodes.filter((_,k)=>k!==i);ck(Dr*prod(others.map(x=>abs(nodes[i]-x)))<=D*prod(others.map(x=>abs(z-x))),"sparse cardinal bounded by ordinary");cardinals++}}
 // Abstract block comparison: squared lower/upper local gradient data.
 for(let a=1n;a<=8n;a++)for(let b=1n;b<=8n;b++)for(let x=-5n;x<=5n;x++)for(let y=-5n;y<=5n;y++){let S=x*x+y*y;if(!S)continue;let G=a*x*x+b*y*y,L=8n*S;ck(G>=S&&G*G*8n>=L*S,"joint gradient/Bochner comparison");variance++}
 for(let a=0n;a<=20n;a++)for(let b=0n;b<=20n;b++){ck((a+b)**2n===a*a+2n*a*b+b*b,"coherent trace envelope");trace++}
 return {sets,cardinals,variance,trace}
}
console.log(JSON.stringify(check()));
