"use strict";
function check(){
 const assert=(x,m)=>{if(!x)throw Error(m)};let pair=0,diamonds=0,paths=0,costDifferent=0,partial=0;
 // Exact pair probability form, finite channel with rational rows:
 // uniform x=0,1; Pr(z=0|x)=a/d,b/d. For f=(1,-1) r=1.
 // V = 2ab/(d(a+b)) + 2(d-a)(d-b)/(d(2d-a-b)).
 // Common denominator; Hellinger affinity lower using rational square
 // lower bound from min(a,b), min(d-a,d-b).
 for(let d=2n;d<=32n;d++)for(let a=1n;a<d;a++)for(let b=1n;b<d;b++){
  const n=2n*a*b*(2n*d-a-b)+2n*(d-a)*(d-b)*(a+b),den=d*(a+b)*(2n*d-a-b);
  const overlap=(a<b?a:b)+(d-a<d-b?d-a:d-b);
  assert(n>=0n&&n<=den,"conditional variance range");
  assert(n*d*d>=den*overlap*overlap,"overlap floor");
  pair++;
 }
 // Contextual finite posets: prerequisites are earlier labels, all 5-node DAGs.
 // endpoint telescoping on typed chart x -> x + shift(I+i)-shift(I) + weight(i).
 // exact cost telescopes for cost c_i= (i+1)+popcount(I), order-dependent
 // comparison c_i=(i+1)*(popcount(I)+1).
 const n=5,pc=m=>{let k=0;for(;m;m&=m-1)k++;return k};
 for(let mask=0;mask<1024;mask++){
  let bit=0,pre=Array(n).fill(0);for(let j=0;j<n;j++)for(let i=0;i<j;i++,bit++)if(mask&(1<<bit))pre[j]|=1<<i;
  const enabled=(I,i)=>!(I&(1<<i))&&(pre[i]&I)===pre[i];
  const shift=I=>I*I-7*I,edge=(I,i,x)=>x+shift(I|1<<i)-shift(I)+i+1,c=(I,i)=>i+1+pc(I),bad=(I,i)=>(i+1)*(pc(I)+1);
  const visit=(I,x,co,bc,order)=>{
   const es=Array.from({length:n},(_,i)=>i).filter(i=>enabled(I,i));
   for(let a=0;a<es.length;a++)for(let b=a+1;b<es.length;b++){const i=es[a],j=es[b],Ii=I|1<<i,Ij=I|1<<j;
    assert(enabled(Ii,j)&&enabled(Ij,i),"enabled diamond");
    assert(edge(Ii,j,edge(I,i,x))===edge(Ij,i,edge(I,j,x)),"endpoint");
    assert(c(I,i)+c(Ii,j)===c(I,j)+c(Ij,i),"cost");
    assert(Math.abs(bad(I,i)+bad(Ii,j)-bad(I,j)-bad(Ij,i))<=4,"local cost defect");diamonds++;}
   if(I===31){assert(x===shift(31)-shift(0)+15&&co===25,"whole path");assert(Math.abs(bc-55)<=40,"global cost defect");paths++;if(bc!==55)costDifferent++;return;}
   for(const i of es)visit(I|1<<i,edge(I,i,x),co+c(I,i),bc+bad(I,i),order.concat(i));
  };visit(0,0,0,0,[]);
 }
 // Markov budget scalar: finite positive W and integer costs, cutoff L.
 for(let a=0n;a<=12n;a++)for(let b=0n;b<=12n;b++)for(let c=0n;c<=8n;c++)for(let d=0n;d<=8n;d++)for(let L=1n;L<=8n;L++){
  const B=a*c+b*d,tail=(c>L?a:0n)+(d>L?b:0n);
  assert(L*tail<=B,"weighted Markov");partial++;
 }
 return {pair,diamonds,paths,costDifferent,weightedTailControls:partial};
}
console.log(JSON.stringify(check()));
