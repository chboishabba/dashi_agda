// Exact scalar phase packet reference; not original PD rows.
function packetCheck(){
 let checks=0,packets=0,zero=0,seed=369;
 const ck=(a,m)=>{checks++;if(!a)throw Error(m)},mod=(a,m)=>(a%m+m)%m;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const comb=(n,j)=>j===0||j===n?1:comb(n-1,j-1)+comb(n-1,j);
 for(const M of [5,25,125])for(const g of [5,25,125])for(const kind of ["phi","rho"]){
  const h=kind==="phi"?g:g/5,k=kind==="phi"?5:1,div=kind==="phi"?25:1,wide=M*div;
  for(let b=-(h-1)/2;b<=(h-1)/2;b++)for(let r=0;r<3;r++)for(let eps=0;eps<2;eps++)if(r+eps<3)for(let j=0;j<=r;j++){
   let v=5**Math.max(0,2-j-eps)*rand(wide),C=mod(v*(k*g/h)**j*k**eps*comb(r,j),wide);
   ck(C%div===0,"division after combined factors");
   let a=Array.from({length:g},(_,i)=>i-(g-1)/2).filter(a=>mod(k*a-b,h)===0);
   let parents=kind==="phi"&&b%5?[]:Array.from({length:5},(_,i)=>(kind==="phi"?b/5:b)+(i-2)*(g/5));
   ck(JSON.stringify(a)===JSON.stringify(parents),"parent family");
   if(!a.length){zero++;continue}
   let vq=Array.from({length:5},()=>rand(M)),s=0;
   for(let i=0;i<5;i++){
    let q=(k*a[i]-b)/h;
    ck(q===i-2,"signed carry");
    let direct=mod(v*(k*g/h)**j*k**eps*comb(r,j)*q**(r-j),wide)/div;
    ck(direct===mod(C/div*q**(r-j),M),"combined exact scalar");
    s+=direct*vq[i];
   }
   let moment=vq.reduce((a,x,i)=>a+x*(i-2)**(r-j),0);
   ck(mod(s,M)===mod(C/div*moment,M),"one retained moment");
   packets++;
  }
 }
 return {checks,packets,zero}
}
console.log(JSON.stringify(packetCheck(),null,2));
