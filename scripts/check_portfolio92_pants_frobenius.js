// Original 369 pants address and classical cyclotomic Frobenius; exact finite reference.
function campaign(){
 let checks=0,addresses=0,products=0,parity=0,defects=0,seed=369;
 const ck=(b,m)=>{checks++;if(!b)throw Error(m)},mod=x=>(x%3+3)%3,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const zero=n=>Array(n).fill(0),basis=(n,j)=>{let v=zero(n);if(j<n)v[j]=1;return v};
 const add=(a,b)=>a.map((x,i)=>mod(x+b[i])),scale=(a,s)=>a.map(x=>mod(x*s));
 function mul(a,b){let c=zero(a.length);for(let i=0;i<a.length;i++)if(a[i])for(let j=0;i+j<a.length;j++)if(b[j])c[i+j]=mod(c[i+j]+a[i]*b[j]);return c}
 const embed=(a,q)=>{let b=zero(a.length*q);a.forEach((x,j)=>b[j*q]=x);return b};
 const reopen=(a,q,r=0)=>Array.from({length:a.length/q},(_,j)=>a[q*j+r]);
 const F=(a,q)=>{let b=zero(a.length);for(let j=0;j*q<a.length;j++)b[j*q]=a[j];return b};
 const sign=a=>a.map((v,j)=>mod(v*(j%2?-1:1)));
 function addr(j,n){let d=Array(n);for(let i=n-1;i>=0;i--){d[i]=j%3;j=Math.floor(j/3)}return [j,d]}
 const read=([b,d])=>d.reduce((a,x)=>3*a+x,b);
 for(let m=1;m<=7;m++){
  let e=2*3**(m-1);
  for(let j=0;j<e;j++){let [b,d]=addr(j,m-1);ck(b===0||b===1,"orientation");ck(read([b,d])===j,"address round trip");ck(read([b,[...d,0]])===3*j,"original pants append");for(let r=0;r<3;r++)ck(eq(addr(3*j+r,m),[b,[...d,r]]),"suffix decoder");addresses++}
  for(let k=0;k<=m-1;k++){
   let q=3**k,E=e*q;
   if(E>1458)continue;
   let seen=new Set(),counts=[0,0];
   for(let j=0;j<E;j++){
    let [b,d]=addr(j,m+k-1),suffix=d.slice(m-1),parent=read([b,d.slice(0,m-1)]);let r=read([0,suffix]);
    ck(q*parent+r===j,"arbitrary suffix"); 
    // D=R F^k - F^k R on fine basis; R selects suffix zero.
    let a=j<e?j:-1,bb=j%q===0&&j<e?j:-1;
    if(a!==bb){seen.add(a);counts[a%2]++}
    defects++;
   }
   ck(seen.size===e-e/q,"minimum defect");
   ck(counts[0]===counts[1]&&counts[0]===(e-e/q)/2,"parity balance");
   if(E<=486){
    for(let t=0;t<12;t++){
     let a=Array.from({length:E},()=>rand(3)),b=Array.from({length:E},()=>rand(3)),res=zero(E);
     for(let r=0;r<q;r++)reopen(a,q,r).forEach((x,j)=>res[q*j+r]=x);
     ck(eq(res,a),"coefficient decoder");
     ck(eq(reopen(sign(a),q),sign(reopen(a,q))),"inversion retraction");
     ck(eq(F(sign(a),q),sign(F(a,q))),"Frobenius parity");
     ck(eq(F(mul(a,b),q),mul(F(a,q),F(b,q))),"ring Frobenius");
     let c=zero(E);
     for(let r=0;r<q;r++)for(let s=0;s<q;s++){
      let p=mul(reopen(a,q,r),reopen(b,q,s)),shift=Math.floor((r+s)/q),r0=(r+s)%q;
      for(let j=0;j+shift<e;j++)c[q*(j+shift)+r0]=mod(c[q*(j+shift)+r0]+p[j]);
     }
     ck(eq(c,mul(a,b)),"residual convolution with carry");products++;
    }
   }
  }
  // actual w=(z-z^-1)/2 in truncated t algebra, inversion action on w.
  if(e<=162){
   let z=add(basis(e,0),basis(e,1)),zi=Array.from({length:e},(_,j)=>mod(j%2?-1:1)),w=scale(add(z,scale(zi,-1)),2);
   ck(eq(mul(z,zi),basis(e,0)),"unit inverse");
   let tinv=add(zi,scale(basis(e,0),-1));
   function subst(a,t){let v=zero(e),p=basis(e,0);for(let x of a){v=add(v,scale(p,x));p=mul(p,t)}return v}
   ck(eq(subst(w,tinv),scale(w,-1)),"actual inversion sign");
   let p=basis(e,0);for(let j=0;j<e;j++){ck(p[j]===1&&p.slice(0,j).every(x=>!x),"triangular coordinate");ck(eq(subst(p,tinv),scale(p,j%2?-1:1)),"actual parity");p=mul(p,w);parity++}
   if(m>1){let e0=e/3,z0=add(basis(e0,0),basis(e0,1)),zi0=Array.from({length:e0},(_,j)=>mod(j%2?-1:1));let w0=scale(add(z0,scale(zi0,-1)),2);ck(eq(embed(w0,3),F(w,3)),"actual odd inclusion")}
  }
 }
 return {checks,addresses,products,parity,defects}
}
console.log(JSON.stringify(campaign(),null,2));
