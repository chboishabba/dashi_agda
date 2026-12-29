"use strict";
// Johl Brown / DASHI, agent-assisted. Original row normal over Z/(2^k); unit pivot and valuation elimination, existing GF2/GF3 affine donor extended to nonfield carries.
function engine(){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 function verify(C,n,c){
  const {modulus:M,lambda:L}=c;ck(Number.isInteger(M)&&M>=2&&M<=256&&L.length===n&&L.every(x=>Number.isInteger(x)&&x>=0&&x<M),"modular charge scope");
  ck(L.reduce((a,b)=>(a+b)%M,0)!==0,"nonzero total charge");
  return C.flatMap((a,j)=>a.reduce((s,r)=>(s+L[r])%M,0)!==0?[j]:[]);
 }
 function acquire(C,n,pins,bank,opt={}){
  const T={work:0,pivots:0,evenPivots:0,eliminations:0,valuationScans:0,moduli:0},cap=opt.work??1000000,stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;},out=(status,e={})=>({status,T,...e});
  try{
   const P=new Set(pins.flatMap(j=>C[j])),V=[...new Set(pins.concat(bank.filter(j=>C[j].every(r=>!P.has(r)))))].sort((a,b)=>a-b);
   const post=Array.from({length:n},()=>[]);pay(n+3*V.length);for(let k=0;k<V.length;k++)for(const r of C[V[k]])post[r].push(k);
   for(const M of opt.moduli??[2,4,8]){
    ck(M>=2&&M<=256&&(M&(M-1))===0,"2-adic modulus");T.moduli++;
    const val=x=>x?(x&-x):M,mask=M-1,inv=x=>{for(let a=1;a<M;a+=2){pay();if((a*x&mask)===1)return a;}throw Error("unit inverse");};
    // Sparse coefficient rows, dense original row provenance.
    pay(n*n+n+3*V.length);const R=post.map((a,r)=>({a:new Map(a.map(j=>[j,1])),b:1,L:Uint8Array.from(range(n),i=>Number(i===r))}));
    function cert(row,mult){
     pay(n+3*C.length);const c={modulus:M,lambda:[...row.L].map(x=>x*mult&mask)},E=verify(C,n,c),live=new Set(V);ck(E.every(j=>!live.has(j)),"modular live charge");return out("REFUSED",{cert:c,demand:E});
    }
    const pivots=[];
    for(let k=0;k<R.length;k++){
     let i0=-1,j0=-1,d=M;
     for(let i=k;i<R.length;i++){
      const r=R[i];pay();if(!r.a.size){if(r.b)return cert(r,1);continue;}
      for(const [j,x] of r.a){pay();T.valuationScans++;const v=val(x);if(v<d){i0=i;j0=j;d=v;}if(d===1)break;}if(d===1)break;
     }
     if(i0<0)break;
     [R[i0],R[k]]=[R[k],R[i0]];const row=R[k],unit=inv(row.a.get(j0)/d);
     pay(row.a.size+n+1);for(const [j,x] of row.a)row.a.set(j,x*unit&mask);row.b=row.b*unit&mask;for(let r=0;r<n;r++)row.L[r]=row.L[r]*unit&mask;
     ck(row.a.get(j0)===d,"normalized pivot");
     if(row.b%d)return cert(row,M/d);
     T.pivots++;if(d>1)T.evenPivots++;pivots.push({row,j:j0,d});
     for(let i=k+1;i<R.length;i++){
      pay();const a=R[i],x=a.a.get(j0);if(!x)continue;ck(x%d===0,"least valuation");const q=x/d;T.eliminations++;pay(row.a.size+n+1);
      for(const [j,y] of row.a){const z=((a.a.get(j)||0)-q*y)&mask;if(z)a.a.set(j,z);else a.a.delete(j);}a.b=(a.b-q*row.b)&mask;for(let r=0;r<n;r++)a.L[r]=(a.L[r]-q*row.L[r])&mask;
     }
    }
    // Exact consistency of this linear congruence. Optional canonical
    // Boolean realization, admitted only by full original replay.
    const x=Array(V.length).fill(0);
    for(let i=pivots.length-1;i>=0;i--){const {row,j,d}=pivots[i];let b=row.b;for(const [q,a] of row.a)if(q!==j){pay();b=(b-a*x[q])&mask;}ck(b%d===0,"back substitution");x[j]=b/d;}
    pay(n+3*V.length);const counts=Array(n).fill(0);for(let j=0;j<V.length;j++)for(const r of C[V[j]])counts[r]+=x[j];ck(counts.every(a=>a%M===1),"modular section");
    if(x.every(a=>a<=1)&&counts.every(a=>a===1)){const W=V.filter((_,j)=>x[j]);if(pins.every(j=>W.includes(j)))return out("WITNESS",{W});}
   }
   return out("UNKNOWN",{consistent:true});
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"cap"});throw e;}
 }
 return {acquire,verify};
}
module.exports=engine();
