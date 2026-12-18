// Exact finite labeled score-jet algebra; not a Wilson continuum proof.
function checkJets(){
let checks=0;function ck(v){if(!v)throw Error("check "+checks);checks++}
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){let t=a%b;a=b;b=t;}return a||1n;};
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}if(!b)throw Error("zero");let d=gcd(a,b);return [a/d,b/d]};
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),abs=a=>Q(a[0]<0n?-a[0]:a[0],a[1]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
for(let n=1;n<=3;n++){
 const size=1<<n,Z=()=>Array.from({length:size},()=>Q(0)),con=x=>{const a=Z();a[0]=x;return a;};
 const plus=(a,b)=>a.map((x,i)=>add(x,b[i])),minus=(a,b)=>a.map((x,i)=>sub(x,b[i]));
 const times=(a,b)=>{const c=Z();for(let i=0;i<size;i++)for(let j=0;j<size;j++)if(!(i&j))c[i|j]=add(c[i|j],mul(a[i],b[j]));return c;};
 const inv=a=>{const b=Z();b[0]=div(Q(1),a[0]);for(let m=1;m<size;m++){let c=Q(0);for(let s=m;s;s=(s-1)&m)c=add(c,mul(a[s],b[m^s]));b[m]=neg(div(c,a[0]));}return b;};
 const quotient=(a,b)=>times(a,inv(b));
 for(let trial=0;trial<24;trial++){
  const rows=[];
  for(let t=0;t<2;t++)for(let x=0;x<4;x++)for(let y=0;y<4;y++){
   const f=(x&1)?1n:-1n,g=(y&1)?1n:-1n;
   const scores=Array.from({length:n},(_,i)=>BigInt(i%2?(y+i+trial)%3-1:(x+i+trial)%3-1));
   const base=BigInt(t+1)*BigInt(x+1)*BigInt(5-y),d=BigInt((x+y+t+trial)%3-1);
   rows.push({t,x,y,f,g,scores,base,d});
  }
  const calc=(pert,mask)=>{
   const groups=new Map();let all=Z(),F=Z(),G=Z();
   for(const row of rows){
    let w=Q(row.base*(100n+(pert?row.d:0n)));
    const a=Array.from({length:size},(_,m)=>{let z=w;for(let i=0;i<n;i++)if(m&(1<<i))z=mul(z,Q(row.scores[i]));return z;});
    const af=times(a,con(Q(row.f))),ag=times(a,con(Q(row.g)));
    all=plus(all,a);F=plus(F,af);G=plus(G,ag);
    const k=[row.t,mask&1?row.x>>1:0,mask&2?row.y>>1:0].join(",");
    const b=groups.get(k)||[Z(),Z(),Z()];groups.set(k,[plus(b[0],a),plus(b[1],af),plus(b[2],ag)]);
   }
   let c=Z();for(const [a,f,g] of groups.values()){
    const ai=inv(a);const identity=times(a,ai);ck(identity.every((x,i)=>eq(x,Q(i===0?1:0))));
    c=plus(c,times(times(f,g),ai));
   }
   const result=minus(quotient(c,all),times(quotient(F,all),quotient(G,all)));
   return result;
  };
  for(let mask=0;mask<4;mask++){
   const base=calc(false,mask),actual=calc(true,mask);
   ck(base.every(x=>eq(x,Q(0)))); // factorized conditional projections, all mixed jets zero
   // Perturbation likelihood lies between 99/101 and 101/99 after normalization.
   // A conservative analytic coefficient bound from the small complex polydisc.
   const cap=Q(100n*BigInt(8*n)**BigInt(n),99n);
   ck(actual.every(x=>le(abs(x),cap)));
  }
 }
}
return checks;
}
console.log('PASS: '+checkJets()+' exact assertions');
