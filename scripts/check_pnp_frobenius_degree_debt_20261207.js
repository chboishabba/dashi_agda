// Johl Brown / DASHI. Strict unreduced PC3 rules: open-goat/pequalnp-proofs 4db4bf95. Explicit Frobenius axiom debt for each reduced coordinate multiplication.
function frobeniusDebt(){
 const ck=(p,m)=>{if(!p)throw Error(m)};
 const mod=x=>((x%3)+3)%3, key=e=>e.join(","), ex=k=>k.split(",").map(Number);
 const degree=p=>Math.max(0,...[...p.keys()].map(k=>ex(k).reduce((a,b)=>a+b,0)));
 const add=(p,q,c=1)=>{let r=new Map(p);for(let [k,v] of q){let a=mod((r.get(k)||0)+c*v);if(a)r.set(k,a);else r.delete(k)}return r};
 const mul=(p,e)=>new Map([...p].map(([k,c])=>[key(ex(k).map((v,i)=>v+e[i])),c]));
 const mono=(e,c=1)=>new Map(c?[[key(e),mod(c)]]:[]);
 const eq=(p,q)=>p.size===q.size&&[...p].every(([k,c])=>q.get(k)===c);
 const ax=(n,i)=>{let e=Array(n).fill(0);e[i]=3;let f=e.slice();f[i]=1;return add(mono(e),mono(f),-1)};
 function reducedStep(p,n,i,B){
  ck([...p].every(([k,c])=>ex(k).length===n&&ex(k).every(v=>v>=0&&v<=2)&&[1,2].includes(c))&&degree(p)<=B,"canonical source");
  let e=Array(n).fill(0);e[i]=1;let raw=mul(p,e),q=new Map(raw),debt=[];
  // Each original exponent <=2, so only the multiplied coordinate can hit 3.
  for(let [k,c] of raw){let a=ex(k);if(a[i]===3){let h=a.slice();h[i]=0;debt.push({i,exponents:h,c});q=add(q,mul(ax(n,i),h),-c)}}
  // Independent replay of ordinary calculus rows, including construction of x^h g_i.
  let v=new Map(raw),peak=degree(v),mulRows=1;
  for(let {i,exponents:h,c} of debt){let g=ax(n,i);peak=Math.max(peak,degree(g));
   for(let j=0;j<n;j++)for(let k=0;k<h[j];k++){let d=Array(n).fill(0);d[j]=1;g=mul(g,d);peak=Math.max(peak,degree(g));mulRows++;}
   v=add(v,g,-c);peak=Math.max(peak,degree(v));
  }
  ck(eq(v,q)&&peak<=B+1,"strict replay degree");
  ck([...q.keys()].every(k=>ex(k).every(v=>v<=2)),"normal form");
  return {q,debt,peak,mulRows};
 }
 function evalP(p,x){let v=0;for(let [k,c] of p){let e=ex(k);for(let i=0;i<x.length;i++)for(let j=0;j<e[i];j++)c=mod(c*x[i]);v=mod(v+c)}return v}
 function campaign(){
  let seed=36996,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  let steps=0,terms=0,points=0,rows=0,tight=0;
  for(let n=1;n<=6;n++)for(let t=0;t<90;t++){let p=new Map();for(let z=0;z<24;z++)p=add(p,mono(Array.from({length:n},()=>rnd(3)),rnd(3)));
   let B=degree(p);for(let i=0;i<n;i++){let r=reducedStep(p,n,i,B);steps++;terms+=r.debt.length;rows+=r.mulRows;tight+=Number(r.peak===B+1);
    for(let k=0;k<3**n;k++){let a=k,x=Array.from({length:n},()=>{let b=a%3;a=Math.floor(a/3);return b});ck(evalP(r.q,x)===mod(x[i]*evalP(p,x)),"pointwise quotient parity");points++}
   }
  }
  let p=add(mono([2]),mono([0])),q=reducedStep(p,1,0,2);ck(q.peak===3&&eq(q.q,mono([1],2)),"sharp +1");
  // F9 = F3[t]/(t²+1): t³=-t, so F3 field relation cannot be applied to extension elements.
  const m=(a,b)=>[mod(a[0]*b[0]-a[1]*b[1]),mod(a[0]*b[1]+a[1]*b[0])];
  let f9=0,fixed=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++){let x=[a,b],c=m(m(x,x),x);ck(c[0]===a&&c[1]===mod(-b),"F9 Frobenius");if(c[0]===a&&c[1]===b)fixed++;f9++}
  ck(fixed===3,"fixed field");
  return {steps,terms,points,rows,tight,f9,fixed,status:"PASS"};
 }
 return {reducedStep,campaign};
}
if(typeof module!=="undefined"){module.exports=frobeniusDebt();if(require.main===module)console.log(JSON.stringify(module.exports.campaign(),null,2));}
