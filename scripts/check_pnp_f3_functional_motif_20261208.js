// Johl Brown / DASHI: functional Boolean-to-F3 affine motif compiler, with binary coordinate guards; original signed source and unique reopening.
function motifs(){
 const ck=(b,m)=>{if(!b)throw Error(m)},mod=x=>(x%3+3)%3;
 function compile(n,F,cap=1000000){
  ck(Number.isSafeInteger(n)&&n>=0&&Array.isArray(F)&&Number.isSafeInteger(cap)&&cap>=0,"source");
  let v=n,rows=[],gates=[],work=0;const stop={};const pay=k=>{if(k>cap-work)throw stop;work+=k};
  // Expression [constant, variable, coefficient]; variable -1 is constant.
  const falseLit=l=>l>0?[1,l-1,2]:[0,-l-1,1], variable=i=>[0,i,1];
  function equation(terms,target){
   pay(1+terms.length);let m=new Map(),t=target;
   for(let [c,[a,i,b]] of terms){t=mod(t-c*a);if(i>=0){let x=mod((m.get(i)||0)+c*b);if(x)m.set(i,x);else m.delete(i)}}
   rows.push({terms:[...m].sort((a,b)=>a[0]-b[0]),target:t});
  }
  function gate(a,b){
   pay(4);let z=v++,w=v++,s=v++;
   equation([[1,a],[1,b],[-1,variable(z)],[-2,variable(w)]],0);
   equation([[1,variable(z)],[1,variable(w)],[1,variable(s)]],1);
   gates.push({a,b,z,w,s});return variable(w)
  }
  try{
   pay(n+F.length+1);
   for(let C of F){ck(Array.isArray(C),"clause");pay(C.length+1);for(let l of C)ck(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n,"literal");
    let e=[1,-1,0];if(C.length){e=falseLit(C[0]);for(let l of C.slice(1))e=gate(e,falseLit(l))}
    equation([[1,e]],0);
   }
   return {status:"SYSTEM",n,variables:v,rows,gates,work}
  }catch(e){if(e!==stop)throw e;return {status:"UNKNOWN",work}}
 }
 const value=(e,x)=>mod(e[0]+(e[1]<0?0:e[2]*x[e[1]]));
 function lift(S,bits){
  ck(S.status==="SYSTEM"&&bits.length===S.n&&bits.every(b=>b===0||b===1),"original bits");
  let x=bits.slice();for(let g of S.gates){let a=value(g.a,x),b=value(g.b,x);x[g.z]=a^b;x[g.w]=a*b;x[g.s]=1-x[g.z]-x[g.w]}
  return x;
 }
 function accepts(S,x){return S.status==="SYSTEM"&&x.length===S.variables&&x.every(b=>b===0||b===1)&&S.rows.every(r=>mod(r.terms.reduce((s,[i,a])=>s+a*x[i],0))===r.target)}
 function dense(S,cap){
  ck(S.status==="SYSTEM"&&Number.isSafeInteger(cap)&&cap>=0,"dense");
  let reserve=BigInt(S.variables)*(BigInt(S.rows.length)+1n);if(reserve>BigInt(cap))return {status:"UNKNOWN"};
  return {status:"CHART",cols:Array.from({length:S.variables},(_,i)=>[...S.rows.map(r=>r.terms.find(([j])=>j===i)?.[1]??0),0]),target:S.rows.map(r=>r.target),cells:Number(reserve)}
 }
 function campaign(K){
  let local=0,localModels=0,formulas=0,pins=0,lifts=0,full=0,fullPoints=0,refusals=0;
  for(let k=0;k<32;k++){let [a,b,z,w,s]=Array.from({length:5},(_,i)=>k>>i&1);let h=mod(a+b-z-2*w)===0&&mod(z+w+s-1)===0;ck(h===(z===(a^b)&&w===a*b&&s===1-z-w),"local unique");local++;localModels+=Number(h)}
  function check(n,F,enumerate){
   let S=compile(n,F);ck(S.status==="SYSTEM","compile");let N=0;
   for(let k=0;k<2**n;k++){let b=Array.from({length:n},(_,i)=>k>>i&1),x=lift(S,b),yes=K.valid(F,BigInt(k));ck(accepts(S,x)===yes,"actual source parity");pins++;N+=Number(yes);lifts+=Number(yes)}
   if(enumerate&&S.variables<=18){let M=0;for(let k=0;k<2**S.variables;k++){let x=Array.from({length:S.variables},(_,i)=>k>>i&1);if(accepts(S,x)){M++;ck(x.every((a,i)=>a===lift(S,x.slice(0,n))[i]),"unique reopen")}fullPoints++}ck(N===M,"parsimonious");full++}
   formulas++;
  }
  let C=Array.from({length:8},(_,i)=>[1,2,3].map((a,j)=>(i>>j&1)?-a:a));for(let i=0;i<256;i++)check(3,C.filter((_,j)=>i>>j&1),false);
  let seed=369100,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
  for(let n=0;n<=4;n++)for(let i=0;i<32;i++)check(n,Array.from({length:rnd(4)},()=>Array.from({length:n?rnd(4):0},()=> (rnd(2)?1:-1)*(rnd(n)+1))),true);
  let S=compile(3,[[1,-2,3]]);ck(compile(3,[[1,-2,3]],0).status==="UNKNOWN","source cap");ck(dense(S,0).status==="UNKNOWN","matrix cap");refusals+=2;
  // Exact no-linear-quotient control on the entire three-coordinate motif.
  let support=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let w=0;w<3;w++){let z=mod(a+b-2*w),s=mod(1-z-w);if([a,b,w,z,s].every(x=>x<2))support.push([a,b,w])}
  ck(support.length===4,"27-carrier");let periods=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let w=0;w<3;w++)if(support.every(x=>support.some(y=>y.every((v,i)=>v===mod(x[i]+[a,b,w][i])))))periods++;
  ck(periods===1,"no nonzero period");
  return {local,localModels,formulas,pins,lifts,full,fullPoints,refusals,motif:{ambient:27,support:support.length,periods},status:"PASS"}
 }
 return {compile,lift,accepts,dense,campaign}
}
if(typeof module!=="undefined"){module.exports=motifs();if(require.main===module)console.log(JSON.stringify(module.exports.campaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));}
