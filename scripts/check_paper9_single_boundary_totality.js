// Actual sourceWindow callback from the existing carry diagnostic.
// Finite exact checks only; not an all-depth apartness or kernel proof.
function auditSingle(run){
 const A=(p,m)=>{if(!p)throw Error(m)};
 let direct=0,forced=[],widthChecks=0;
 run(null,native=>{
  for(let L=0;L<=64;L++){
   let B=10n**BigInt(L),z=native(5*L),p=z.a*B/z.d;
   A((z.u*z.d-z.a*z.v)*B<=z.d*z.v,"one cell width");
   A(z.u*B<(p+2n)*z.v,"strict two cell envelope");widthChecks++;
   if(z.u*B<(p+1n)*z.v)direct++;
   for(let k=Math.max(0,Math.floor(L*3.1)-8);k<=5*L;k++){
    let w=native(k),x=w.a*B/w.d;
    if((w.u*w.d-w.a*w.v)*B<=w.d*w.v&&w.u*B>=(x+1n)*w.v){
     let final=native(5*L+32),q=final.a*B/final.d;
     A(w.a*final.d<=final.a*w.d&&final.u*w.v<=w.u*final.v,"nesting");
     A(q===x||q===x+1n,"two candidate cells");
     A(final.u*B<(q+1n)*final.v,"strict admitted");
     forced.push({L,k,side:q===x?"lower":"upper"});break;
    }
   }
  }
 });
 return {direct,widthChecks,forced:forced.length,lower:forced.filter(x=>x.side==="lower").length,
 upper:forced.filter(x=>x.side==="upper").length,allDepthApartnessProved:false,normalityProved:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=auditSingle;
if(typeof console!=="undefined"&&typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(auditSingle(require("./check_paper9_decimal_source_carry.js"))));
