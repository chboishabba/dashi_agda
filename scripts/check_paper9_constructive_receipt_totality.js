// Finite diagnostic of the original pinned Bishop pos* gap -> window
// avoidance -> padded receipt construction. Uses the exact same
// Chudnovsky sourceWindow callback as the existing carry diagnostics.
// Finite L only; no all-rational apartness or kernel receipt claimed.
function auditTotality(run){
 const A=(p,m)=>{if(!p)throw Error(m)};
 let boundaryWitnesses=0,avoidances=0,paddedAvoidances=0,windows=0,rows=[];
 const result=run(null,native=>{
   const first=native(0);A(first.u<4n*first.v,"native upper zero below four");
   function mid(z){return [z.a*z.v+z.u*z.d,2n*z.d*z.v]}
   function checkWidth(k,z){A((z.u*z.d-z.a*z.v)*(1n<<BigInt(k))<=z.d*z.v,"original width");windows++}
   for(let L=0;L<=3;L++){
     let B=10n**BigInt(L),bound=4n*B,n=1,stage=0,z=null,m=null,den=null,failed=0;
     for(;;){
       stage=2*n;z=native(stage);[m,den]=mid(z);checkWidth(stage,z);
       // Nearest integer boundaries on either side suffice for the
       // diagnostic search; still check each boundary explicitly below.
       let p=m*B/den,down=m*B-p*den,up=(p+1n)*den-m*B;
       if(down*BigInt(n)>B*den&&up*BigInt(n)>B*den)break;
       n*=2;failed++;A(n<=16384,"finite diagnostic search cap");
     }
     let late=stage+L,w=native(late);checkWidth(late,w);
     A(z.a*w.d<=w.a*z.d&&w.u*z.v<=z.u*w.v,"original nesting");
     for(let p=0n;p<=bound;p++){
       let gap=m*B-p*den,positive=gap>0n;
       A((positive?gap:-gap)*BigInt(n)>B*den,"actual pos* gap");boundaryWitnesses++;
       A(positive?p*z.d<z.a*B:z.u*B<p*z.v,"gap to strict window");avoidances++;
       A(positive?p*w.d<w.a*B:w.u*B<p*w.v,"later separation");paddedAvoidances++;
     }
     let P=w.a*B/w.d;A(P+1n<=bound&&w.a*B<(P+1n)*w.d,"actual floor successor");
     A(w.u*B<(P+1n)*w.v&&w.bits>=L,"padded deep receipt");
     rows.push({L,n,stage,late,failed,prefix:P.toString(),rootBits:w.bits});
   }
 });
 return {boundaryWitnesses,avoidances,paddedAvoidances,windows,rows,sourceCarry:result.carries,normalityProved:false,allDepthApartnessProved:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=auditTotality;
if(typeof console!=="undefined"&&typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(auditTotality(require("./check_paper9_decimal_source_carry.js"))));
