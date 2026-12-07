// Johl Brown / DASHI; classical definitional CNF extension.
function functionalPortCampaign(K) {
 const ck=(p,m)=>{if(!p)throw Error(m)};
 const bit=v=>1n<<BigInt(v-1), tr=(x,l)=>Boolean(x&bit(Math.abs(l)))===(l>0);
 function encode(n,F){
  let N=n,G=[],pads=[],copies=[];
  for(let p=1;p<=n;p++){let r=++N,s=++N;pads.push([r,s]);G.push([p,r,s],[r],[-s]);}
  for(let [a,b,c] of F){let u=++N;copies.push([a,u]);G.push([a,u],[-a,-u],[b,c,-u]);}
  return {N,G,pads,copies};
 }
 function lift(E,x){let y=x;for(let [r] of E.pads)y|=bit(r);for(let [a,u] of E.copies)if(!tr(x,a))y|=bit(u);return y;}
 let local=0,patterns=0,formulas=0,pins=0,actual=0,refusals=0,negative=0,positive=0,fourier=0;
 for(let a of [false,true])for(let b of [false,true])for(let c of [false,true]){
  let count=0;
  for(let u of [false,true]){let g=(a||u)&&(!a||!u)&&(b||c||!u);ck(g===((a||b||c)&&u===!a),"unique extension");count+=Number(g);local++;}
  ck(count===Number(a||b||c),"local count");patterns++;
 }
 const clauses=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
 for(let f=0;f<256;f++){
  const F=clauses.filter((_,i)=>f>>i&1),E=encode(3,F);
  let sat=false;
  for(let x=0n;x<8n;x++){
   let y=lift(E,x),ok=K.valid(F,x);ck(K.valid(E.G,y)===ok,"exact source lift");
   if(ok)for(let j=4;j<=E.N;j++)ck(!K.valid(E.G,y^bit(j)),"forced private coordinate");
   sat||=ok;pins++;
   // Walsh character pullback: a private copy is a signed source character.
   for(let [a,u] of E.copies){ck(tr(y,u)===!tr(x,a),"signed character pullback");fourier++;}
  }
  let z=K.strongBinaryAcquire(E.N,E.G,10000000);ck(z.stats.width===3&&(z.status==="WITNESS")===sat,"actual greedy receiver");
  if(sat){let y=BigInt(z.witness);ck(K.valid(F,y&7n)&&lift(E,y&7n)===y,"actual unique reopening");positive++;}
  else{ck(z.stats.exhausted,"actual negative exhaustion");negative++;}
  actual++;
  let w=K.componentPortBinaryAcquire(E.N,E.G,10000000,true);
  if(F.length){ck(w.status==="UNKNOWN"&&w.stats.reason==="non-binary-port-relation","nonbinary refusal");refusals++;}
  else ck(w.status==="WITNESS"&&lift(E,BigInt(w.witness)&7n)===BigInt(w.witness),"padding control");
  formulas++;
 }
 // Scaling control: all private coordinates forced; no source constraint.
 let scale=[];
 for(let n of [8,16,32,64]){let E=encode(n,[]),z=K.componentPortBinaryAcquire(E.N,E.G,10000000,true);ck(z.status==="WITNESS"&&z.stats.width===n&&z.stats.components===n,"padding scaling");scale.push({n,work:z.work});}

 // Algorithm-specific exponential enumeration control, despite trivially
 // factored original solution and deterministic private fibre.
 let enumeration=[];
 for(let n of [3,6,9,12]){
  let F=[];
  for(let p=1;p<=n;p+=3)for(let k=0;k<7;k++)
    F.push([p,p+1,p+2].map((v,i)=>(k>>i&1)?-v:v));
  let E=encode(n,F),z=K.strongBinaryAcquire(E.N,E.G,1000000000);
  let x=(1n<<BigInt(n))-1n;
  ck(z.status==="WITNESS"&&z.stats.width===n&&z.stats.candidates===2**n,"exact final-key enumeration");
  ck(K.valid(F,x)&&lift(E,x)===BigInt(z.witness),"unique original factored witness");
  enumeration.push({n,candidates:z.stats.candidates,work:z.work});
 }
 return {status:"PASS",local,patterns,formulas,pins,actual,refusals,positive,negative,fourier,scale,enumeration,scope:"exact pinned original mixed-source JS module; finite controls, not a polynomial SAT or native kernel claim"};
}
if(typeof module!=="undefined"){module.exports=functionalPortCampaign;if(require.main===module)console.log(JSON.stringify(functionalPortCampaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));}
