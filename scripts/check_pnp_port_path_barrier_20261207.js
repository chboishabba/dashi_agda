// DASHI/Johl Brown agent-assisted audit; classical existential CNF splitting.
// Run: node scripts/check_pnp_port_path_barrier_20261207.js
function portPathCampaign(K) {
 const ck=(b,msg)=>{if(!b)throw Error(msg||"path projection")};
 const bit=v=>1n<<BigInt(v-1);
 const truth=(x,l)=>Boolean(x&bit(Math.abs(l)))===(l>0);
 // For distinct-variable 3-CNF, all source variables are ports.
 // Two disjoint ternary leaves per port force original greedy selection.
 function encode(n,F){
  let N=n,G=[],paths=[],leaves=[];
  for(let p=1;p<=n;p++)for(let i=0;i<2;i++){let u=++N,v=++N;G.push([p,u,v]);leaves.push([u,v]);}
  for(let [a,b,c] of F){let u=++N,v=++N;G.push([a,u],[b,-u,v],[c,-v]);paths.push({a,b,c,u,v});}
  return {n:N,G,paths,leaves};
 }
 function lift(E,x){
  let y=x;
  for(let [u] of E.leaves)y|=bit(u);
  for(let {a,b,u,v} of E.paths){if(!truth(x,a))y|=bit(u);if(!truth(x,a)&&!truth(x,b))y|=bit(v);}
  return y;
 }
 let patterns=0,localAssignments=0,formulas=0,pins=0,positive=0,negative=0,actualStrong=0,actualRefusals=0;
 for(let a of [false,true])for(let b of [false,true])for(let c of [false,true]){
  let exists=false;
  for(let u of [false,true])for(let v of [false,true]){
   let valid=(a||u)&&(b||!u||v)&&(c||!v);
   if(valid)ck(a||b||c,"reverse path");
   exists||=valid;localAssignments++;
  }
  ck(exists===(a||b||c));let u=!a,v=!a&&!b;
  ck(((a||u)&&(b||!u||v)&&(c||!v))===(a||b||c));patterns++;
 }
 let blockers=Array.from({length:8},(_,i)=>[1,2,3].map((v,j)=>(i>>j&1)?-v:v));
 for(let f=0;f<256;f++){
  let F=blockers.filter((_,i)=>f>>i&1),E=encode(3,F),sat=false;
  for(let x=0n;x<8n;x++){
   let expected=K.valid(F,x),y=lift(E,x);
   ck(K.valid(E.G,y)===expected,"whole lift");pins++;sat||=expected;
  }
  let z=K.strongBinaryAcquire(E.n,E.G,10000000);
  ck(z.stats.width===3&&(z.status==="WITNESS")===sat,"actual greedy port set width and solve");
  if(sat){positive++;let y=BigInt(z.witness);ck(K.valid(F,y&7n)&&K.valid(E.G,y),"actual source recovery");}
  else {negative++;ck(z.stats.exhausted);}
  actualStrong++;
  let w=K.componentPortBinaryAcquire(E.n,E.G,10000000,true);
  if(F.length){ck(w.status==="UNKNOWN"&&w.stats.reason==="non-binary-port-relation","actual closure refuses exact OR relation");actualRefusals++;}
  else ck(w.status==="WITNESS");
  formulas++;
 }
 return {status:"PASS",patterns,localAssignments,formulas,pins,positive,negative,actualStrong,actualRefusals,scope:"all 256 distinct-variable three-coordinate CNFs; original greedy and closure receivers; no asymptotic timing claim"};
}
if(typeof module!=="undefined"){module.exports=portPathCampaign;if(require.main===module)console.log(JSON.stringify(portPathCampaign(require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));}
