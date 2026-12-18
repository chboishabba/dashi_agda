'use strict';
// Exact original palette source and independently checked anchored LRUP.
function campaign(P,M,A){
 const ck=(x,m)=>{if(!x)throw Error(m)},caps={renamableHorn:true,anchorProof:true,work:3e7,cells:5e6};
 const canon=x=>{let v=[];return x.map(a=>{let i=v.indexOf(a);if(i<0){i=v.length;v.push(a)}return i})};
 function embed(n,T){const F=Array.from({length:n+1},(_,i)=>({scope:[0,i+1],allow:[[0,1]]}));for(const t of T)F.push({scope:[0,1,...t.vars.map(i=>i+1)],allow:t.rows.map(x=>canon([0,1,...t.vars.map((_,j)=>1+(x>>j&1))]))});return {n:n+2,F}}
 const C={cases:0,witness:0,empty:0,unknown:0,earlyEmpty:0,proofs:0,firstStage:0,secondStage:0,steps:0,words:0,malformed:0};
 function test(n,F,yes){const p=P.paletteAcquire(n,F,caps,M,{});C.cases++;
  if(p.status==='WITNESS'){ck(yes,'invalid witness');C.witness++;return}
  if(p.status==='UNKNOWN'){C.unknown++;return}
  ck(!yes,'invalid contradiction');C.empty++;
  if(!p.anchorProof){C.earlyEmpty++;return}
  const v=c=>A.verify(n,F,c,P.compilePalette,M,new M.Work(3e7),()=>{});
  const a=p.anchorProof;ck(v(a),'independent anchored replay');C.proofs++;C.steps+=a.steps.length;C.words+=a.L;C[a.second.length?'secondStage':'firstStage']++;
  let b=JSON.parse(JSON.stringify(a));b.steps.at(-1).hints=[99999999];ck(!v(b),'bad hint accepted');C.malformed++;
  b=JSON.parse(JSON.stringify(a));b.steps.pop();ck(!v(b),'missing empty accepted');C.malformed++;
  b=JSON.parse(JSON.stringify(a));b.first.push(b.first[0]);ck(!v(b),'duplicate first pin accepted');C.malformed++;
  if(a.second.length){b=JSON.parse(JSON.stringify(a));b.second.push(b.second[0]);ck(!v(b),'duplicate second pin accepted');C.malformed++}
 }
 function table(n,T){const z=embed(n,T);let yes=false;for(let x=0;x<2**n;x++)if(T.every(t=>t.rows.includes(t.vars.reduce((a,v,j)=>a|((x>>(v-1)&1)<<j),0))))yes=true;test(z.n,z.F,yes)}
 for(let mask=0;mask<256;mask++)table(3,[{vars:[1,2,3],rows:Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1)}]);
 let seed=36924;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let t=0;t<160;t++){let n=3+rnd(3),T=[];for(let j=0;j<1+rnd(6);j++){let v=[];while(v.length<3){let a=1+rnd(n);if(!v.includes(a))v.push(a)}const m=rnd(256);T.push({vars:v,rows:Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1)})}table(n,T)}
 table(3,[{vars:[1,2,3],rows:[0,1,2,7]},{vars:[1],rows:[1]},{vars:[2],rows:[1]},{vars:[3],rows:[0]}]);
 // Original graph factors; first anchored GAC may fail before any second pin.
 test(2,[{scope:[0,1],allow:[[0,0]]},{scope:[0,1],allow:[[0,1]]}],false);
 // One shared anchor, two independently live components; false extra pin cannot be used.
 const F=[{scope:[0,1],allow:[[0,1]]},{scope:[0,2],allow:[[0,1]]},{scope:[0,3],allow:[[0,1]]},{scope:[0,4],allow:[[0,1]]},{scope:[1,2],allow:[[0,1]]},{scope:[3,4],allow:[[0,1]]}];
 test(5,F,true);
 ck(!A.verify(5,F,{first:[0],second:[1,2,3],steps:[]},P.compilePalette,M,new M.Work(1e6),()=>{}),'invalid second pins');
 ck(P.paletteAcquire(5,F,{...caps,work:0},M,{}).status==='UNKNOWN','budget');
 return C
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_palette_language_20261208.js'),require('./check_pnp_mixed_source_certificate_20261129.js'),require('./pnp_palette_anchor_proof_20261208.js'))));
