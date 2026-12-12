'use strict';
// Original palette/SCC import-level controls. JMD/DASHI integration;
// classical stabilizer symmetry, Horn and Boolean majority closure.
function campaign(P,M,H){
 const ck=(b,m)=>{if(!b)throw Error(m)},caps={work:3e7,cells:5e6,renamableHorn:true};
 const canon=a=>{const names=[];return a.map(v=>{let i=names.indexOf(v);if(i<0){i=names.length;names.push(v)}return i})};
 function embed(n,tables){const F=[];for(let i=1;i<=n+1;i++)F.push({scope:[0,i],allow:[[0,1]]});
  for(const {vars,rows} of tables){let A=[];for(const x of rows)A.push(canon([0,1,...vars.map((_,j)=>1+(x>>j&1))]));F.push({scope:[0,1,...vars.map(i=>i+1)],allow:A})}
  return {n:n+2,F}}
 const truth=(n,T,x)=>T.every(({vars,rows})=>rows.includes(vars.reduce((a,v,i)=>a|((x>>(v-1)&1)<<i),0)));
 const checkPalette=(F,x)=>F.every(f=>f.allow.some(a=>canon(a).join(',')===canon(f.scope.map(i=>x[i])).join(',')));
 let C={cases:0,assignmentPoints:0,oldUnknown:0,newUnknown:0,oldWitness:0,newWitness:0,oldEmpty:0,newEmpty:0,newHorn:0,productive:0,secondAnchors:0,selfDual:0,renamableSelfDual:0,nonbijunctiveSelfDual:0,fullColourPoints:0};
 function test(n,T,full=false){const z=embed(n,T);let yes=false;for(let x=0;x<2**n;x++){C.assignmentPoints++;if(truth(n,T,x))yes=true}
  if(full){let actual=false;for(let x=0;x<3**z.n;x++){const a=Array.from({length:z.n},(_,i)=>Math.floor(x/3**i)%3);C.fullColourPoints++;actual||=checkPalette(z.F,a)}ck(actual===yes,'embedding')}
  const a=P.paletteAcquire(z.n,z.F,{...caps,secondAnchor:false},M,{}),b=P.paletteAcquire(z.n,z.F,caps,M,{});
  for(const [key,r] of [['old',a],['new',b]]){if(r.status==='WITNESS'){ck(yes&&checkPalette(z.F,r.colour),'original witness');C[key+'Witness']++}else if(r.status==='EMPTY'){ck(!yes,'original contradiction');C[key+'Empty']++}else C[key+'Unknown']++}
  if(b.horn){ck(b.status==='WITNESS'&&b.horn.trace.length===0,'full support Horn least model');C.newHorn++}
  if(a.status==='UNKNOWN'&&b.status!=='UNKNOWN')C.productive++;C.secondAnchors+=b.secondAnchors;C.cases++;return [a,b]}
 for(let mask=0;mask<256;mask++)test(3,[{vars:[1,2,3],rows:Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1)}],true);
 let seed=36924;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let t=0;t<160;t++){let n=3+rnd(3),T=[];for(let j=0;j<1+rnd(6);j++){let v=[];while(v.length<3){let a=1+rnd(n);if(!v.includes(a))v.push(a)}const m=rnd(256);T.push({vars:v,rows:Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1)})}test(n,T)}
 for(let k=1;k<=4;k++){const size=2**k,half=size/2,all=size-1;for(let m=0;m<2**half;m++){
  const R=[];for(let i=0;i<half;i++)if(m>>i&1)R.push(i,all^i);
  let B=new M.Work(3e7),r=H.hornAcquire(k,[{vars:Array.from({length:k},(_,i)=>i+1),rows:R}],M,B,()=>{}),binary=M.portBinaryClosure(k,R,B)!==null;
  C.selfDual++;C.nonbijunctiveSelfDual+=Number(!binary);C.renamableSelfDual+=Number(r.status!=='UNKNOWN');ck(binary||r.status==='UNKNOWN','self-dual Horn obstruction')
 }}
 const T=[{vars:[1,2,3],rows:[0,1,2,7]}];let [a,b]=test(3,T,true);ck(a.status==='UNKNOWN'&&b.status==='WITNESS'&&b.horn,'AND acquisition');
 [a,b]=test(3,[...T,{vars:[1],rows:[1]},{vars:[2],rows:[1]},{vars:[3],rows:[0]}],true);ck(a.status==='UNKNOWN'&&b.status==='EMPTY','anchored contradiction');
 // One global first anchor but independent Boolean fibres with separate residual references.
 const F=[{scope:[0,1],allow:[[0,1]]},{scope:[0,2],allow:[[0,1]]},{scope:[0,3],allow:[[0,1]]},{scope:[0,4],allow:[[0,1]]},{scope:[1,2],allow:[[0,1]]},{scope:[3,4],allow:[[0,1]]}];
 const p=P.paletteAcquire(5,F,caps,M,{});ck(p.status==='WITNESS'&&p.secondAnchors===2&&checkPalette(F,p.colour),'separate residual components');
 ck(P.paletteAcquire(5,F,{...caps,work:0},M,{}).status==='UNKNOWN','budget refusal');return C
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_palette_language_20261208.js'),require('./check_pnp_mixed_source_certificate_20261129.js'),require('./pnp_renamable_horn_20261208.js'))));
