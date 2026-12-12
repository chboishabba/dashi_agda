// Parametric guard geometry for the existing PNP §§84–85 ordered word.
// Classical orthant unions, integer affine inequalities; Conway/Guy and DASHI.
// Reference adapter, not native signed-IR runtime or general SAT solver.
function campaign(K,A){
 const need=(b,m)=>{if(!b)throw Error(m||"check")};
 const min=(a,b)=>a===null?b:b===null?a:a<b?a:b;
 const max=(a,b)=>a>b?a:b;
 const floor=(a,b)=>{need(b>0n);return a/b-(a<0n&&a%b!==0n?1n:0n)};
 const ceil=(a,b)=>-floor(-a,b);
 const P15=[2,3,5,7,11,13,17,19,23,29,31,41,47,59,71];
 const make=rs=>({rules:rs.map(([a,b])=>{
  function factor(n){let out=[];for(let i=0;i<15;i++)while(n%P15[i]===0){out.push(i);n/=P15[i]}need(n===1);return out}
  return {num:factor(a),den:factor(b)};
 })});
 const seed=n=>Array.from({length:15},(_,i)=>K.encode(BigInt(i===0?n:0)));
 // All guards at all offsets are translated into the same repeat-base chart.
 // Selected orthants intersect by coordinatewise max; earlier orthants union.
 function compile(P,w,W){
  need(w.length>0);
  let D=Array(15).fill(0n),L=D.slice(),boxes=[],original=[];
  for(let id of w){
   let r=P.rules[id];need(r);
   let selected=Array(15).fill(null);for(let j of r.den){L[j]=max(L[j],1n-D[j]);selected[j]=1n-D[j];W.build++}
   original.push({selected:true,b:selected});
   for(let h=0;h<id;h++){
    let b=Array(15).fill(null);
    for(let j of P.rules[h].den){b[j]=1n-D[j];W.build++}
    boxes.push(b);original.push({selected:false,b:b.slice()});
   }
   for(let j of r.den)D[j]--;
   for(let j of r.num)D[j]++;
  }
  const raw=boxes.length;
  // Restrict to selected region first. Store only genuinely additional
  // thresholds. The empty box excludes the entire selected region.
  const ant=[],unique=new Set();
  const dominates=(a,b)=>{
   for(let [j,x] of a){W.dom++;if(b.dense[j]===null||x>b.dense[j])return false}
   return true;
  };
  for(let b of boxes){
   let sparse=[];for(let j=0;j<15;j++)if(b[j]!==null){W.build++;if(b[j]>L[j])sparse.push([j,b[j]]);else b[j]=null;}
   let key=sparse.map(([j,x])=>j+':'+x).join(',');W.key+=sparse.length+1;
   if(unique.has(key))continue;unique.add(key);sparse.dense=b;b=sparse;
   if(ant.some(a=>dominates(a,b)))continue;
   for(let j=ant.length-1;j>=0;j--)if(dominates(b,ant[j]))ant.splice(j,1);
   ant.push(b);
  }
  return {D,L,boxes:ant.map(x=>x.dense),raw,w:w.slice(),original};
 }
 // Valid repeat-start region: x>=L, outside union of forbidden orthants.
 function interval(e,D,b,W){
  let lo=0n,hi=null;
  for(let j=0;j<15;j++)if(b[j]!==null){
   W.threshold++;let x=e[j],v=D[j],t=b[j];
   if(v===0n){if(x<t)return null}
   else if(v>0n)lo=max(lo,ceil(t-x,v));
   else hi=min(hi,floor(x-t,-v));
  }
  return hi!==null&&lo>hi?null:{lo,hi};
 }
 function count(C,s,W){
  let e=s.map(K.value),I=interval(e,C.D,C.L.map((x,j)=>x===0n&&C.D[j]>=0n?null:x),W);
  if(!I||I.lo>0n)return 0n;
  let bound=I.hi===null?null:I.hi+1n;
  for(let b of C.boxes){
   let j=interval(e,C.D,b,W);if(j)bound=min(bound,j.lo);
   if(bound===0n)break;
  }
  return bound;
 }
 function rawCount(C,s,W){
  let e=s.map(K.value),bound=null;
  for(let {selected,b} of C.original){let z=interval(e,C.D,b,W);
   if(selected){if(!z||z.lo>0n)return 0n;bound=min(bound,z.hi===null?null:z.hi+1n)}
   else if(z)bound=min(bound,z.lo);
   if(bound===0n)return bound;
  }return bound;
 }
 function work(){return {build:0,dom:0,threshold:0,key:0}}
 const G=make([[17,91],[78,85],[19,51],[23,38],[29,33],[77,29],[95,23],[77,19],[1,17],[11,13],[13,11],[15,14],[15,2],[55,1]]);
 // Acquire real candidate words using the original literal scanner.
 let s=seed(1),seen=new Map(),word=[],groups=new Map(),acq=new K.Meter(200000000);
 for(let t=0;t<20000;t++){
  let z=K.micro(G,s,acq);need(z.state);let i=z.rule;
  if(seen.has(i)){
   let w=word.slice(seen.get(i)),key=w.join(",");
   if(w.length<=64){
    if(!groups.has(key))groups.set(key,{w,states:[]});
    groups.get(key).states.push(s);
   }
  }
  seen.set(i,word.length);word.push(i);s=z.state;
 }
 let W=work(),RW=work(),queries=0,raw=0,retained=0,oldWork=0,oldInterval=0,valid=0,huge=0,negative=0;
 const compare=(P,C,s)=>{
  let B=new K.Meter(200000000),E=A.envelope(P,s,C.w,B),n=count(C,s,W);
  need(n===E.count&&rawCount(C,s,RW)===n,"maximal interval");oldWork+=B.work;oldInterval+=B.parts.interval??0;queries++;
  if(n===0n){negative++;return}
  let z=A.verifyCycle(P,s,C.w,n,B);need(z.ok,"independent verifier");valid++;
  if(n!==null){
   let end=A.end(P,s,E,n,B),q=end;
   // The first rejected repeat must disagree at some original ordinal.
   let different=false;
   for(let i of C.w){let a=K.micro(P,q,B);if(!a.state||a.rule!==i){different=true;break}q=a.state}
   need(different,"maximal boundary");
  }
 };
 for(let {w,states} of groups.values()){
  let C=compile(G,w,W);raw+=C.raw;retained+=C.boxes.length;
  for(let s of states)compare(G,C,s);
 }
 // Changing blockers: an earlier conjunction enables after the first repeat.
 // First/last-only checking is unsound in general; test a separate interior case below.
 const R={rules:[{den:[0,1,2],num:[4]},{den:[2],num:[0,3]},{den:[3],num:[1,2]}]};
 let C=compile(R,[1,2],W),u=seed(0);u[2]=[1];compare(R,C,u);need(count(C,u,W)===1n);
 // Earlier rule needs both increasing lane 0 and decreasing lane 1.
 // Enabled at repeat 1 only: endpoints 0 and 2 both block it.
 const V={rules:[{den:[0,1,2],num:[4]},{den:[1,2],num:[0,3]},{den:[3],num:[2]}]};
 let v=seed(0);v[1]=K.encode(2n);v[2]=[1];let Cv=compile(V,[1,2],W);compare(V,Cv,v);need(count(Cv,v,W)===1n);
 let bad=A.verifyCycle(V,v,[1,2],2n,new K.Meter(100000));need(!bad.ok);
 // A fixed two-rule countdown relation, shared across very different seeds.
 // Use the actual compiler table and actual first two selected ordinals.
 let B=new K.Meter(100000000),P=K.compileFractions([["d",0,0]],B);
 let start=K.seed(P,0,5n,0n);while(start.length<15)start.push([]);
 let a=K.micro(P,start,B),b=K.micro(P,a.state,B);
 C=compile(P,[a.rule,b.rule],W);
 for(let n of [0n,1n,2n,7n,3n**16n,3n**64n,3n**256n,3n**1024n]){
  let x=K.seed(P,0,n,0n);while(x.length<15)x.push([]);
  compare(P,C,x);need(count(C,x,W)===n);if(n>1000n)huge++;
 }
 // Random signed unit word fixtures on the numeric (nonnegative) carrier.
 // No claim that random labels are rich signed source operations.
 let rng=369,rand=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>8)%n};
 for(let k=0;k<256;k++){
  let w=Array.from({length:1+rand(8)},()=>rand(G.rules.length)),C=compile(G,w,W);
  for(let i=0;i<8;i++)compare(G,C,Array.from({length:15},()=>K.encode(BigInt(rand(10)))));
 }
 return {status:"PASS",sourceTransitions:20000,sourceWords:groups.size,sourceQueries:[...groups.values()].reduce((a,g)=>a+g.states.length,0),rawBoxes:raw,retainedBoxes:retained,queries,valid,negative,huge,work:W,rawThresholdChecks:RW.threshold,originalEnvelopeMeter:oldWork,originalIntervalMeter:oldInterval,sourceAcquisitionMeter:acq.work};
}
module.exports=campaign;
if(require.main===module){const K=require("./check_pnp_native_clock_fractran_20261201.js")();console.log(JSON.stringify(campaign(K,require("./check_pnp_section85_periodic_clock_20261201.js")(K)),null,2))}
