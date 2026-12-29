// Section85 exact ordered path, source-clock and gain chart campaign.
function campaign(K,A){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stateEq=(a,b)=>eq(a,b);
 let rng=85369,rand=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>8)%n};
 let fixtures=0,cycleCount=0,points=0,edges=0,priority=0,skipped=0,halts=0,capChecks=0,independentChecks=0,discovery={halt:0,diverge:0,unknown:0},tamper=0;
 for(let k=0;k<600;k++){
  let n=1+rand(6),p=Array.from({length:n},()=>rand(3)===0?["i",rand(2)]:["d",rand(2),rand(n+1)]),B=new K.Meter(5000000),P=K.compileFractions(p,B);
  let s=K.seed(P,0,BigInt(rand(12)),BigInt(rand(12))),T=1+rand(70);
  let r=A.run(P,s,BigInt(T),new K.Meter(5000000)),z=K.fracRun(P,s,T,new K.Meter(5000000));
  ck(r.status===z.status&&r.time===BigInt(z.time)&&stateEq(r.state,z.state),"run");
  halts+=Number(r.status==="HALTED");fixtures++;
  let t=0;for(let L of r.trace){
   ck(BigInt(L.time)===BigInt(t),"time");
   if(L.kind==="halt")continue;
   if(L.kind==="literal"){ck(stateEq(L.start,z.trace[t].micro[0].changes.reduce((a,c)=>{a[c.lane]=c.before;return a},z.trace[t].micro[0].state.slice())));t++;continue}
   cycleCount++;let verified=A.verifyCycle(P,L.start,L.path,BigInt(L.repeat),new K.Meter(5000000));ck(verified.ok);independentChecks+=verified.checks;let E=A.envelope(P,L.start,L.path,new K.Meter(5000000)),reps=Number(L.repeat);skipped+=Number(L.span);priority+=E.guards.filter(x=>x.kind==="earlier").length;
   for(let i=0;i<reps;i++)for(let j=0;j<L.path.length;j++){
    let y=A.at(P,L.start,L.path,E,BigInt(i),j,new K.Meter(5000000)),u=K.micro(P,y,new K.Meter(5000000));
    ck(u.rule===L.path[j],"selected");
    let v=z.trace[t+i*L.path.length/2+Math.floor(j/2)].micro[j%2];ck(stateEq(u.state,v.state),"fine state");points++;edges++;
   }
   t+=Number(L.span);ck(stateEq(L.end,z.trace[t-1].micro[1].state),"end");
  }
  ck(t===z.time);let q=A.firstGain(P,s,new K.Meter(200000),0);if(q.status==="GAIN_RAY"){discovery.halt++;if(BigInt(q.m)<=BigInt(T))ck(A.haltBy(P,s,BigInt(q.m),new K.Meter(5000000)).result===true);if(r.status==="HALTED")ck(BigInt(q.m)===r.time)}else if(q.status==="EXCLUDED_RAY"){discovery.diverge++;let L=q.run.trace.at(-1),v=A.verifyCycle(P,L.start,L.path,null,new K.Meter(5000000));ck(v.ok&&r.status!=="HALTED");independentChecks+=v.checks}else discovery.unknown++;let u=A.run(P,s,BigInt(T),new K.Meter(0));ck(u.status==="UNKNOWN"&&u.time===0n&&stateEq(u.state,s));capChecks++;
 }
 // General exponent path whose earlier blocker changes: selected path
 // increments two lanes while an earlier guard requires both; exact
 // interval must notice first simultaneous enable, not one stale blocker.
 // One rule consumes lane2 and grows lane0,1,2 via disjoint numerator
 // impossible if overlapping. Use two-step stage cycle with control lanes.
 // Earlier rule requires lane0 and lane1; each starts zero, grows by one.
 let P={rules:[{den:[0,1,2],num:[4]},{den:[2],num:[0,3]},{den:[3],num:[1,2]}]};
 let s=[[],[],[1],[],[]],E=A.envelope(P,s,[1,2],new K.Meter(100000));
 ck(E.count===1n,"priority boundary");ck(A.verifyCycle(P,s,[1,2],1n,new K.Meter(100000)).ok);ck(!A.verifyCycle(P,s,[1,2],2n,new K.Meter(100000)).ok);tamper++;
 let y=A.end(P,s,E,1n,new K.Meter(100000));ck(K.micro(P,y,new K.Meter(100000)).rule===0);
 // Different earlier guards can have disjoint enabled intervals despite
 // individual lanes becoming nonzero; exact conjunction, not OR of tests.
 let Q={rules:[{den:[0,1,2],num:[4]},{den:[0,2],num:[3]},{den:[3],num:[1,2]}]};
 let e=[[1],[],[1],[],[]],F=A.envelope(Q,e,[1,2],new K.Meter(100000));ck(F.count===1n);ck(!A.verifyCycle(Q,e,[1,2],null,new K.Meter(100000)).ok);tamper++;
 // Source gain: only the original ordered family F_m=(x or x) plus
 // m tautologies is allowed to miss after a gate halts. All other one-var
 // sources have exact witnesses, and full pins always override.
 function valid(F,x){return F.every(c=>c.some(l=>x===Number(l>0)))}
 function family(m){return [[1,1],...Array.from({length:m},()=>[-1,1])]}
 function match(F){return F.length&&eq(F[0],[1,1])&&F.slice(1).every(c=>eq(c,[-1,1]))}
 function W(P,s,F){
  if(match(F)){let m=F.length-1,z=A.haltBy(P,s,BigInt(m),new K.Meter(5000000));ck(z.result!==null);return z.result?0:1}
  return [0,1].find(x=>valid(F,x))??0;
 }
 let gainChecks=0,original=0,delays=[];
 for(let a=0;a<=32;a++){
  let P=K.compileFractions([["d",0,0]],new K.Meter(100000)),s=K.seed(P,0,BigInt(a),0n),H=a+1;
  for(let m=0;m<=H+2;m++){let F=family(m),w=W(P,s,F),v=W(P,s,F.concat([[1]]));ck(valid(F,w)===(m<H)&&valid(F.concat([[1]]),v));gainChecks++;original+=F.length}
  for(let F of [[],[[]],[[1]],[[ -1]],[[1],[-1]],[[1,1],[1]]])ck(valid(F,W(P,s,F))===[0,1].some(x=>valid(F,x)));
 }
 for(let k of [16,64,256,1024]){
  let a=3n**BigInt(k),H=a+1n,P=K.compileFractions([["d",0,0]],new K.Meter(100000)),s=K.seed(P,0,a,0n);
  let found=A.firstGain(P,s,new K.Meter(100000000));ck(found.status==="GAIN_RAY"&&BigInt(found.m)===H&&found.parent===null,"no supplied horizon");let b=A.haltBy(P,s,H-1n,new K.Meter(100000000)),c=A.haltBy(P,s,H,new K.Meter(100000000));
  ck(b.result===false&&c.result===true&&c.run.time===H&&c.run.trace.length<=4,"large first gain");
  let L=c.run.trace.find(x=>x.kind==="cycle"),E=A.envelope(P,L.start,L.path,new K.Meter(100000000)),mid=BigInt(L.repeat)/2n;
  let Y=A.at(P,L.start,L.path,E,mid,1,new K.Meter(100000000));ck(K.value(Y[0])===a-2n-mid,"odd micro reopen");
  delays.push({k,H:String(H),macros:c.run.trace.length,work:c.run.work,cycleRepeats:L.repeat,midCounter:String(K.value(Y[0])),sourceLength:"RLE ONLY",discoveryWork:found.run.work,discoveryTrace:found.run.trace.length});
 }
 // A finite prefix of a growing/consuming loop is not a halt certificate.
 let P2=K.compileFractions([["i",0],["d",1,0]],new K.Meter(100000)),s2=K.seed(P2,0,0n,1n);
 // actual first step is inc; second consumes b and jumps; eventually halts.
 let z=A.haltBy(P2,s2,2n,new K.Meter(100000));ck(z.result===false);
 // True infinite control cycle: inc A; positive decrement A jumps to inc.
 let J=K.compileFractions([["i",0],["d",0,0]],new K.Meter(100000)),j=K.seed(J,0,0n,0n);
 let forever=A.firstGain(J,j,new K.Meter(1000000));ck(forever.status==="EXCLUDED_RAY"&&forever.run.trace.at(-1).kind==="infinite");let l=forever.run.trace.at(-1);ck(A.verifyCycle(J,l.start,l.path,null,new K.Meter(100000)).ok);
 // A finite growing source: inc A then dec B jumps backwards while
 // counter B is positive only finitely often. Cannot be promoted from
 // observed repeated control. Test finite guard escape.
 let last=A.firstGain(P2,s2,new K.Meter(1000000));ck(last.status==="GAIN_RAY"&&last.m==="4");
 let G=K.compileFractions([["i",0],["i",0],["d",0,0]],new K.Meter(100000)),g=K.seed(G,0,0n,0n),grow=A.firstGain(G,g,new K.Meter(1000000));
 ck(grow.status==="EXCLUDED_RAY");let gL=grow.run.trace.at(-1);ck(gL.delta[0]==="1"&&A.verifyCycle(G,gL.start,gL.path,null,new K.Meter(100000)).ok);
 let E2=A.envelope(G,gL.start,gL.path,new K.Meter(100000)),x=3n**256n,at=A.at(G,gL.start,gL.path,E2,x,0,new K.Meter(10000000));ck(K.value(at[0])===x+1n);
 return {status:"PASS",fixtures,cycleCount,points,edges,priority,skipped,halts,capChecks,gainChecks,original,delays,independentChecks,discovery,tamper,growingInfinite:{time:grow.run.time.toString(),delta:gL.delta,path:gL.path,checkedAt:"3^256 cycles"},infiniteCycle:{time:forever.run.time.toString(),path:l.path,delta:l.delta},finiteEscape:last.m};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module){let K=require("./check_pnp_native_clock_fractran_20261201.js")();console.log(JSON.stringify(campaign(K,require("./check_pnp_section85_periodic_clock_20261201.js")(K)),null,2));}}
