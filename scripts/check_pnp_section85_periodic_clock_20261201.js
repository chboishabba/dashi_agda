// Section85: exact periodic ordered FRACTRAN paths with signed guard envelopes.
// Uses Section84 literal micro interpreter; arithmetic acceleration is a
// BigInt chart, not a native physical clock or an unrestricted termination oracle.
function kernel(K){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 const min=(a,b)=>a===null?b:b===null?a:a<b?a:b;
 const max=(a,b)=>a>b?a:b;
 const floor=(a,b)=>{ck(b>0n);let q=a/b;return a<0n&&a%b!==0n?q-1n:q};
 const ceil=(a,b)=>-floor(-a,b);
 const width=x=>BigInt(x<0n?-x:x).toString(2).length+1;
 const pack=a=>a.map(String);
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 function values(s,B){return s.map(w=>{B.pay("decode",1+w.length*w.length);return K.value(w)})}
 function words(s,B){return s.map(v=>{ck(v>=0n);let n=width(v);B.pay("encode",n*n);return K.encode(v)})}
 function envelope(P,start,path,B){
  let e=values(start,B),d=e.map(()=>0n),prefix=[],guards=[];
  ck(path.length>0);
  for(let i of path){let R=P.rules[i];ck(R,"rule id");B.pay("offset",1+R.den.length+R.num.length);prefix.push(d.slice());
   for(let j of R.den)d[j]--;for(let j of R.num)d[j]++;
  }
  let bound=null;
  // Interval in repeat number k>=0 on which a rule is enabled.
  // Each earlier rule is a conjunction: its entire enabled interval matters.
  function interval(R,u){
   let lo=0n,hi=null;
   for(let j of R.den){
    let x=e[j]+u[j],v=d[j];B.pay("interval",width(x)*width(v)+1);
    if(v===0n){if(x<1n)return null}
    else if(v>0n)lo=max(lo,ceil(1n-x,v));
    else hi=min(hi,floor(x-1n,-v));
   }
   return hi!==null&&lo>hi?null:{lo,hi};
  }
  for(let t=0;t<path.length;t++){
   let i=path[t],u=prefix[t];let z=interval(P.rules[i],u);
   if(!z||z.lo>0n)return {count:0n,delta:d,prefix,guards,reason:"selected initially blocked"};
   let limit=z.hi===null?null:z.hi+1n;bound=min(bound,limit);
   guards.push({offset:t,rule:i,kind:"selected",lo:String(z.lo),hi:z.hi===null?null:String(z.hi)});
   for(let j=0;j<i;j++){B.pay("priority");let z=interval(P.rules[j],u);
    if(z)bound=min(bound,z.lo);
    guards.push({offset:t,rule:j,kind:"earlier",lo:z?String(z.lo):null,hi:z&&z.hi!==null?String(z.hi):null,empty:!z});
   }
  }
  // All updates preserve nonnegative exponents by selected applicability.
  B.pay("receipt",1+guards.length+prefix.length*e.length);
  return {count:bound,delta:d,prefix,guards,reason:null};
 }
 function at(P,start,path,E,k,j,B){
  ck(k>=0n&&Number.isInteger(j)&&j>=0&&j<path.length);
  ck(E.count===null||k<E.count,"outside admitted cycles");
  let e=values(start,B),u=E.prefix[j];return words(e.map((v,i)=>{B.pay("jump",width(k)*width(E.delta[i])+width(v)+width(u[i]));return v+k*E.delta[i]+u[i]}),B);
 }
 function end(P,start,E,k,B){ck(k>=0n&&(E.count===null||k<=E.count));let e=values(start,B);return words(e.map((v,i)=>{B.pay("jump",width(k)*width(E.delta[i])+width(v));return v+k*E.delta[i]}),B)}
 // One actual source macro at a time until a control repeats, then discover
 // its literal micro-word. No merging by control alone: exact priority
 // intervals must certify each subsequent repeated word.
 function run(P,initial,T,B){
  ck(T===null||typeof T==="bigint"&&T>=0n);let s=initial,t=0n,trace=[],pending=null,halt=false,diverge=false,reason=null,seen=new Map(),history=[];
  try{while(T===null||t<T){
   let q=P.targets.find(q=>s[P.lane.get(q)].length);ck(q!==undefined);
   if(seen.has(q)){
    let j=seen.get(q),path=history.slice(j).flat();
    if(path.length){let E=envelope(P,s,path,B);
     if(T===null&&E.count===null){B.pay("trace",1+path.length+E.guards.length);trace.push({kind:"infinite",time:String(t),path,start:s,delta:pack(E.delta),guards:E.guards});diverge=true;break}
     let n=T===null?E.count:(T-t)/BigInt(path.length/2);
     if(E.count!==null)n=min(n,E.count);
     if(n>0n){
      let z=end(P,s,E,n,B),span=n*BigInt(path.length/2);
      B.pay("trace",1+path.length+E.guards.length);
      trace.push({kind:"cycle",time:String(t),span:String(span),repeat:String(n),path,start:s,end:z,delta:pack(E.delta),guards:E.guards,max:E.count===null?null:String(E.count)});
      s=z;t+=span;seen.clear();history=[];continue;
     }
    }
    seen.clear();history=[];
   }
   seen.set(q,history.length);
   let a=K.micro(P,s,B);
   if(!a.state){B.pay("trace",1);trace.push({kind:"halt",time:String(t),blocked:a.blocked});halt=true;break}
   pending={time:String(t),first:a};let b=K.micro(P,a.state,B);pending.second=b;ck(b.state);
   B.pay("trace",1);trace.push({kind:"literal",time:String(t),start:s,end:b.state,path:[a.rule,b.rule],micro:[a,b]});
   s=b.state;history.push([a.rule,b.rule]);t++;pending=null;
  }}catch(e){if(!(e instanceof K.Refusal))throw e;reason=e.message}
  return {status:reason?"UNKNOWN":halt?"HALTED":diverge?"DIVERGES":"UNRESOLVED",reason,time:t,state:s,trace,pending,work:B.work};
 }
 // At the horizon exactly, halt is a separate paid observation of absence
 // of a source instruction, not another active transition.
 function haltBy(P,seed,T,B){let r=run(P,seed,T,B);if(r.status==="UNKNOWN")return {result:null,run:r};
  if(r.status==="HALTED")return {result:true,run:r};
  try{B.pay("terminalRead",1+P.targets.length);let q=P.targets.find(q=>r.state[P.lane.get(q)].length);return {result:q>=P.program.length,run:r}}
  catch(e){if(!(e instanceof K.Refusal))throw e;return {result:null,run:r}}
 }
 // Independent certificate verifier: check actual first enabled rule at
 // every integer guard breakpoint within an admitted interval. The rule
 // enabled mask is constant between consecutive breakpoints. Does not
 // trust producer's guard list or maximum-repeat claim.
 function verifyCycle(P,start,path,reps,B){
  ck(reps===null||typeof reps==="bigint"&&reps>0n);
  let e=values(start,B),d=e.map(()=>0n),u=e.map(()=>0n),checks=0;
  for(let j of path){let R=P.rules[j];ck(R);for(let x of R.den)d[x]--;for(let x of R.num)d[x]++}
  if(reps===null&&d.some(x=>x<0n))return {ok:false,checks};
  for(let j of path){
   let cuts=new Set([0n]),R=P.rules[j];
   // All lanes nonnegative and all earlier/selected guard bits constant
   // between these integer cut points. Compute crossings directly.
   for(let k=0;k<e.length;k++){
    let x=e[k]+u[k],v=d[k];B.pay("verifyBreak",1+width(x)*width(v));
    if(x<0n)return {ok:false,checks};
    if(reps!==null&&x+(reps-1n)*v<0n)return {ok:false,checks};
    if(v>0n){let a=ceil(1n-x,v);if(a>0n&&(reps===null||a<reps))cuts.add(a)}
    else if(v<0n){let a=floor(x-1n,-v)+1n;if(a>0n&&(reps===null||a<reps))cuts.add(a)}
   }
   for(let k of cuts){let z=e.map((x,i)=>x+u[i]+k*d[i]),selected=-1;
    for(let i=0;i<P.rules.length;i++){B.pay("verifyGuard",1+P.rules[i].den.length);if(P.rules[i].den.every(x=>z[x]>=1n)){selected=i;break}}
    checks++;if(selected!==j)return {ok:false,checks};
   }
   for(let x of R.den)u[x]--;for(let x of R.num)u[x]++;
  }
  return {ok:true,checks};
 }
 function firstGain(P,s,B,materialize=1024){
  let r=run(P,s,null,B);
  if(r.status==="DIVERGES")return {status:"EXCLUDED_RAY",run:r};
  if(r.status!=="HALTED")return {status:"UNKNOWN",run:r};
  let m=r.time,F=null;
  // Literal one-variable ray source: original clause order and duplicate
  // occurrences are significant. Large cases retain a recipe, not an
  // allegedly already materialized original CNF.
  if(m<=BigInt(materialize)){try{B.pay("sourceMaterialize",Number(m)+2);F=[[1,1],...Array.from({length:Number(m)},()=>[-1,1])]}catch(e){if(!(e instanceof K.Refusal))throw e;return {status:"UNKNOWN",run:r,firstHalt:String(m)}}}
  return {status:"GAIN_RAY",m:String(m),parent:F,recipe:{first:[1,1],repeat:[-1,1],count:String(m)},literal:1,witness:1,run:r};
 }
 return {envelope,at,end,run,haltBy,verifyCycle,firstGain,values,words};
}
module.exports=kernel;
