// Johl Brown / DASHI, ChatGPT-assisted. Reuse original parity envelope and exact lex receiver.
function patchReceiver(data,receiver,lexFactory,enumerator){
 const l=lexFactory(data,receiver),e=enumerator(data,receiver),a=e.a,{q}=a,ok=(b,s)=>{if(!b)throw Error(s)};
 function enumerate(center,radiusSquared,options={}){
  ok(a.vectorValid(center)&&a.scalarValid(radiusSquared),"canonical query");
  const certificateLimit=options.certificateLimit??100000;
  ok(Number.isSafeInteger(certificateLimit)&&certificateLimit>=1,"certificate limit");
  const env=e.enumerateEnvelope(center,radiusSquared,options);
  if(!env.complete)return {...env,policy:"lex",epsilon:null,decisions:[],candidates:[]};
  if(env.candidates.length>certificateLimit)return {...env,complete:false,policy:"lex",epsilon:null,decisions:[],candidates:[],reason:"certificate limit"};
  let epsilon=q(1,0,2);const decisions=[],candidates=[];
  for(const point of env.candidates){
   const y=point.internal.map(t=>q(...t)),c=l.classify(y);l.verify(y,c);epsilon=l.min(epsilon,c.epsilon);
   const d={...point,accepted:c.kind==="inside",certificate:l.serialize(c)};decisions.push(d);if(d.accepted)candidates.push(d);
  }
  return {complete:true,policy:"lex",stats:env.stats,epsilon:epsilon.map(String),decisions,candidates,reason:null};
 }
 // Replay a producer-issued complete patch at ONE admitted scale.
 // The certificates are independently checked again, not just the
 // stored accepted labels. This does not authenticate an externally
 // edited candidate inventory.
 function realize(p,t,{independent=false}={}){
  ok(p.complete&&p.policy==="lex"&&a.scalarValid(t)&&a.sign(t)>0&&a.sign(a.sub(t,q(...p.epsilon)))<=0,"outside complete patch or common scale");
  const read=v=>q(...v),inside=[],outside=[];
  for(const d of p.decisions){
   const y=d.internal.map(read),s=d.certificate,c=s.kind==="inside"?{kind:s.kind,epsilon:read(s.epsilon),lift:s.lift.map(p=>p.map(read))}:{kind:s.kind,epsilon:read(s.epsilon),weights:new Map(s.weights.map(([i,w])=>[i,read(w)]))};
   ok(d.accepted===(c.kind==="inside"),"stored acceptance mismatch");
   const Y=l.realize(y,c,t);
   if(independent)ok(a.classify(Y).kind===(d.accepted?"interior":"outside"),"scalar replay");
   (d.accepted?inside:outside).push({...d,shiftedInternal:Y.map(x=>x.map(String))});
  }
  return {inside,outside};
 }
 return {enumerate,realize,l,a};
}
function audit(data,receiver,lexFactory,enumerator){
 const e=patchReceiver(data,receiver,lexFactory,enumerator),{a,l}=e,{q,mv,P,source}=a,ok=(b,s)=>{if(!b)throw Error(s)},zero=Array(8).fill(q(0));
 const patches=[e.enumerate(zero,q(0)),e.enumerate(zero,q(1)),e.enumerate(zero,q(25,0,4)),e.enumerate(mv(P,source(data.orbits[0].representative)),q(0))];
 let scalarChecks=0;const read=p=>q(...p);
 for(const p of patches){ok(p.complete&&p.epsilon,"patch completeness");const eps=read(p.epsilon);
  for(const t of [eps,a.div(eps,q(2))]){const result=e.realize(p,t,{independent:true});ok(result.inside.length===p.candidates.length,"replayed patch");scalarChecks+=p.decisions.length}ok(p.candidates.length===p.decisions.filter(d=>d.accepted).length,"published decisions");
 }
 ok(patches[0].candidates.some(p=>p.coordinate.every(x=>x==="0")),"origin admitted");ok(patches[2].candidates.length===121&&patches[2].decisions.length===961,"whole root-shell patch");ok(patches[3].candidates.length===1,"shifted root admitted");
 const bad=e.enumerate(zero,q(1),{nodeLimit:1});ok(!bad.complete&&bad.epsilon===null&&!bad.decisions.length&&!bad.candidates.length,"incomplete suppression");
 const certBad=e.enumerate(zero,q(1),{certificateLimit:1});ok(!certBad.complete&&certBad.epsilon===null&&!certBad.decisions.length&&!certBad.candidates.length,"certificate limit suppression");
 let unsafe=false;try{e.realize(patches[0],q(1))}catch(err){unsafe=true}ok(unsafe,"unsafe common scale refusal");
 return {patches:patches.map(p=>({stats:p.stats,epsilon:p.epsilon,decisions:p.decisions.length,admissions:p.candidates.length})),scalarChecks,limitControl:true,certificateLimitControl:true,unsafeScaleRefused:unsafe};
}
module.exports={patchReceiver,audit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const {receiver}=require('./e8_literal_window_receiver.cjs'),{lexReceiver}=require('./e8_window_lex_shift.cjs'),{enumerator}=require('./e8_model_set_enumerate.cjs');console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8')),receiver,lexReceiver,enumerator),null,2));}
