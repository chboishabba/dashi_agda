// Johl Brown / DASHI, ChatGPT-assisted. Reuse original parity envelope and exact lex receiver.
function patchReceiver(data,receiver,lexFactory,enumerator){
 const l=lexFactory(data,receiver),e=enumerator(data,receiver),a=e.a,{q}=a,ok=(b,s)=>{if(!b)throw Error(s)};
 function enumerate(center,radiusSquared,options={}){
  ok(a.vectorValid(center)&&a.scalarValid(radiusSquared),"canonical query");
  const env=e.enumerateEnvelope(center,radiusSquared,options);
  if(!env.complete)return {...env,policy:"lex",epsilon:null,decisions:[],candidates:[]};
  let epsilon=q(1,0,2);const decisions=[],candidates=[];
  for(const point of env.candidates){
   const y=point.internal.map(t=>q(...t)),c=l.classify(y);l.verify(y,c);epsilon=l.min(epsilon,c.epsilon);
   const d={...point,accepted:c.kind==="inside",certificate:l.serialize(c)};decisions.push(d);if(d.accepted)candidates.push(d);
  }
  return {complete:true,policy:"lex",stats:env.stats,epsilon:epsilon.map(String),decisions,candidates,reason:null};
 }
 return {enumerate,l,a};
}
function audit(data,receiver,lexFactory,enumerator){
 const e=patchReceiver(data,receiver,lexFactory,enumerator),{a,l}=e,{q,mv,P,source}=a,ok=(b,s)=>{if(!b)throw Error(s)},zero=Array(8).fill(q(0));
 const patches=[e.enumerate(zero,q(1)),e.enumerate(mv(P,source(data.orbits[0].representative)),q(0))];
 let scalarChecks=0;const read=p=>q(...p);
 for(const p of patches){ok(p.complete&&p.epsilon,"patch completeness");const eps=read(p.epsilon);
  for(const d of p.decisions){const y=d.internal.map(read),c=d.certificate.kind==="inside"?{kind:"inside",epsilon:read(d.certificate.epsilon),lift:d.certificate.lift.map(p=>p.map(read))}:{kind:"outside",epsilon:read(d.certificate.epsilon),weights:new Map(d.certificate.weights.map(([i,w])=>[i,read(w)]))};
   for(const t of [eps,a.div(eps,q(2))]){const Y=l.realize(y,c,t);ok(a.classify(Y).kind===(d.accepted?"interior":"outside"),"scalar replay");scalarChecks++}
  }ok(p.candidates.length===p.decisions.filter(d=>d.accepted).length,"published decisions");
 }
 ok(patches[0].candidates.some(p=>p.coordinate.every(x=>x==="0")),"origin admitted");ok(patches[1].candidates.length===1,"shifted root admitted");
 const bad=e.enumerate(zero,q(1),{nodeLimit:1});ok(!bad.complete&&bad.epsilon===null&&!bad.decisions.length&&!bad.candidates.length,"incomplete suppression");
 return {patches:patches.map(p=>({stats:p.stats,epsilon:p.epsilon,decisions:p.decisions.length,admissions:p.candidates.length})),scalarChecks,limitControl:true};
}
module.exports={patchReceiver,audit};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');const {receiver}=require('./e8_literal_window_receiver.cjs'),{lexReceiver}=require('./e8_window_lex_shift.cjs'),{enumerator}=require('./e8_model_set_enumerate.cjs');console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8')),receiver,lexReceiver,enumerator),null,2));}
