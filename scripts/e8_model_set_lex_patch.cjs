// Johl Brown / DASHI, ChatGPT-assisted. Original E8 bounded sphere and
// Elser–Sloane lex shift certificate owners retained. One common scale
// for a complete physical patch; no unshifted-window prefilter.
function patchReceiver(data,receiver,enumerator,lexReceiver){
 const e=enumerator(data,receiver),l=lexReceiver(data,receiver),a=l.a,{q,sign,sub,scalarValid}=a;
 const ok=(b,m)=>{if(!b)throw Error(m)};
 const decode=v=>v.map(t=>q(...t));
 function patch(center,radiusSquared,{nodeLimit=1000000,certificateLimit=100000}={}){
  ok(Number.isSafeInteger(certificateLimit)&&certificateLimit>=1,"certificate limit");
  const env=e.enumerateEnvelope(center,radiusSquared,{nodeLimit});
  if(!env.complete)return {complete:false,reason:env.reason,stats:env.stats,candidates:[],certificates:[]};
  if(env.candidates.length>certificateLimit)return {complete:false,reason:"certificate limit",stats:env.stats,candidates:[],certificates:[]};
  let epsilon=q(1,0,2),certificates=[];
  for(const v of env.candidates){
   const y=decode(v.internal),c=l.classify(y);l.verify(y,c);
   epsilon=l.min(epsilon,c.epsilon);certificates.push({point:v,cert:c});
  }
  const candidates=certificates.filter(t=>t.cert.kind==="inside").map(t=>t.point);
  return {complete:true,reason:null,stats:env.stats,epsilon,candidates,certificates};
 }
 function realize(p,t,{independent=false}={}){
  ok(p.complete&&scalarValid(t)&&sign(t)>0&&sign(sub(t,p.epsilon))<=0,"outside complete patch or common scale");
  let inside=[],outside=[];
  for(const {point,cert} of p.certificates){
   const y=decode(point.internal),Y=l.realize(y,cert,t);
   if(independent){const c=a.classify(Y);ok(c.kind===(cert.kind==="inside"?"interior":"outside"),"scalar patch disagreement")}
   (cert.kind==="inside"?inside:outside).push({...point,shiftedInternal:Y.map(x=>x.map(String))});
  }
  return {inside,outside};
 }
 function serialize(p){
  if(!p.complete)return p;
  return {...p,epsilon:p.epsilon.map(String),certificates:p.certificates.map(({point,cert})=>({point,certificate:l.serialize(cert)}))};
 }
 return {patch,realize,serialize,a};
}
function audit(data,receiver,enumerator,lexReceiver){
 const p=patchReceiver(data,receiver,enumerator,lexReceiver),{a}=p,{q,mv,P,source}=a,ok=(b,m)=>{if(!b)throw Error(m)},zero=Array(8).fill(q(0));
 const tests=[["origin",zero,q(0)],["shell",zero,q(25,0,4)],["shifted centre",mv(P,source(data.orbits[0].representative)),q(0)]];
 let results=[],checks=0;
 for(const [label,c,r] of tests){
  const t=p.patch(c,r);ok(t.complete,"complete patch");
  const b=p.realize(t,t.epsilon,{independent:true});checks+=t.certificates.length;
  const h=p.realize(t,a.div(t.epsilon,q(2)),{independent:true});checks+=t.certificates.length;
  ok(JSON.stringify(b.inside.map(x=>x.coordinate))===JSON.stringify(h.inside.map(x=>x.coordinate)),"stable whole patch");
  if(label==="origin")ok(b.inside.length===1,"origin");
  if(label==="shell")ok(b.inside.length===121,"root shell");
  if(label==="shifted centre")ok(b.inside.length===1,"shifted centre");
  results.push({label,envelope:t.certificates.length,accepted:b.inside.length,rejected:b.outside.length,epsilon:t.epsilon.map(String),stats:t.stats});
 }
 const limited=p.patch(zero,q(25,0,4),{nodeLimit:1}),limitedCert=p.patch(zero,q(25,0,4),{certificateLimit:1});
 ok(!limited.complete&&!limited.candidates.length&&!limitedCert.complete&&!limitedCert.candidates.length,"incomplete patch refusal");
 let unsafe=false;try{const t=p.patch(zero,q(0));p.realize(t,q(1))}catch(e){unsafe=true}ok(unsafe,"unsafe common scale");
 return {results,independentScalarChecks:checks,limitRefusals:2,unsafeScaleRefused:unsafe};
}
module.exports={patchReceiver,audit};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const data=JSON.parse(fs.readFileSync(path.join(__dirname,"../outputs/e8_elser_sloane_window_exact_receipt.json"),"utf8"));
 console.log(JSON.stringify(audit(data,require("./e8_literal_window_receiver.cjs").receiver,require("./e8_model_set_enumerate.cjs").enumerator,require("./e8_window_lex_shift.cjs").lexReceiver),null,2));
}
