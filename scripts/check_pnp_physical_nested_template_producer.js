'use strict';
// Johl Brown / DASHI agent-assisted. Retained physical Cook encoder,
// original mismatch and guarded outer AST templates. Source CNF and ordered
// selectors are prepared inputs; full physical tableau construction remains.
function producer(E,outer){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const token=t=>[t>>2&1,t>>1&1,t&1].map(v=>"T/"+v);
 const ts=(...a)=>a.flatMap(token);
 // Fixed finite recipe, independent of number and names of selectors.
 const hole=(slot,neg)=>[neg,!neg,!neg].map(b=>["hole",slot,Number(b)]);
 const recipe=outer?[["emit",...ts(6,7)],...hole(0,true),["emit",...ts(7,6,2)],["var"],...hole(1,false),["emit",...ts(6,5,2)],["var"],...hole(1,true)]:
 [["emit",...ts(6,7,6,2)],["var"],...hole(0,false),["emit",...ts(6,5,2)],["var"],...hole(0,true)];
 const base=[...new Set(["_",...E.data,"P/I","P/R0","P/R1","P/A0","P/A1","P/D0","P/D1","P/u","P/v","P/S","P/X","P/end","P/Z","T/I","T/E","T/F","T/v0","T/v1","T/0","T/1","T/H0","T/H1","T/u","T/h"])];
 const tags=[...base,...base.map(s=>"M:"+s)],go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s);
 const active=s=>/^P\/A[01]$/.test(s),done=s=>/^P\/D[01]$/.test(s),raw=s=>/^P\/R[01]$/.test(s);
 const emits=new Map(),ids=new Map();
 function em(s,seq,next){const key=JSON.stringify([seq,next]);let id=ids.get(key);if(id===undefined){id=ids.size;ids.set(key,id);emits.set(id,{seq,next})}return go("out/"+id,"M:"+s,1)}
 function local(q,s){
  if(q.startsWith("enc/")){
    let z=E.rules.get(q.slice(4)+"|"+s);if(!z||z[0]==="reject")return bad(s);
    return go(z[0]==="done"?"seekZ":"enc/"+z[0],z[1],z[2])
  }
  const [p,a,b]=q.split("/"),j=Number(a),n=(q,d=0)=>go(q,s,d);
  if(p==="out"){let r=emits.get(j);return s==="P/Z"?go("write/"+j+"/0",s):n(q,1)}
  if(p==="write"){let r=emits.get(j),i=Number(b);if(i===r.seq.length)return go("return/"+j,"P/Z",-1);return go("write/"+j+"/"+(i+1),r.seq[i],1)}
  if(p==="return"){let r=emits.get(j);return s.startsWith("M:")?go(r.next,s.slice(2)):n(q,-1)}
  if(p==="stage"){
   if(!active(s))return bad(s);
   if(j===recipe.length)return go("nextRecord","P/D"+s.at(-1),1);
   let r=recipe[j];if(r[0]==="emit")return em(s,r.slice(1),"stage/"+(j+1));
   if(r[0]==="var")return n("var/"+j,1);
   return em(s,["T/H"+r[2]],"holeHome/"+j)
  }
  if(p==="var"){
   if(s==="P/u")return em(s,token(1),"varNext/"+j);
   if(s==="P/v")return em(s,token(0),"backActive/"+(j+1));
   return bad(s)
  }
  if(p==="varNext")return n("var/"+j,1);
  if(p==="backActive")return active(s)?n("stage/"+j):n(q,-1);
  if(p==="holeHome")return s==="P/I"?n("count/"+j,1):n(q,-1);
  if(p==="count"){
   if(done(s))return em(s,outer?["T/u","T/u"]:["T/u"],"countNext/"+j);
   if(active(s))return em(s,outer&&recipe[j][1]===1?["T/u","T/h"]:["T/h"],"stage/"+(j+1));
   return n(q,1)
  }
  if(p==="countNext")return n("count/"+j,1);
  switch(p){
   case "start":return s==="P/I"?n("seekB",1):bad(s);
   case "seekB":return s==="B"?n("enc/"+E.entry):n(q,1);
   case "seekZ":return s==="Z"?go("trim/3","P/end",-1):n(q,1);
   case "trim":return j===0?n("toEnd",1):s==="0"||s==="1"?go("trim/"+(j-1),"P/X",-1):bad(s);
   case "toEnd":return s==="P/end"?n("initOut",1):n(q,1);
   case "initOut":return s==="_"?go("homeSeed","P/Z",-1):bad(s);
   case "homeSeed":return s==="P/I"?em(s,["T/I"],"seedNext"):n(q,-1);
   case "seedNext":return n("seed",1);
   case "seed":
    if(raw(s))return em(s,outer?["T/v0","T/v0"]:["T/v"+s.at(-1)],"seedNext");
    if(s==="P/S")return em(s,["T/E"],"seekE");
    return n(q,1);
   case "seekE":return s==="E"?n("copy",1):n(q,1);
   case "copy":
    if(s==="0"||s==="1")return em(s,["T/"+s],"copyNext");
    if(s==="P/X")return n("homePins",-1);
    return bad(s);
   case "copyNext":return n("copy",1);
   case "homePins":return s==="P/I"?n("nextRecord",1):n(q,-1);
   case "nextRecord":
    if(raw(s))return go("stage/0","P/A"+s.at(-1));
    if(s==="P/S")return em(s,[...token(4),"T/F"],"finalZ");
    return n(q,1);
   case "finalZ":return s==="P/Z"?go("findOutput","_",-1):n(q,1);
   case "findOutput":return s==="T/I"?n("DONE"):n(q,-1);
   default:return bad(s)
  }
 }
 const states=["start"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of tags){
  let z=local(states[i],s);ck(tags.includes(z[1])&&[-1,0,1].includes(z[2]),"literal producer "+states[i]+" "+s+" "+z);
  if(!["DONE","FAULT"].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}
  rules.set(states[i]+"|"+s,z)
 }
 return {states,tags,rules,entry:"start"}
}
function sourceFrame(F,selectors,seed){
 const a=["P/I"];selectors.forEach((v,i)=>a.push("P/R"+Number(seed>>BigInt(i)&1n),...Array(v-1).fill("P/u"),"P/v"));a.push("P/S","B");
 for(const c of F){a.push("C");for(const l of c)a.push(l>0?"+":"-",...Array(Math.abs(l)-1).fill("u"),"v")}
 return a.concat("E")
}
function campaign(archive,K,Mix,T,G){
 const ck=(v,m)=>{if(!v)throw Error(m)};
 const E=archive.cookCNFLocal(),P=[producer(E,false),producer(E,true)];let fixtures=0,cells=0,maxSteps=0,maxExtent=0,counts=[0,0];
 function test(F,selectors,seed,W,outer){
  let src=sourceFrame(F,selectors,seed),want=T.frame(W,outer?0n:seed),start=9,tape=new Map([[start-1,"outside"],...src.map((s,i)=>[start+i,s])]),q=P[Number(outer)].entry,h=start,steps=0,extent=start+src.length;
  while(!["DONE","FAULT"].includes(q)){ck(h>=start&&steps<40000000,"producer bounds "+q);let z=P[Number(outer)].rules.get(q+"|"+(tape.get(h)??"_"));ck(z,"producer table");tape.set(h,z[1]);q=z[0];h+=z[2];steps++;extent=Math.max(extent,h)}
  ck(q==="DONE"&&want.every((s,i)=>tape.get(h+i)===s)&&(tape.get(h+want.length)??"_")==="_","exact physical output "+JSON.stringify({outer,q,steps}));
  ck(tape.get(start-1)==="outside","prefix untouched");
  fixtures++;cells+=want.length;counts[Number(outer)]++;maxSteps=Math.max(maxSteps,steps);maxExtent=Math.max(maxExtent,extent-start)
 }
 for(let n=1;n<=2;n++)for(let k=0;k<2**n;k++){
  let B=new Mix.Work(100000000),Q=K.compileQuantifiedMerge(n,0,{gates:[],out:0},BigInt(k),0,B),W=K.mismatchCookTemplate(Q,B);
  for(let seed=0n;seed<1n<<BigInt(W.width);seed++)test(Q.D.F,Q.D.selectorInputs,seed,W,false);
  let Z=K.compileStandardNestedOuter(Q,{step(q,a){return[0,a,0]}},2,3,1,{blank:2,zero:0,one:1,initial:0,accept:1},B);test(Z.F,Z.selectors,0n,G.outerTemplate(Z),true)
 }
 // More than one selector, non-contiguous variable IDs, empty clauses.
 let Z={F:[[1,-3],[],[-2]],selectors:[3,1,2]};test(Z.F,Z.selectors,0n,G.outerTemplate(Z),true);
 return {fixtures,cells,counts,maxSteps,maxExtent,states:P.map(p=>p.states.length),rules:P.map(p=>p.rules.size)}
}
module.exports={producer,sourceFrame,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M,require('./check_pnp_physical_mismatch_template.js'),require('./check_pnp_physical_guarded_selector.js'))))}
