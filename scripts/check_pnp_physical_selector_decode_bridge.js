'use strict';
// Johl Brown / DASHI agent-assisted. Physical selector-to-original-circuit
// decoder bridge; local n,s header retained before template. No host
// reserialization; selector oracle controls are bounded synthetic relations.
function bridge(D,regs,selectorTags,archiveMeta=false,extraTags=[]){
 const base=[...new Set(["_","X/H","X/u","X/e","X/end","X/Z",...selectorTags,...D.tags,...extraTags,...(archiveMeta?["Q/AH","X/target","I","Mu","Me","T/I","T/E","T/F","T/v0","T/v1"]:[])])],tags=[...base,...base.map(s=>"X/M"+s)];
 const neutral=(s,t)=>s===t+"@-"||(archiveMeta&&s===t);
 const states=["start"],seen=new Set(states),rules=new Map(),go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s),seqs=new Map(),ids=new Map();
 function emit(s,seq,next){let k=JSON.stringify([seq,next]),id=ids.get(k);if(id===undefined){id=ids.size;ids.set(k,id);seqs.set(id,{seq,next})}return go("seek/"+id,"X/M"+s,1)}
 function local(q,s){
  const [p,i,j]=q.split("/"),id=Number(i),n=(q,d=0)=>go(q,s,d);
  if(p==="seek")return s==="X/Z"?n("write/"+id+"/0"):n(q,1);
  if(p==="write"){let r=seqs.get(id),k=Number(j);return k===r.seq.length?go("back/"+id,"X/Z",-1):go("write/"+id+"/"+(k+1),r.seq[k],1)}
  if(p==="back")return s.startsWith("X/M")?go(seqs.get(id).next,s.slice(3)):n(q,-1);
  switch(p){
   case "start":return neutral(s,"T/E")?(archiveMeta?go("findF","X/target",1):n("findF",1)):bad(s);
   case "findF":return neutral(s,"T/F")?n("putEnd",1):n(q,1);
   case "putEnd":return s==="_"||s==="_@-"?go("seekMeta","X/Z",-1):bad(s);
   case "seekMeta":return s===(archiveMeta?"Q/AH":"X/H")?emit(s,["H",...regs.map(r=>"R/"+r),"I"],archiveMeta?"findCompact":"metaNext"):n(q,-1);
   case "findCompact":return s==="I"?n("compactN",1):n(q,1);
   case "compactN":return s==="Mu"?emit(s,["u"],"compactNNext"):s==="Me"?emit(s,["e"],"compactNEnd"):bad(s);
   case "compactNNext":return n("compactN",1);
   case "compactNEnd":return n("compactS",1);
   case "compactS":return s==="Mu"?emit(s,["u"],"compactSNext"):s==="Me"?emit(s,["e"],"seekTarget"):bad(s);
   case "compactSNext":return n("compactS",1);
   case "seekTarget":return s==="X/target"?go("outerHome","T/E",-1):n(q,1);
   case "outerHome":return neutral(s,"T/I")?n("enable",1):n(q,-1);
   case "metaNext":return n("meta",1);
   case "meta":
    if(s==="X/u"||s==="X/e")return emit(s,[s.slice(2)],"metaNext");
    if(s==="X/end")return n("findI",1);
    return bad(s);
   case "findI":return s==="T/I@-"?n("enable",1):n(q,1);
   case "enable":
    if(s==="T/v1@D")return n("value",1);
    if(neutral(s,"T/E"))return emit(s,["O","Z"],"retire");
    return bad(s);
   case "value":return neutral(s,"T/v0")||neutral(s,"T/v1")?emit(s,[s[3]],"next"):bad(s);
   case "next":return n("enable",1);
   case "retire":return s==="X/Z"?go("findHome","_",-1):n(q,1);
   case "findHome":return s==="H"?n("DECODE"):n(q,-1);
   default:return bad(s)
  }
 }
 for(let i=0;i<states.length;i++)for(const s of tags){let z=local(states[i],s);if(!tags.includes(z[1]))throw Error("tag "+z[1]);rules.set(states[i]+"|"+s,z);if(!["FAULT","DECODE"].includes(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}}
 return {tags,rules,states,entry:"start"}
}
function compose(S,C,D){
 const R=new Map(),terminal=new Set(["DONE","EMPTY","UNKNOWN","FAULT","REJECT"]);
 function add(P,prefix,redirect){
  for(const [k,z] of P.rules){let i=k.indexOf("|"),q=k.slice(0,i),s=k.slice(i+1),target=redirect[z[0]]??(terminal.has(z[0])?z[0]:prefix+z[0]);R.set(prefix+q+"|"+s,[target,z[1],z[2]]);
   if(prefix==="d/"&&s==="_")R.set(prefix+q+"|_@-",[target,z[1],z[2]]);
  }
 }
 add(S,"s/",{WITNESS:"b/"+C.entry});add(C,"b/",{DECODE:"d/"+D.entry});add(D,"d/",{});
 return R
}
function campaign(V,T,G,A,K,Mix){
 const d=V.decoderProgram(),D=V.compiler(d.program,d.regs,d.io),ck=(x,m)=>{if(!x)throw Error(m)};
 let cases=0,maxSteps=0,relations=0,prepared=0,maxRules=0;
 function test(n,s,seed,relation=null){
  const B=new Mix.Work(100000000),Q=K.compileSamples(n,s,[[0n,0]],B),q=Q.inputs.length;
  const M={states:33,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:31,step(st,a){
   if(st>=31)return[st,a,0];if(a===2)return null;if(st<7)return[2*st+1+a,a,1];if(st<15){let w=2*(st-7)+a,e0=w>>3&1,b0=w>>2&1,e1=w>>1&1,b1=w&1,yes=false;for(let z=0;z<4;z++)if((relation>>z&1)&&(!e0||b0===(z>>1&1))&&(!e1||b1===(z&1)))yes=true;return[yes?31:32,a,0]}return null}};
  const P=T.templateMachine(A.canonicalStandardCall(M,4,0),0),S=G.selectorMachine(P),tags=P.tags.flatMap(s=>["-","U","T","D"].map(m=>s+"@"+m)),C=bridge(D,d.regs,tags),R=compose(S,C,D);
  const prefix=["X/H",...Array(n).fill("X/u"),"X/e",...Array(s).fill("X/u"),"X/e","X/end"],W={width:2*q,bits:Array.from({length:2*q},(_,i)=>({i,neg:false}))};
  const frame=T.frame(W,0n).map((v,i)=>{
   if(i>0&&i<=2*q){if(i%2===1)return relation===null?"T/v1@D":"T/v0@U";return relation===null?"T/v"+Number(seed>>BigInt(i/2-1)&1n)+"@-":"T/v0@-"}
   return v+"@-"
  });
  const start=9,home=start+prefix.length,tape=new Map([[start-1,"outside"],...prefix.concat(frame).map((v,i)=>[start+i,v])]);
  let st=relation===null?"b/"+C.entry:"s/"+S.entry,h=relation===null?home+2*q+1:home,t=0,decoderHome=null;
  while(st!=="DONE"&&t<50000000){
   if(st==="d/"+D.entry&&decoderHome===null)decoderHome=h;
   ck(h>=start&&!["EMPTY","UNKNOWN","FAULT","REJECT"].includes(st),"bridge state "+st+" at "+h+" previous "+JSON.stringify(tape.get(h)));
   let z=R.get(st+"|"+(tape.get(h)??(st.startsWith("s/")?"_@-":"_")));
   ck(z,"bridge rule "+st+" "+String(tape.get(h)));tape.set(h,z[1]);st=z[0];h+=z[2];t++
  }
  ck(st==="DONE"&&tape.get(start-1)==="outside","decoder dispatch");
  let out=[],reading=false;for(let i=decoderHome;i<decoderHome+10000;i++){let x=tape.get(i);if(x==="Z")break;if(reading)out.push(x);if(x==="O")reading=true}
  const chosen=relation===null?seed:BigInt(Array.from({length:4},(_,i)=>i).find(i=>relation>>i&1));
  const actualSeed=relation===null?chosen:((chosen>>1n)&1n)|((chosen&1n)<<1n);
  const expected=Q.decode(Q.extend(actualSeed).x),want=expected.gates.flatMap(([op,a,b])=>["G",op===8?"A":op===14?"R":"N",...Array(a).fill("u"),"e",...Array(b).fill("u"),"e"]).concat(["o",...Array(expected.out).fill("u"),"e"]);
  ck(JSON.stringify(out)===JSON.stringify(want),"composed original decoder");cases++;maxSteps=Math.max(maxSteps,t);maxRules=Math.max(maxRules,R.size);if(relation===null)prepared++;else relations++
 }
 for(let r=1;r<16;r++)test(4,0,0n,r);
 for(let seed=0n;seed<8n;seed++)test(1,1,seed);
 return {cases,relations,prepared,maxSteps,maxRules}
}
module.exports={bridge,compose,campaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_physical_selector_decode.js'),require('./check_pnp_physical_mismatch_template.js'),require('./check_pnp_physical_guarded_selector.js'),require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M)))}
