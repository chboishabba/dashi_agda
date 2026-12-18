#!/usr/bin/env node
// QEF_GCPED: independent finite gate reference and schematic renderer.
// Sources: JMD, JD Redding, TritWise; see the Agda source atlas.
// Reads formal labels/roles from the same branch; does not execute Agda,
// publish a witness, replay the Monster field or certify the source challenge.
import { readFileSync } from "node:fs";
function audit(src) {
  const require=(p,m)=>{if(!p)throw Error(m)};
  const lineList=name=>{const m=src.match(new RegExp("^"+name+" = (.+)$","m"));require(m,name);return m[1].split("∷").map(x=>x.trim()).filter(x=>x!=="[]")};
  const stages=lineList("stageOrder"), slots=lineList("slots");
  const roleMatch=src.match(/^triangle side = (.+)$/m); require(roleMatch,"triangle");
  const roles=[...roleMatch[1].matchAll(/vertex side (\w+)/g)].map(x=>x[1]);
  const labels=stages.map(s=>{const label=src.match(new RegExp('^stageLabel '+s+' = "([^"]+)"$',"m"));const desc=src.match(new RegExp('^stageDescription '+s+' = "([^"]+)"$',"m"));require(label&&desc,s);return {id:s,label:label[1],description:desc[1]}});
  require(stages.join(",")==="invitation,psalmody,reading,canticle,dismissal","source stage order");
  require(slots.length===8&&new Set(slots).size===8,"eight distinct slots");
  require(roles.join(",")==="sign,object,interpretant","source triangle roles");
  const vertices=["forward","converse"].flatMap(side=>roles.map(role=>({side,role,id:side+"/"+role})));
  const edges=["forward","converse"].flatMap(side=>roles.map((role,i)=>({kind:side,from:side+"/"+role,to:side+"/"+roles[(i+(side==="forward"?1:2))%3]})));
  for(const role of roles)edges.push({kind:"pair",from:"forward/"+role,to:"converse/"+role});
  require(vertices.length===6&&edges.length===9,"diagram incidence count");
  for(const role of roles){const i=roles.indexOf(role);const prev=src.match(new RegExp("^previousRole "+role+" = (\\w+)$","m"));require(prev&&prev[1]===roles[(i+2)%3],"converse role cycle");}
  const ids=new Set(vertices.map(x=>x.id));
  require(edges.every(e=>ids.has(e.from)&&ids.has(e.to)&&e.from!==e.to),"edge endpoints");
  for(const role of roles){const next=src.match(new RegExp("^nextRole "+role+" = (\\w+)$","m"));require(next&&next[1]===roles[(roles.indexOf(role)+1)%3],"role cycle");}
  const original=["4243","42043","4200043","4200000043"];
  let count=0;
  for(let n=0;n<=64;n++){
    require(count===n*(n+1)/2,"triangular growth");
    const family="42"+"0".repeat(count)+"43";
    if(n<4){
      const m=src.match(new RegExp("^term"+n+" : family "+n+" ≡ (.+)$","m"));
      require(m&&m[1].split("∷").map(x=>x.trim()).filter(x=>x!=="[]").join("")===family,"Agda fixture");
      require(family===original[n],"original source term");
    }
    require(family.length===count+4&&family.startsWith("42")&&family.endsWith("43"),"boundary");
    count+=n+1;
  }
  // Independent finite Boolean specialization of the typed stage gates.
  // This is not an execution of Agda or the original X protocol.
  let cases=0, dismissals=0;
  for(let mask=0;mask<256;mask++)for(let bits=0;bits<16;bits++){
    const ev=!!(bits&1), independent=!!(bits&2), published=!!(bits&4), linked=!!(bits&8);
    let stage=1;
    if(ev)stage=2;
    if(stage===2&&mask===255&&independent)stage=3;
    if(stage===3&&published&&linked)stage=4;
    const expected=ev&&mask===255&&independent&&published&&linked;
    require((stage===4)===expected,"relay gate");
    require(stage<3||ev&&mask===255&&independent,"acceptance gate");
    if(stage===4)dismissals++;
    cases++;
  }
  require(dismissals===1,"one fully admitted Boolean configuration");
  require(src.includes("quoteWitness = Quote.codedFixedPointObservesOwnQuotation"),"donor quote binding");
  require(src.includes("blockedAcceptance accepted = Accepted.everyConstraint accepted c8"),"missing-slot negative");
  require(src.includes("converseRecoversFromSignAndResidual"),"converse proof surface");
  return {stages:labels,slots,roles,vertices,edges,sourceTerms:original,triangularCases:65,relayGateCases:cases,admittedGateCases:dismissals};
}
function render(m) {
  const esc=s=>String(s).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
  const cx=450,cy=310;
  const polar=(r,a)=>[cx+r*Math.cos(a*Math.PI/180),cy+r*Math.sin(a*Math.PI/180)];
  const at={};
  const fa=[-90,150,30];
  for(const v of m.vertices){const a=fa[m.roles.indexOf(v.role)]+(v.side==="converse"?180:0);at[v.id]=polar(112,a);}
  const line=(a,b,stroke,dash="")=>`<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="${stroke}" stroke-width="2" ${dash?'stroke-dasharray="'+dash+'"':""}/>`;
  const t=(x,y,s,size=13,fill="#243247")=>`<text x="${x}" y="${y}" text-anchor="middle" font-size="${size}" fill="${fill}">${esc(s)}</text>`;
  let out=`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 650" font-family="system-ui,sans-serif"><title>QEF_GCPED: DASHI procedural schematic</title><desc>Five source stages, forward triad, proposed converse triad and three residual-pair edges. Not an external protocol verification.</desc><rect width="900" height="650" fill="#fff"/><circle cx="${cx}" cy="${cy}" r="230" stroke="#b9c4d0" stroke-width="1.5" fill="none"/>`;
  const ring=m.stages.map((s,i)=>polar(230,-90+i*72));
  const cols=["#9a6700","#0369a1","#047857","#7e22ce","#b91c1c"];
  for(let i=0;i<ring.length;i++){const p=ring[i];const q=ring[(i+1)%ring.length];out+=`<path d="M ${p[0]} ${p[1]} A 230 230 0 0 1 ${q[0]} ${q[1]}" fill="none" stroke="${cols[i]}" stroke-width="4" stroke-linecap="round"/>`;}
  for(const e of m.edges)out+=line(at[e.from],at[e.to],e.kind==="forward"?"#0369a1":e.kind==="converse"?"#7e22ce":"#94a3b8",e.kind==="pair"?"4 5":"");
  for(const v of m.vertices){const p=at[v.id];const q=polar(145,fa[m.roles.indexOf(v.role)]+(v.side==="converse"?180:0));out+=`<circle cx="${p[0]}" cy="${p[1]}" r="4.5" fill="${v.side==="forward"?"#0369a1":"#7e22ce"}"/>`;out+=t(q[0],q[1]+4,(v.side==="converse"?"converse ":"")+v.role,12,v.side==="forward"?"#0369a1":"#7e22ce");}
  out+=`<circle cx="${cx}" cy="${cy}" r="57" stroke="#475569" fill="#fff"/>`;
  out+=t(cx,cy-9,"Eval(P)",16)+t(cx,cy+9,"= encode(P)",16)+t(cx,cy+27,"conditional",10);
  for(let i=0;i<ring.length;i++){const p=ring[i],s=m.stages[i];out+=`<circle cx="${p[0]}" cy="${p[1]}" r="5" fill="${cols[i]}"/>`;const y=p[1]+(i===0?-35: i===2||i===3?35:-32);out+=t(p[0],y,s.label,14,cols[i])+t(p[0],y+17,s.description,11);}
  out+=t(cx,20,"QEF_GCPED — procedural schematic",18)+t(cx,602,"GF(729) / six trits · eight source slots · one evaluator",13)+t(cx,623,"DuPont (source) · Redding (converse proposal) · TritWise (number family) · DASHI (selected reconstruction)",11)+t(cx,641,"Schematic only: source predicates, actual relay execution and Monster semantic action are not certified.",10);
  return out+"</svg>";
}
const src=readFileSync(new URL("../DASHI/Reasoning/QEFGCPEDProceduralRelayExact.agda",import.meta.url),"utf8");
const model=audit(src);
if(process.argv.includes("--check")) console.log(JSON.stringify(model,null,2));
else console.log(render(model));
