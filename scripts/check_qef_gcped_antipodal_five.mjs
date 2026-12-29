#!/usr/bin/env node
// Johl Brown/DASHI original antipodal-five; DuPont five-stage source; Redding converse.
// Independent reference reads actual weld and pointed donor; no kernel claim.
import {readFileSync} from "node:fs";
function check(src,donor){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const rows=Array.from(src.matchAll(/^stageClass Relay\.(\w+) = O\.(\w+)$/gm),m=>[m[1],m[2]]);
 const stages=rows.map(r=>r[0]);const classes=new Map(rows);
 const parse=(name,pre,post)=>new Map(Array.from(src.matchAll(new RegExp("^"+name+" "+pre+"\\.(\\w+) = "+post+"\\.(\\w+)$","gm")),m=>[m[1],m[2]]));
 const adv=parse("advance","Relay","Relay"),ret=parse("retreat","Relay","Relay"),rev=parse("reverseStage","Relay","Relay"),mode=parse("stageMode","Relay","P"),fromMode=parse("modeStage","P","Relay"),back=parse("classStage","O","Relay");
 const rep=new Map(Array.from(src.matchAll(/^representative Relay\.(\w+) = T\.(\w+) , T\.(\w+)$/gm),m=>[m[1],[m[2],m[3]].map(t=>({sspNegOne:-1,sspZero:0,sspPosOne:1})[t])]));
 const pmap=new Map(Array.from(donor.matchAll(/^orientedModeToPointedNonary \(orientedMode (\w+) (\w+)\) = (\w+)$/gm),m=>[m[1]+"/"+m[2],m[3]]));
 const anti=x=>x.map(v=>-v),key=x=>x.join(","),eq=(a,b)=>key(a)===key(b);
 const cls=([a,b])=>a===0&&b===0?"centre9":b===0?"firstAxis9":a===0?"secondAxis9":a===b?"sameSignDiagonal9":"oppositeSignDiagonal9";
 const raw=([s,o])=>o?anti(rep.get(s)):rep.get(s);
 const pointed=([s,o])=>pmap.get(mode.get(s)+"/"+(o?"positiveOrientation":"negativeOrientation"));
 const lift=([s,o])=>[adv.get(s),o], flip=([s,o])=>[s,1-o];
 const states=stages.flatMap(s=>[[s,0],[s,1]]);
 let stageChecks=0,orientedChecks=0;
 assert(stages.length===5&&new Set(rows.map(r=>r[1])).size===5,"five classes");
 for(const s of stages){for(const p of [back.get(classes.get(s))===s,fromMode.get(mode.get(s))===s,ret.get(adv.get(s))===s,adv.get(ret.get(s))===s,rev.get(rev.get(s))===s,rev.get(adv.get(rev.get(s)))===ret.get(s),Array.from({length:5}).reduce(t=>adv.get(t),s)===s]){assert(p,"stage law");stageChecks++;}}
 assert(pmap.size===10&&new Set(states.map(pointed)).size===10,"pointed bijection");
 const fibres=new Map();
 for(const x of states){const k=key(raw(x));fibres.set(k,[...(fibres.get(k)||[]),x]);for(const p of [cls(raw(x))===classes.get(x[0]),eq(raw(flip(x)),anti(raw(x))),eq(lift(flip(x)),flip(lift(x))),eq(Array.from({length:5}).reduce(t=>lift(t),x),x),eq(flip(flip(x)),x),pointed(x)!==pointed(flip(x))]){assert(p,"oriented law");orientedChecks++;}}
 assert(fibres.size===9&&fibres.get("0,0").length===2,"9+J");
 assert(pointed(["reading",0])==="ordinary0"&&pointed(["reading",1])==="completionJ","marked centre");
 const collision=fibres.get("0,0");assert(!eq(raw(lift(collision[0])),raw(lift(collision[1]))),"no descent");
 // Every equivariant raw map must send the unique fixed point to itself.
 const nine=Array.from(fibres.keys(),k=>k.split(",").map(Number));const fixed=nine.filter(x=>eq(anti(x),x));assert(fixed.length===1&&eq(fixed[0],[0,0]),"unique fixed point");assert(classes.get(adv.get("reading"))!=="centre9","no equivariant lift");
 return {stageChecks,orientedChecks,pointedStates:10,rawStates:9,fixedPoints:fixed.length,collision:collision.map(x=>({state:x,next:raw(lift(x))})),stageChart:rows.map(([s,c])=>({stage:s,orbit:c,direct:rep.get(s),counter:anti(rep.get(s)),pointedDirect:pointed([s,0]),pointedCounter:pointed([s,1])}))};
}
const read=p=>readFileSync(new URL("../"+p,import.meta.url),"utf8");
console.log(JSON.stringify(check(read("DASHI/Reasoning/QEFGCPEDAntipodalFiveWeldExact.agda"),read("DASHI/Foundations/Base369FiveModePhaseQuotientExact.agda")),null,2));
