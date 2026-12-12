#!/usr/bin/env node
// Independent BigInt reference/edge mirror, not an Agda kernel run.
function check(){
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const same=(a,b)=>a===null||b===null?a===b:a.every((x,i)=>x===b[i]);
  const fetch=(p,q)=>p[q]??["stop"];
  function ref(p,s){if(s===null)return null;let [pc,a,b]=s,[op,y,z]=fetch(p,pc);switch(op){case"incA":return[y,a+1n,b];case"incB":return[y,a,b+1n];case"jump":return[y,a,b];case"decA":return a===0n?[z,a,b]:[y,a-1n,b];case"decB":return b===0n?[z,a,b]:[y,a,b-1n];case"stop":return null;default:throw Error(op)}}
  function compile([op,y,z]){switch(op){case"incA":return[["growA",y]];case"incB":return[["growB",y]];case"jump":return[["move",y]];case"decA":return[["takeA",y],["emptyA",z]];case"decB":return[["takeB",y],["emptyB",z]];case"stop":return[];default:throw Error(op)}}
  function edge([op,q],[pc,a,b]){switch(op){case"growA":return[q,a+1n,b];case"growB":return[q,a,b+1n];case"move":return[q,a,b];case"takeA":return a===0n?null:[q,a-1n,b];case"takeB":return b===0n?null:[q,a,b-1n];case"emptyA":return a===0n?[q,a,b]:null;case"emptyB":return b===0n?[q,a,b]:null;default:throw Error(op)}}
  let spatialChecks=0;
  function laneA(op,a){switch(op){case"growA":return a+1n;case"takeA":return a===0n?null:a-1n;case"emptyA":return a===0n?0n:null;default:return a}}
  function laneB(op,b){switch(op){case"growB":return b+1n;case"takeB":return b===0n?null:b-1n;case"emptyB":return b===0n?0n:null;default:return b}}
  function spatial(e,s){const [op,q]=e, a=laneA(op,s[1]), b=laneB(op,s[2]);return a===null||b===null?null:[q,a,b]}
  function native(p,s){if(s===null)return null;for(const e of compile(fetch(p,s[0]))){const t=spatial(e,s);assert(same(t,edge(e,s)),"spatial lane assembly");spatialChecks++;if(t!==null)return t}return null}
  const inst=[["stop"]];for(let i=0;i<3;i++){for(const op of ["incA","incB","jump"])inst.push([op,i]);for(let j=0;j<3;j++)for(const op of ["decA","decB"])inst.push([op,i,j])}
  let configurations=0,halted=0,programs=0;
  for(const i of inst)for(const j of inst){const p=[i,j];programs++;for(let q=0;q<3;q++)for(let a=0n;a<8n;a++)for(let b=0n;b<8n;b++){const s=[q,a,b],r=ref(p,s),t=native(p,s);assert(same(r,t),"step mismatch");configurations++;if(t===null)halted++}}
  const cases=[{name:"growth",p:[["incA",0]],s:[0,0n,0n],n:10000,expect:[0,10000n,0n]},{name:"loop",p:[["jump",0]],s:[0,0n,0n],n:10000,expect:[0,0n,0n]},{name:"transfer",p:[["decA",1,2],["incB",0],["stop"]],s:[0,64n,0n],n:130,expect:null},{name:"stop",p:[["stop"]],s:[0,0n,0n],n:32,expect:null}];
  let historySteps=0,prefixChecks=0;const histories=[];
  for(const c of cases){let a=c.s,b=c.s,previous=[a],history=[a];for(let t=1;t<=c.n;t++){a=ref(c.p,a);b=native(c.p,b);assert(same(a,b),"history mismatch");history.push(b);historySteps++;if(t<=64||t===c.n){assert(history.slice(0,-1).length===t,"projection length");assert(same(history[t-1],previous[previous.length-1]),"prefix endpoint");prefixChecks++}previous=history.slice();}assert(same(a,c.expect),"terminal mismatch");histories.push({name:c.name,steps:c.n,endpoint:a===null?null:a.map(String)})}
  const wide=3n**256n;assert(same(native([["decA",1,2]],[0,wide,0n]),[1,wide-1n,0n]),"large counter");assert(same(native([["decA",1,2]],[0,0n,0n]),[2,0n,0n]),"zero guard");
  return {programs,configurations,halted,historySteps,prefixChecks,spatialChecks,largeCounterChecks:2,histories}
}
function checkCM2(){
  const ops=[["inc0"],["inc1"]];for(let q=0;q<4;q++)ops.push(["dec0",q],["dec1",q]);
  const same=(a,b)=>a===null||b===null?a===b:a.every((x,i)=>x===b[i]);
  const translate=(i,pc)=>i[0]==="inc0"?["growA",pc+1]:i[0]==="inc1"?["growB",pc+1]:i[0]==="dec0"?["takeA",i[1],"emptyA",pc+1]:["takeB",i[1],"emptyB",pc+1];
  function source(p,[pc,a,b]){const i=p[pc];if(!i)return null;switch(i[0]){case"inc0":return[pc+1,a+1n,b];case"inc1":return[pc+1,a,b+1n];case"dec0":return a===0n?[pc+1,a,b]:[i[1],a-1n,b];case"dec1":return b===0n?[pc+1,a,b]:[i[1],a,b-1n]}}
  function target(p,[pc,a,b]){const i=p[pc];if(!i)return null;for(let j=0;j<i.length;j+=2){const op=i[j],q=i[j+1];let x=a,y=b;switch(op){case"growA":x++;break;case"growB":y++;break;case"takeA":if(x===0n)continue;x--;break;case"takeB":if(y===0n)continue;y--;break;case"emptyA":if(x!==0n)continue;break;case"emptyB":if(y!==0n)continue;break}return[q,x,y]}return null}
  let programs=0,comparisons=0,halted=0;for(const a of ops)for(const b of ops)for(const c of ops){const p=[a,b,c],compiled=p.map(translate);programs++;for(let pc=0;pc<4;pc++)for(let x=0n;x<5n;x++)for(let y=0n;y<5n;y++){const s=[pc,x,y],r=source(p,s),t=target(compiled,s);if(!same(r,t))throw Error("CM2 mismatch");comparisons++;if(t===null)halted++}}
  return {programs,comparisons,halted}
}
console.log(JSON.stringify({history:check(),cm2:checkCM2()}, null, 2));
