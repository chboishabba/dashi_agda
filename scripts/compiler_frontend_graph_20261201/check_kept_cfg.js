// Synthetic current printed-body regressions. Actual Blaze capture is a
// separate acceptance gate. No kernel/extraction or native C++ claim here.
const assert=require("node:assert/strict"),C=require("./cfg_wire"),L=require("./lower_kept_cfg");
const table="t0 Uint(U8)\n";
const body=`local _0: t0 return
local _1: t0 arg 0
local _2: t0 arg 1
const c0 = scalar 0xff: t0
bb0:
  switch copy _1 [0 -> bb2] else bb1
bb1:
  _2 = add(copy _2, copy _1) @1..3
  _1 = add(copy _1, const c0)
  goto bb0
bb2:
  _0 = copy _2
  return
`;
const g=L.lower(body,table);
let checks=0,refused=0;
for(let i=0;i<256;i++)for(const j of [0,1,127,255]){
 const x=C.evaluate(g,[i,j],2000);
 assert.equal(x.status,"halted");assert.equal(x.registers[0],(j+i*(i+1)/2)%256);checks++;
}
for(const bad of [
 body.replace("_0 = copy _2","_0 = copy _0"),
 body.replace("copy _1, const c0","move _1, copy _1"),
 body.replace("0 -> bb2","1 -> bb2"),body.replace("goto bb0","goto bb9"),
 body.replace("add(copy _2","checked add(copy _2"),body.replace("bb2:","bb2 cleanup:"),
 body.replace("return\n","dead _0\n  return\n")
]){assert.throws(()=>L.lower(bad,table));refused++}
module.exports={g,body,table};
// Exercise the shared source chart independently of a native executable.
// These are synthetic source/serialization tests, not captured host runs.
function checkObservationChart(){
 const edge=target=>({target,phi:[]});
 const row=(op,dst,a,b,literal,yes,no=0)=>({op,dst,a,b,literal,yes:edge(yes),no:edge(no)});
 const halt={registers:2,memory:0,args:1,entry:0,origins:["halt"],rows:[row("halt",0,0,0,0,0)]};
 const add={registers:3,memory:0,args:2,entry:0,origins:["add","halt"],rows:[row("checkedAdd",0,1,2,0,1),row("halt",0,0,0,0,0)]};
 const linked={registers:2,memory:1,args:1,entry:0,origins:["call","halt","ret"],rows:[row("callLocal",0,1,1,0,2,1),row("halt",0,0,0,0,1),row("ret",0,0,0,0,2)]};
 const nativeShape=s=>({...s,fault:s.fault??0,stack:(s.stack??[]).map(f=>({target:f.resume.target,phi:f.resume.phi,dst:f.dst,saved:f.saved,...(Object.hasOwn(f,"saved_memory")?{saved_memory:f.saved_memory}:{})}))});
 let haltChecks=0,guardedChecks=0,linkedChecks=0,negative=0,valuationWordChecks=0;
 for(let x=0;x<256;x++){
  for(let n=0;n<2;n++){const s=C.evaluate(halt,[x],n);assert.deepEqual(C.sourceObservation(s),C.sourceObservation(nativeShape(s),true));haltChecks++}
  for(let n=0;n<4;n++){const s=C.evaluate(linked,[x],n);assert.deepEqual(C.sourceObservation(s),C.sourceObservation(nativeShape(s),true));linkedChecks++}
  for(let y=0;y<256;y++){const s=C.evaluate(add,[x,y],2),t=C.sourceObservation(nativeShape(s),true);assert.deepEqual(t,C.sourceObservation(s));assert.equal(t.fault,x+y>255?8:0);guardedChecks++}
  let n=x,ds=[];while(n){let r=n%3;if(r===2)r=-1;ds.push(r);n=(n-r)/3}
  assert.deepEqual(C.valuationWords({lanes:[[],ds]},halt),{registers:[0,x],memory:[]});valuationWordChecks++;
 }
 const s=C.evaluate(add,[255,1],1);
 for(const bad of [()=>C.sourceObservation({...s,fault:0},true),()=>C.sourceObservation({...s,stack:undefined},true),()=>C.sourceObservation(C.evaluate(halt,[1],0),true),()=>C.valuationWords({lanes:[[],[2]]},halt)]){assert.throws(bad);negative++}
 const h=C.evaluate(linked,[42],1),v=nativeShape(h);v.stack[0].saved_memory=[1];
 assert.notDeepEqual(C.sourceObservation(v,true),C.sourceObservation(h));negative++;
 return {haltChecks,guardedChecks,linkedChecks,negative,valuationWordChecks,synthetic_observation_only:true};
}
if(require.main===module)console.log(JSON.stringify({checks,refused,synthetic_body_only:true,source_chart:checkObservationChart()}));
