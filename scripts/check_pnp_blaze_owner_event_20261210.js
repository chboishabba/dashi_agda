// §154: bounded source-specialized owner-event lowering to the actual
// Blaze common CFG grammar. The dynamic mask is read at run time.
// Not a uniform SAT SearchCode, native literal clock or whole solver.
"use strict";
const ck=(p,m)=>{if(!p)throw Error(m)},bit=j=>1n<<BigInt(j);
function compileEvent(rows,cols,g,before,v){
 ck(Number.isSafeInteger(rows)&&rows>=1&&rows<=4095,"row capacity");
 const all=(1n<<BigInt(rows))-1n,keep=BigInt(g.keep),ret=BigInt(g.ret),p=bit(g.j);
 ck((keep|ret)===before&&!(keep&ret)&&!(before&~all)&&!!(before&p),"scope");
 ck(v===-1||g.vs.includes(v),"original owner alternative");
 const u=v===-1?0n:cols[v];ck(!(u&~before)&&(v===-1||!!(u&p)),"support");
 // First test all guards, then commit writes. A refusal leaves
 // the original argument registers unchanged (result register is 0).
 const tests=new Map();let impossible=false;
 function guard(j,b){if(tests.has(j)&&tests.get(j)!==b)impossible=true;tests.set(j,b)}
 for(let j=0;j<rows;j++){
  const b=bit(j);if(!(before&b))guard(j,0);
  if(u&b)guard(j,0);
  if((ret&b)&&!(u&b))guard(j,1)
 }
 guard(g.j,v===-1?1:0);
 const G={registers:rows+1,memory:0,args:rows,entry:0,rows:[],origins:[]};
 const edge=target=>({target,phi:[]}),emit=(op,dst,a,literal,yes,no,origin)=>{const id=G.rows.length;G.rows.push({op,dst,a,b:0,literal,yes:edge(yes),no:edge(no)});G.origins.push(origin);return id};
 const failed=[];
 if(impossible)failed.push([emit("jump",0,0,0,0,0,"owner impossible"),"yes"]);
 for(const [j,b] of tests){const id=G.rows.length;emit("branchZero",0,j+1,0,id+1,id+1,"guard original row "+j);failed.push([id,b?"yes":"no"])}
 for(let j=0;j<rows;j++){const b=bit(j);if(!(keep&b)||u&b){let i=G.rows.length;emit("constant",j+1,0,Number(!!(keep&b&&u&b)),i+1,i+1,"commit original row "+j)}}
 let i=G.rows.length;emit("constant",0,0,1,i+1,i+1,"accept original event");i++;emit("halt",0,0,0,i,i,"accepted source boundary");
 const fail=G.rows.length;emit("halt",0,0,0,fail,fail,"refused source boundary");
 for(const [j,e] of failed)G.rows[j][e]=edge(fail);
 ck(G.rows.length<=10000,"CFG row capacity");return G
}
function expected(mask,cols,g,before,v){
 const u=v===-1?0n:cols[v],p=bit(g.j),ret=BigInt(g.ret),keep=BigInt(g.keep);
 const ok=!(mask&~before)&&!!(mask&p)===(v===-1)&&!(mask&u)&&!(ret&~(mask|u));
 return {ok,mask:ok?(mask|u)&keep:mask}
}
function campaign(C,D){
 let checked=0,accept=0,reject=0,steps=0,programs=0,actualArcs=0;
 let seed=1543,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function check(G,rows,cols,g,before,v,mask){
  const input=Array.from({length:rows},(_,j)=>Number(!!(mask&bit(j)))),want=expected(mask,cols,g,before,v);
  const a=C.evaluate(G,input,G.rows.length+1),obs=C.sourceObservation(a);
  ck(obs.status==="halted"&&obs.registers[0]===Number(want.ok),"CFG event result");
  let got=0n;for(let j=0;j<rows;j++)if(obs.registers[j+1])got|=bit(j);
  ck(got===want.mask&&obs.effects.length===0&&obs.wraps.length===0&&obs.stack.length===0,"CFG event state");
  steps+=obs.source_steps;checked++;if(want.ok)accept++;else reject++;
 }
 for(let t=0;t<80;t++){
  const rows=2+rnd(5),cols=Array.from({length:1+rnd(8)},()=>BigInt(1+rnd((1<<rows)-1)));
  const z=D.liveFold(rows,cols,1000000,{history:true,order:"retire"});if(z.status!=="WITNESS")continue;
  let before=(1n<<BigInt(rows))-1n;
  for(let i=0;i<z.history.groups.length;i++){
   const g=z.history.groups[i],L=z.history.layers[i];
   for(let v of [-1,...g.vs]){
    const G=C.validate(compileEvent(rows,cols,g,before,v));programs++;
    for(let m=0n;m<1n<<BigInt(rows);m++)check(G,rows,cols,g,before,v,m)
   }
   for(let [a,v,b] of L.arcs){let m=BigInt(L.from[a]),want=expected(m,cols,g,before,v);ck(want.ok&&String(want.mask)===L.to[b],"actual archived arc");actualArcs++}
   before=BigInt(g.keep)
  }
 }
 for(let n of [3,6,9]){const a=D.coupled(n,2,[0,0]),z=D.liveFold(a.rows,a.cols,30000000,{history:true,order:"retire"});ck(z.status==="WITNESS","coupled");
  let before=(1n<<BigInt(a.rows))-1n;
  for(let i=0;i<z.history.groups.length;i++){const g=z.history.groups[i],L=z.history.layers[i],cache=new Map();
   for(const [p,v,b] of L.arcs){if(!cache.has(v)){cache.set(v,C.validate(compileEvent(a.rows,a.cols,g,before,v)));programs++}
    check(cache.get(v),a.rows,a.cols,g,before,v,BigInt(L.from[p]));
    ck(String(expected(BigInt(L.from[p]),a.cols,g,before,v).mask)===L.to[b],"actual coupled arc");actualArcs++
   }before=BigInt(g.keep)
  }
 }
 return {checked,accept,reject,steps,programs,actualArcs}
}
module.exports={compileEvent,expected,campaign};
if(require.main===module){const C=require(require("node:path").resolve(process.argv[2]));console.log(JSON.stringify(campaign(C,require("./check_pnp_ndim_boundary_fabric_20261210.js")),null,2))}
