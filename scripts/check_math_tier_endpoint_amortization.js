#!/usr/bin/env node
"use strict";
const E=require("./math_tier_endpoint_optimisation.js");
function main(log){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 // Repeated residual with unrelated forced source observations. Charge
 // all canonicalization and reopening on both cache and no-cache paths.
 // Residual has no unit clauses initially; both signs of a switch appear.
 const core=[[1n,2n],[-1n,2n],[1n,-2n],[3n,4n],[-3n,4n],[3n,-4n]];
 const impossible=[[1n,2n],[-1n,2n],[1n,-2n],[-1n,-2n]];
 const queries=Array.from({length:128},(_,i)=>[[1000n+BigInt(i)],...(i%2?impossible:core)]);
 let rows=[];
 for(let cap of [0,1,16,4096]){
  let s=E.ledger(),engine=E.satEngine(s,{maxEntries:cap});
  let answers=queries.map(q=>engine.solve(q)!==null);
  assert(answers.every((v,i)=>v===(i%2===0)),"cache answer");
  rows.push({cap,answers:answers.length,work:E.paid(s),...s})
 }
 // Independent graph certificate tamper: delete a whole branch, not
 // merely corrupt the claimed optimum. Source witness must still replay.
 let es=[{u:0,v:1,p:[1,0],w:3n},{u:1,v:2,p:[0,1],w:-2n},{u:0,v:2,p:[0,1],w:1n}];
 let r=E.uniqueGame(3,2,es,E.ledger());assert(E.verifyGame(3,2,es,r,E.ledger()),"valid game");
 let cert=r.certs[0],bad={...r,certs:[{...cert,tree:{children:cert.tree.children.slice(1)}}]};
 assert(!E.verifyGame(3,2,es,bad,E.ledger()),"missing branch");
 log(JSON.stringify({rows,controls:2}));
}
if(require.main===module)main(console.log);
module.exports=main;
