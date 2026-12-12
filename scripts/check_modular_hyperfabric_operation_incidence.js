#!/usr/bin/env node
"use strict";
// Synthetic supplied-operand arithmetic only.
function regression(){
  let checks=0;const ck=b=>{if(!b)throw Error("check "+checks);checks++};
  const center=(x,q)=>((x+q/2n)%q+q)%q-q/2n;
  const calc=(op,a,b)=>op===0?a+b:op===1?a*b:-a*b;
  function evaluate(g,q){const vals=[],receipts=[];for(const c of g){if("a"in c){vals.push(c.a);receipts.push(null)}else{const a=vals[c.l],b=vals[c.r],x=calc(c.op,a,b),r=center(x,q);vals.push(r);receipts.push({op:c.op,a,b,x,r,w:(x-r)/q});}}return {vals,receipts}}
  function expand(g,i,q){const c=g[i];return "a"in c?c.a:center(calc(c.op,expand(g,c.l,q),expand(g,c.r,q)),q)}
  function tags(g){return g.filter(c=>!("a"in c)).map(c=>c.op).reverse()}
  function reopen(g,ts){let k=ts.length;const result=g.map(c=>{if("a"in c)return c;if(k===0)throw Error("missing");return {...c,op:ts[--k]}});if(k!==0)throw Error("trailing");return result}
  for(const q of [5n,7n,11n,17n]){
    const h=q/2n;
    for(let a=-h;a<=h;a++)for(let b=-h;b<=h;b++)for(let op=0;op<3;op++){const x=calc(op,a,b),r=center(x,q);ck(x===r+q*((x-r)/q));ck(r>=-h&&r<=h);if(op===0)ck((x-r)/q>=-1n&&(x-r)/q<=1n)}
  }
  for(let a=-2n;a<=2n;a++)for(let b=-2n;b<=2n;b++)for(let c=-2n;c<=2n;c++)for(let d=-2n;d<=2n;d++){
    const g=[{a},{a:b},{a:c},{a:d},{l:0,r:2,op:1},{l:1,r:3,op:2},{l:0,r:3,op:1},{l:1,r:2,op:1},{l:4,r:5,op:0},{l:6,r:7,op:0}];
    const {vals,receipts}=evaluate(g,5n);
    ck(vals[8]===center(a*c-b*d,5n));ck(vals[9]===center(a*d+b*c,5n));
    for(let i=0;i<g.length;i++){ck(vals[i]===expand(g,i,5n));if(receipts[i]){const t=receipts[i];ck(t.x===t.r+5n*t.w)}}
    const ts=tags(g),raw=g.map(c=>"a"in c?c:{l:c.l,r:c.r});
    ck(tags(reopen(raw,ts)).join(",")===ts.join(","));
    for(const bad of [ts.slice(1),[0,...ts]]){let refused=false;try{reopen(raw,bad)}catch(e){refused=true}ck(refused)}
  }
  const graph=[{a:2n},{l:0,r:0,op:0}],a=evaluate(graph,5n).vals[1];
  graph[1].op=2;ck(a!==evaluate(graph,5n).vals[1]);
  return checks;
}
console.log("PASS",regression(),"assertions");
