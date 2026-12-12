#!/usr/bin/env node
"use strict";
const E=require("./math_tier_endpoint_optimisation.js");
function main(log){
 const A=(p,m)=>{if(!p)throw Error(m)},Z=0n,O=1n;let seed=0x91ac7de3;
 const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
 const mat=(m,n)=>Array.from({length:m},()=>Array.from({length:n},()=>BigInt(rand(9)-4)));
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]),sum=a=>a.reduce((x,y)=>x+y,Z),dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 let stats={matching:0,modular:0,matrix:0,game:0,lpUpdates:0,lpBounds:0,sat:0,controls:0},examples={};
 for(let n=0;n<=8;n++)for(let t=0;t<16;t++){
  let a=mat(n,n);if(n>1&&t%2===0)a=a.map(r=>r.map((v,j)=>j%2?r[j-1]:v));if(t%4===0)a=a.map((r,i)=>r.map((v,j)=>v*2n**BigInt(i+8)*3n**BigInt(j+5)));
  let ref=E.K.reachablePair(a,E.K.fresh());for(let mode of ["perm","det","both"]){let s=E.K.fresh(),c=E.matching(a,mode,s),p=E.K.reopen(c,s);A(eq(p,[mode==="det"?null:ref[0],mode==="perm"?null:ref[1]]),"matching");stats.matching++;for(let m of [7n,97n,1024n]){A(eq(E.matchingMod(c,m,s),p.map(x=>x===null?null:(x%m+m)%m)),"modular");stats.modular++}}
 }
 let a=Array.from({length:24},()=>Array(24).fill(2n)),s=E.K.fresh(),c=E.matching(a,"both",s),p=E.K.reopen(c,s),fac=O;for(let i=1n;i<=24n;i++)fac*=i;A(p[0]===fac*2n**24n&&p[1]===Z,"24 repeated columns");stats.matching++;examples.matching={n:24,states:s.states,mults:s.mults,modulus:97,absoluteBits:p[0].toString(2).length};
 for(let t=0;t<96;t++){let d=[1+rand(7),1+rand(7),1+rand(7),1+rand(7)],f=[mat(d[0],d[1]),mat(d[1],d[2]),mat(d[2],d[3])],q=1+rand(12),s=E.ledger(),ref=f.reduce((a,b)=>E.matmul(a,b,E.ledger())),plan=E.chainPlan(f,q,s);for(let j=0;j<q;j++){let v=mat(1,d[3])[0];A(eq(plan.apply(v),E.action(ref,v,E.ledger())),"chain");stats.matrix++}A(plan.reopen().every((r,i)=>eq(r,ref[i])),"chain reopen");stats.matrix++}
 let U=mat(16,2),V=mat(2,16),orig=E.matmul(U,V,E.ledger()),ms=E.ledger();let f=E.factoredSource(orig,U,V,ms);let plan=E.chainPlan(f,1,ms),v=mat(1,16)[0];A(eq(plan.apply(v),E.action(orig,v,E.ledger())),"rank factor");stats.matrix++;examples.matrix={mode:plan.mode,actionProducts:plan.deferred,materializedProducts:plan.materialized,validationAndPlanningWork:E.paid(ms)};
 let bad=orig.map(r=>r.slice());bad[0][0]+=O;try{E.factoredSource(bad,U,V,E.ledger());throw Error("accepted invalid factor")}catch(e){A(e.message==="invalid factor source","factor control");stats.controls++}
 function perm(q){let p=Array.from({length:q},(_,i)=>i);for(let i=q-1;i>0;i--){let j=rand(i+1);[p[i],p[j]]=[p[j],p[i]]}return p}
 for(let q=2;q<=4;q++)for(let t=0;t<32;t++){let n=6,es=Array.from({length:8},()=>{let part=rand(2)*3,u=part+rand(3),v=part+rand(3);return {u,v,w:BigInt(rand(11)-5),p:perm(q)}}),s=E.ledger(),r=E.uniqueGame(n,q,es,s),best=null;E.all(n,q,a=>{let v=sum(es.map(e=>e.p[a[e.u]]===a[e.v]?e.w:Z));if(best===null||v>best)best=v});A(r.value===best&&E.verifyGame(n,q,es,r,s),"game maximum");stats.game++;if(t===0){let bad={...r,value:r.value+O};A(!E.verifyGame(n,q,es,bad,E.ledger()),"game corruption");stats.controls++}if(q===4&&t===0)examples.game={fullAssignments:q**n,branchNodes:s.states,components:r.certs.length,paid:E.paid(s)}}
 for(let t=0;t<128;t++){let m=1+rand(5),n=1+rand(5),A0=mat(m,n),x=Array.from({length:n},()=>BigInt(rand(4))),y=Array.from({length:m},()=>BigInt(rand(4))),b=A0.map((r,i)=>dot(r,x)+BigInt(rand(5))),c=Array.from({length:n},(_,j)=>sum(A0.map((r,i)=>r[j]*y[i]))-BigInt(rand(5))),s=E.ledger(),p=E.lpStart(A0,b,c,x,y,s);let r=E.lpCheck(p,0n,s,true);A(r.status==="admitted"||r.status==="refine","initial feasible");stats.lpBounds++;
  for(let k=0;k<8;k++){let side=rand(2)?"x":"y",i=rand(p[side].length),d=BigInt(rand(5)-2);p=E.lpUpdate(p,side,i,d,s);let q=E.lpStart(A0,b,c,p.x,p.y,E.ledger());A(eq(p.sl,q.sl)&&eq(p.sr,q.sr)&&p.lo===q.lo&&p.hi===q.hi,"slack delta");stats.lpUpdates++}
  let bad={...p,sl:p.sl.map((x,i)=>i===0?x+O:x)};A(E.lpCheck(bad,0n,s,true).status==="invalid-ledger","corrupt slack");stats.controls++;
 }
 let ls=E.ledger(),lp=E.lpStart([[1n]],[9n],[2n],[0n],[2n],ls),rr=E.lpRefine(lp,0n,20,ls);A(rr.status==="admitted"&&rr.point.x[0]===9n&&rr.gap===0n,"refinement");stats.lpBounds++;examples.lp={rounds:rr.rounds,initialGap:"18",finalGap:rr.gap.toString(),paid:E.paid(ls)};
 let ids=[1n,2n,3n,4n,5n,10n**30n],ss=E.ledger(),engine=E.satEngine(ss);
 for(let t=0;t<600;t++){let cnf=Array.from({length:rand(10)},()=>Array.from({length:rand(5)},()=>ids[rand(ids.length)]*(rand(2)?O:-O))),ref=false;E.all(ids.length,2,a=>{if(cnf.every(c=>c.some(l=>Boolean(a[ids.indexOf(l<Z?-l:l)])===(l>Z))))ref=true});let w=engine.solve(cnf);A((w!==null)===ref,"SAT residual");stats.sat++}
 let residual=[[1n,2n],[-1n,2n],[1n,-2n]],before=ss.hits;for(let i=0;i<16;i++){A(engine.solve([[100n+BigInt(i)],...residual])!==null,"reusable fibre");stats.sat++}A(ss.hits>before,"cache reuse");stats.controls++;
 let tiny=E.satEngine(E.ledger(),{maxEntries:0,maxKeyChars:0,maxWitnessChars:0});A(tiny.solve([[1n],[-1n]])===null&&tiny.solve(residual)!==null&&tiny.cacheSize()===0,"zero cache");stats.controls++;
 examples.sat={hits:ss.hits,states:ss.states,keys:ss.peakKeyChars,witnesses:ss.peakWitnessChars,paid:E.paid(ss)};
 log(JSON.stringify({stats,examples}));
}
if(require.main===module)main(console.log);
module.exports=main;
