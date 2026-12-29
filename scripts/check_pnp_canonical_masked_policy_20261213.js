'use strict';
function maskedCampaign(D,C){
 const ck=(x,m)=>{if(!x)throw Error(m)},T=D.compile(true,false,true,true,true,true,true,true),P=D.compile(true,false,true,true,true,true,true);
 const v=i=>[2,i],not=a=>[5,a],and=(a,b)=>[6,a,b],or=(a,b)=>[7,a,b],fold=xs=>xs.reduceRight((a,b)=>and(b,a)),taut=i=>or(v(i),or(not(v(i)),[3])),contra=i=>and(v(i),and(not(v(i)),[4]));
 let seed=369185,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},o={sources:0,assignments:0,cutChecks:0,pinChecks:0,addedCuts:0,raw:[],families:[],mixed:[]};
 function check(F){let w=C.encode(F),Q=C.lower(w),vars=Q.N.filter(n=>n.t===8),cuts=D.complementCuts(Q,true),pins=D.unatePins(Q,true),tr=D.prefixTrace(Q,true,true,true,true),sat=false;
  const evalAt=(i,x)=>{let n=Q.p.nodes[i],a=n.kids.map(j=>evalAt(j,x));return n.t===2?x.get(n.label):n.t===3?0:n.t===4?1:n.t===5?1-a[0]:n.t===6?a[0]&a[1]:a[0]|a[1]};
  for(let a=0;a<2**vars.length;a++){let x=new Map(vars.map((n,j)=>[n.label,a>>j&1]));for(let [i,z] of cuts){ck(evalAt(i,x)===z,"constant identity");o.cutChecks++}if(evalAt(Q.p.root,x)){sat=true;ck(C.lift(Q,new Map([...x,...pins]))!==null,"original pinned lift");o.pinChecks++}o.assignments++}
  ck(tr.found===sat,"original truth");o.sources++;o.addedCuts+=cuts.size-D.complementCuts(Q).size;return {w,Q,tr,sat}
 }
 function gen(d){if(!d||rnd(4)===0)return rnd(4)===0?[3+rnd(2)]:v(rnd(5));let t=5+rnd(3);return t===5?not(gen(d-1)):[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<1200;i++){let f=gen(4),j=rnd(5);if(i%3===0)f=and(f,taut(j));if(i%5===0)f=or(f,contra(j));if(i%7===0)f=or(not(v(j)),and(v(j),[4]));check(f)}
 for(let F of [taut(0),contra(0),or(not(v(0)),and(v(0),[4])),and(not(v(0)),or(v(0),[3])),or(v(0),and(not(v(0)),[3])),and(v(0),or(not(v(1)),[3])),and(taut(0),not(v(0))),and(taut(0),contra(1))]){
 let a=check(F),z=D.run(T,a.w,1e8),p=D.run(T,a.w,z.steps,false);ck(z.status===(a.sat?"WITNESS":"EMPTY")&&p.status===z.status&&p.out===z.out&&D.run(T,a.w,z.steps-1,false).status==="UNKNOWN","raw masked");o.raw.push({bits:a.w.length,status:z.status,steps:z.steps,polarity:z.polClock,probes:z.partialProbes});
 }
 for(let n of [1,2,3,4,6,8,16,32]){let F=fold([...Array.from({length:n},(_,i)=>taut(i)),contra(n)]),w=C.encode(F),Q=C.lower(w),a=n<=8?D.prefixTrace(Q,true,true,true):null,z=D.prefixTrace(Q,true,true,true,true);ck(!z.found&&z.assignments===1&&z.probes.length===0,"masked family");let row={n,oldSeeds:a?.assignments,newSeeds:z.assignments,oldProbes:a?.probes.length,newProbes:z.probes.length};if(n===1){let x=D.run(P,w,1e8,true,true),y=D.run(T,w,1e8,true,true);ck(x.status==="EMPTY"&&y.status==="EMPTY","prepared masked");row.oldSteps=x.steps;row.newSteps=y.steps}o.families.push(row)}
 for(let F of [and(or(v(0),v(1)),and(or(not(v(0)),not(v(1))),not(v(0)))),and(or(v(0),v(1)),and(or(not(v(0)),not(v(1))),not(v(1))))]){
  let w=C.encode(F),x=D.run(P,w,1e8,true,true),y=D.run(T,w,1e8,true,true);ck(x.status==="WITNESS"&&y.status===x.status&&y.out===x.out&&y.partialProbes===x.partialProbes&&y.steps<=x.steps,"abort replay");o.mixed.push({old:x.steps,new:y.steps,probes:y.partialProbes,oldMacro:x.partialMacro,newMacro:y.partialMacro})
 }return o
}
module.exports={maskedCampaign};
if(require.main===module)console.log(JSON.stringify(maskedCampaign(require('./check_pnp_canonical_dense_search_20261210.js'),require('./check_pnp_canonical_cook_cover_20261210.js')),null,2));
