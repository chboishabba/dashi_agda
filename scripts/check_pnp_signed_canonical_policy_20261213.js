'use strict';
// Original literal signed owner campaign, separate raw and prepared clocks.
function signedPolicyCampaign(D,C){
 const ck=(x,m)=>{if(!x)throw Error(m)},T=D.compile(true,false,true,true,true,true,true),P=D.compile(true,false,true,true,true,true);
 let seed=369184,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const v=i=>[2,i],neg=f=>[5,f],and=(a,b)=>[6,a,b],or=(a,b)=>[7,a,b],fold=xs=>xs.reduceRight((a,b)=>and(b,a)),taut=i=>or(v(i),neg(v(i))),contra=i=>and(v(i),neg(v(i)));
 const stats={sources:0,assignments:0,positive:0,empty:0,retainedPins:0,cutGates:0,mixedSources:0,partialProbes:0,seedTrials:0,rawControls:0,rawCaps:0,rawSteps:0,rawPolarity:0,rawPartial:0},controls=[];
 function source(f){let w=C.encode(f),Q=C.lower(w),V=Q.N.filter(n=>n.t===8),pins=D.unatePins(Q),cuts=D.complementCuts(Q),m=V.length-pins.size,trace=D.prefixTrace(Q,true,true,true),sat=false;
  for(let j=0;j<2**V.length;j++){let x=new Map(V.map((a,k)=>[a.label,j>>k&1])),y=new Map([...x,...pins]),a=Q.p.occ.map(i=>String(x.get(i))).join(""),b=Q.p.occ.map(i=>String(y.get(i))).join("");if(C.originalVerify(Q.p,a)){sat=true;ck(C.originalVerify(Q.p,b),"original witness monotonicity");ck(C.lift(Q,y)!==null,"original cover reopen")}stats.assignments++}
  ck(trace.found===sat&&trace.assignments<=2**m&&trace.visits+trace.assignments<=2**(m+1)-1,"mixed parameter bound");
  ck(trace.probes.length<=Q.cols.length*trace.visits&&trace.tries<=Q.cols.length*trace.assignments,"source event bound");
  stats.sources++;stats[sat?"positive":"empty"]++;stats.retainedPins+=pins.size;stats.cutGates+=cuts.size;stats.mixedSources+=m>0;stats.partialProbes+=trace.probes.length;stats.seedTrials+=trace.assignments;return {w,Q,sat,pins,cuts,trace}
 }
 function gen(d){if(!d||rnd(4)===0)return rnd(4)===0?[3+rnd(2)]:v(rnd(6));let t=5+rnd(3);return t===5?neg(gen(d-1)):[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<1600;i++){let f=gen(4),j=rnd(6);if(i%4===0)f=and(f,taut(j));if(i%7===0)f=or(f,contra(j));if(i%9===0)f=and(neg(v(j)),f);source(f)}
 const raw=[v(0),neg(v(0)),neg(neg(v(3))),contra(0),taut(2),and(neg(v(2)),v(1)),or(neg(v(1)),v(0)),and(taut(0),contra(1)),and(taut(0),neg(v(0))),and(neg(v(0)),taut(0)),or(neg(taut(1)),v(2)),and(or(v(0),v(1)),and(or(neg(v(0)),neg(v(1))),neg(v(0))))];
 for(const f of raw){let a=source(f),r=D.run(T,a.w,1e8,true);ck(r.status===(a.sat?"WITNESS":"EMPTY"),"raw signed exact");let p=D.run(T,a.w,r.steps,false);ck(p.status===r.status&&p.out===r.out&&p.steps===r.steps,"raw passive");ck(D.run(T,a.w,r.steps-1,false).status==="UNKNOWN","raw exact cap");stats.rawControls++;stats.rawCaps++;stats.rawSteps+=r.steps;stats.rawPolarity+=r.polClock;stats.rawPartial+=r.partialProbes;controls.push({bits:a.w.length,pins:[...a.pins],cuts:[...a.cuts],status:r.status,steps:r.steps,polarity:r.polClock,partial:r.partialProbes})}
 const families=[];
 for(let n of [1,2,3,4,6,8,12,16,32]){
  let F=fold(Array.from({length:n},(_,i)=>and(neg(v(i)),neg(v(i))))),w=C.encode(F),Q=C.lower(w),a=D.prefixTrace(Q,true,true),b=D.prefixTrace(Q,true,true,true);ck(b.found&&b.assignments===1&&b.probes.length===0,"negative repeated collapse");let row={family:"negative",n,bits:w.length,oldSeeds:a.assignments,newSeeds:b.assignments,oldProbes:a.probes.length,newProbes:b.probes.length};
  if(n<=2){let x=D.run(P,w,1e8,true,true),y=D.run(T,w,1e8,true,true);ck(x.status==="WITNESS"&&y.status==="WITNESS"&&x.out===y.out,"prepared negative");row.preparedOld=x.steps;row.preparedNew=y.steps;let r=D.run(P,w,1e8),s=D.run(T,w,1e8);ck(r.status==="WITNESS"&&s.status==="WITNESS"&&r.out===s.out,"raw negative");row.rawOld=r.steps;row.rawNew=s.steps;row.polarity=s.polClock}
  families.push(row);
  F=fold([...Array.from({length:n},(_,i)=>taut(i)),contra(n)]);w=C.encode(F);Q=C.lower(w);a=n<=8?D.prefixTrace(Q,true,true):null;b=D.prefixTrace(Q,true,true,true);ck(!b.found&&b.assignments===1&&b.probes.length===0,"cancelled opposite collapse");row={family:"cancelled",n,bits:w.length,oldSeeds:a?.assignments,newSeeds:b.assignments,oldProbes:a?.probes.length,newProbes:b.probes.length};
  if(n<=2){let x=D.run(P,w,1e8,true,true),y=D.run(T,w,1e8,true,true);ck(x.status==="EMPTY"&&y.status==="EMPTY","prepared cancel");row.preparedOld=x.steps;row.preparedNew=y.steps}
  families.push(row)
 }
 const oldFamilies=[];for(let n of [1,2,4,8,16,32]){
  let F=fold(Array.from({length:n},(_,i)=>v(i))),Q=C.lower(C.encode(F)),a=D.prefixTrace(Q,true,true,true);ck(a.found&&a.assignments===1,"original conjunction");
  F=or(taut(0),fold(Array.from({length:n},(_,i)=>taut(i+1))));Q=C.lower(C.encode(F));a=D.prefixTrace(Q,true,true,true);ck(a.found&&a.assignments===1&&a.probes.length===0,"original delayed shared");
  oldFamilies.push({n,seeds:a.assignments,trials:a.tries})
 }
 const residual=[];for(let n of [1,2,3,4,5,6]){
  // Deliberately no direct complementary siblings: keep genuine mixed
  // polarity in the admission. This is a fixed-policy control, not S1.
  let F=fold([...Array.from({length:n},(_,i)=>or(v(i),or(neg(v(i)),[3]))),and(v(n),and(neg(v(n)),[4]))]),Q=C.lower(C.encode(F)),a=D.prefixTrace(Q,true,true,true);ck(!a.found&&D.unatePins(Q).size===0&&D.complementCuts(Q).size===0,"residual mixed control");residual.push({n,seeds:a.assignments,visits:a.visits,probes:a.probes.length})
 }
 return {stats,controls,families,oldFamilies,residual}
}
module.exports={signedPolicyCampaign};
if(require.main===module)console.log(JSON.stringify(signedPolicyCampaign(require('./check_pnp_canonical_dense_search_20261210.js'),require('./check_pnp_canonical_cook_cover_20261210.js')),null,2));
