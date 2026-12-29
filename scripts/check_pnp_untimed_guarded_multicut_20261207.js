'use strict';
// §91: finite ordered event histories without absolute timestamps.
// Classical crossing-sequence splicing (Hennie 1965), extended here
// to the original separate one-way input cursor and guarded multi-cut.
// Johl Brown / DASHI agent-assisted. Bounded differential model only.
function campaign(){
 const ck=(p,m)=>{if(!p)throw Error(m)},N=6,Q=8,A=3,T=32,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const bit=(x,i)=>x>>i&1,block=(cuts,h)=>cuts.filter(c=>h>c).length;
 let seed=32768,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let counts={machines:0,originalRuns:0,classes:0,pairs:0,hybrids:0,unequalTimes:0,unequalSegmentTimes:0,mixedClockOverruns:0,threeBlockHybrids:0,guardedReads:0,ownedReads:0,events:0,timeoutOrHighControls:0,maxResidenceClasses:0,maxResidenceOverruns:0,maxResidenceOverrun:0,maxResidenceTotal:0,maxDonorTotal:0,independentMaxChecks:0,minimumResidenceClasses:0,strictMixedMinima:0,thresholdChecks:0,exactClockHistograms:0,clockHistogramCells:0,productInputs:0,productAccepted:0,productLate:0,clockRectanglePartitions:0,clockRectangleCount:0,clockFoolingPairs:0,clockRectangleCells:0};
 function run(D,x,cap){
  let q=0,h=0,p=0,tape=new Map(),trace=[{q,h,p}];
  while(q>=0&&trace.length-1<cap){
   let [r,w,d,c]=D[q][tape.get(h)??2][p<N?bit(x,p):2];tape.set(h,w);q=r;h+=d;p+=+(c&&p<N);trace.push({q,h,p});
  }return {x,trace,time:trace.length-1,accept:q===-1}
 }
 function history(R,cuts){
  let events=[],segments=[],start=0,owner=block(cuts,0);
  for(let t=0;t<R.time;t++){
   let u=R.trace[t],v=R.trace[t+1],next=block(cuts,v.h);
   if(owner!==next){
    ck(Math.abs(owner-next)===1,"unit cut");
    events.push([next,v.q,v.h,v.p,v.p===N?2:bit(R.x,v.p)]);
    segments.push({owner,start,end:t+1});start=t+1;owner=next
   }
  }
  segments.push({owner,start,end:R.time});
  return {events,segments,key:JSON.stringify(events)}
 }
 function owners(events,cuts){
  return Array.from({length:N},(_,i)=>{
   let owner=block(cuts,0);for(const e of events)if(e[3]<=i)owner=e[0];return owner
  })
 }
 function splice(D,cuts,donors,H){
  const events=H[0].events,O=owners(events,cuts),guard=new Map(events.map(e=>[e[3],e[4]]));
  let z=0;for(let i=0;i<N;i++)z|=bit(donors[O[i]].x,i)<<i;
  let expected=0,lengths=[];
  for(let k=0;k<H[0].segments.length;k++){
   let owner=H[0].segments[k].owner,R=donors[owner],seg=H[owner].segments[k];ck(seg.owner===owner,"ordered itinerary");
   let len=seg.end-seg.start;expected+=len;lengths.push(len);
   for(let t=seg.start;t<seg.end;t++){
    const u=R.trace[t];if(u.p===N)continue;
    if(guard.has(u.p)){ck(bit(z,u.p)===guard.get(u.p),"boundary bit");counts.guardedReads++}
    else{ck(O[u.p]===owner,"receipt-only ownership");counts.ownedReads++}
    ck(bit(z,u.p)===bit(R.x,u.p),"donor input agreement")
   }
  }
  let Z=run(D,z,expected+1),J=history(Z,cuts);
  ck(Z.accept&&Z.time===expected&&eq(J.events,events),"actual untimed hybrid replay");
  ck(eq(J.segments.map(s=>s.end-s.start),lengths),"exact segment cost");
  counts.hybrids++;return {z,time:Z.time}
 }
 function test(D,cap=T){
  const runs=Array.from({length:1<<N},(_,x)=>run(D,x,cap));counts.machines++;counts.originalRuns+=runs.length;
  for(let R of runs){
   let cuts=Array.from({length:2*cap},(_,i)=>i-cap),H=history(R,cuts);
   ck(H.events.length===R.trace.slice(1).reduce((s,v,i)=>s+Math.abs(v.h-R.trace[i].h),0),"physical disjoint events");
   counts.events+=H.events.length
  }
  for(const cuts of [[-1],[0],[1],[-1,0],[0,1],[-1,0,1]]){
   let groups=new Map();
   for(const R of runs)if(R.accept){let h=history(R,cuts);if(!groups.has(h.key))groups.set(h.key,[]);groups.get(h.key).push({R,h})}
   counts.classes+=groups.size;
   for(const G of groups.values()){
    for(let i=0;i<G.length;i++)for(let j=0;j<G.length;j++){
     const X=G[i],Y=G[j];counts.pairs++;
     if(X.R.time!==Y.R.time)counts.unequalTimes++;
     if(!eq(X.h.segments.map(s=>s.end-s.start),Y.h.segments.map(s=>s.end-s.start)))counts.unequalSegmentTimes++;
     let ds=Array.from({length:cuts.length+1},(_,k)=>k%2?Y:X),es=Array.from({length:cuts.length+1},(_,k)=>k%2?X:Y);
     let Z=splice(D,cuts,ds.map(x=>x.R),ds.map(x=>x.h)),W=splice(D,cuts,es.map(x=>x.R),es.map(x=>x.h));
     ck(Z.time+W.time===X.R.time+Y.R.time,"complementary cost conservation");
     ck(Math.min(Z.time,W.time)<=cap,"one complementary hybrid within cap");
     for(const v of [Z,W])if(v.time>cap){counts.mixedClockOverruns++;ck(!run(D,v.z,cap).accept,"late hybrid not accepted at cap");counts.timeoutOrHighControls++}
    }

    // Entire residence profile of a block comes from ONE donor.
    // Maximize its total over all visits, not independently per visit.
    const costs=G.map(({h})=>{
     let c=Array(cuts.length+1).fill(0);for(const v of h.segments)c[v.owner]+=v.end-v.start;
     return c
    });
    // Distinct input restrictions, not donor multiplicity. All
    // guards are common to the history and each unguarded coordinate
    // has one block owner. Convolve exact regional cost histograms.
    const ownership=owners(G[0].h.events,cuts),guarded=new Set(G[0].h.events.map(e=>e[3]));
    const masks=Array.from({length:cuts.length+1},(_,b)=>ownership.reduce((m,o,i)=>o===b&&!guarded.has(i)?m|(1<<i):m,0));
    const tables=masks.map((mask,b)=>{
     let map=new Map();for(let k=0;k<G.length;k++){
      let key=G[k].R.x&mask,old=map.get(key);
      if(old)ck(old.cost===costs[k][b],"regional cost depends only on owned input");
      else map.set(key,{cost:costs[k][b],donor:k});
     }return [...map.values()];
    });
    let hist=new Map([[0,1n]]);for(let table of tables){
     let next=new Map();for(let [t,n] of hist)for(let row of table)next.set(t+row.cost,(next.get(t+row.cost)||0n)+n);
     hist=next;
    }
    let actual=new Map(),seen=new Set(),selection=Array(tables.length);
    function enumerate(b,t){if(b===tables.length){
     let z=splice(D,cuts,selection.map(i=>G[i].R),selection.map(i=>G[i].h));
     ck(z.time===t&&!seen.has(z.z),"unique owned-input product");
     seen.add(z.z);actual.set(t,(actual.get(t)||0n)+1n);
     ck(run(D,z.z,cap).accept===(t<=cap),"literal clock histogram classification");
     return;
    }
    for(let row of tables[b]){selection[b]=row.donor;enumerate(b+1,t+row.cost);}
    }
    enumerate(0,0);
    ck(hist.size===actual.size&&[...hist].every(([t,n])=>actual.get(t)===n),"exact residence histogram");
    let accepted=[...hist].reduce((n,[t,v])=>n+(t<=cap?v:0n),0n);
    ck(accepted===BigInt(G.length),"exact exhaustive timed class count");
    counts.exactClockHistograms++;counts.clockHistogramCells+=hist.size;
    counts.productInputs+=seen.size;counts.productAccepted+=Number(accepted);counts.productLate+=seen.size-Number(accepted);
    // Each bipartition of actual regional restriction coordinates
    // has nested time-cap rows. Distinct nonempty rows give an
    // exact disjoint rectangle partition and a matching fooling set.
    function half(ids){let a=[{cost:0,ds:[]}];for(let i of ids){let next=[];for(let v of a)for(let r of tables[i])next.push({cost:v.cost+r.cost,ds:v.ds.concat(r.donor)});a=next}return a.sort((a,b)=>a.cost-b.cost)}
    for(let split=1;split<(1<<(tables.length-1));split++){
     let L=[],R=[];for(let b=0;b<tables.length;b++)((split>>b)&1?L:R).push(b);
     let ls=half(L),rs=half(R),classes=new Map();
     for(let l of ls){let n=rs.filter(r=>l.cost+r.cost<=cap).length;if(n){if(!classes.has(n))classes.set(n,[]);classes.get(n).push(l)}}
     let levels=[...classes.keys()].sort((a,b)=>a-b),sum=0n;
     for(let n of levels){sum+=BigInt(n)*BigInt(classes.get(n).length);for(let l of classes.get(n))for(let j=0;j<rs.length;j++){ck((j<n)===(l.cost+rs[j].cost<=cap),'exact nested clock rectangle');counts.clockRectangleCells++}}
     ck(sum===accepted,'clock rectangle partition covers exactly accepted class');
     for(let i=0;i<levels.length;i++)for(let j=i+1;j<levels.length;j++){let u=levels[i],v=levels[j],l=classes.get(u)[0],r=classes.get(v)[0];ck(l.cost+rs[u-1].cost<=cap&&r.cost+rs[v-1].cost<=cap&&l.cost+rs[v-1].cost>cap,'matching clock fooling set');counts.clockFoolingPairs++}
     counts.clockRectanglePartitions++;counts.clockRectangleCount+=levels.length;
    }
    const least=Array.from({length:cuts.length+1},(_,j)=>costs.reduce((i,c,k)=>c[j]<costs[i][j]?k:i,0));
    const minCost=least.reduce((v,i,j)=>v+costs[i][j],0);
    const fastest=splice(D,cuts,least.map(i=>G[i].R),least.map(i=>G[i].h));
    ck(fastest.time===minCost&&minCost<=cap,'independent regional minima');
    counts.minimumResidenceClasses++;if(minCost<Math.min(...G.map(x=>x.R.time)))counts.strictMixedMinima++;
    const best=Array.from({length:cuts.length+1},(_,j)=>costs.reduce((i,c,k)=>c[j]>costs[i][j]?k:i,0));
    const choice=best.map(i=>G[i]);
    const maxCost=best.reduce((v,i,j)=>v+costs[i][j],0);
    const worst=splice(D,cuts,choice.map(x=>x.R),choice.map(x=>x.h));
    ck(worst.time===maxCost,"independent regional maxima");
    // All combinations of two donors, not merely complements; the
    // computed maximum must dominate all bounded sample combinations.
    for(let k=0;k<Math.min(G.length,8);k++){
     let c=costs[k],d=costs[(k+1)%G.length];
     for(let mask=0;mask<1<<(cuts.length+1);mask++){
      let total=c.reduce((v,u,j)=>v+((mask>>j&1)?u:d[j]),0);
      ck(minCost<=total&&total<=maxCost,"exact donor cost interval");counts.independentMaxChecks++;
      if(k===0){const ds=Array.from({length:cuts.length+1},(_,j)=>(mask>>j&1)?G[k]:G[(k+1)%G.length]);let z=splice(D,cuts,ds.map(x=>x.R),ds.map(x=>x.h));ck(z.time===total&&run(D,z.z,cap).accept===(total<=cap),'actual additive clock sublevel');counts.thresholdChecks++}
     }
    }
    counts.maxResidenceClasses++;
    counts.maxResidenceTotal=Math.max(counts.maxResidenceTotal,maxCost);
    counts.maxDonorTotal=Math.max(counts.maxDonorTotal,...G.map(x=>x.R.time));
    if(maxCost>cap){
     const z=run(D,worst.z,cap);
     ck(!z.accept&&z.trace.at(-1).q>=0,"first halt overrun is actual timeout");
     counts.maxResidenceOverruns++;counts.maxResidenceOverrun=Math.max(counts.maxResidenceOverrun,maxCost-cap)
    }
    if(cuts.length>=2&&G.length>=3){
     const ds=Array.from({length:cuts.length+1},(_,k)=>G[k%G.length]);
     splice(D,cuts,ds.map(x=>x.R),ds.map(x=>x.h));counts.threeBlockHybrids++
    }
   }
  }
 }
 // Two independently variable dwell durations in different blocks.
 // Same untimed events and guard bits, different absolute timestamps.
 const dwell=Array.from({length:Q},(_,q)=>Array.from({length:A},()=>Array.from({length:A},(_,x)=>{
  switch(q){
   case 0:return x===1?[1,0,0,false]:[2,0,1,true];
   case 1:return [2,0,1,true];
   case 2:return [3,0,0,true];
   case 3:return x===1?[4,0,0,false]:[5,0,-1,true];
   case 4:return [5,0,-1,true];
   case 5:return [6,0,-1,true];
   case 6:return [-1,0,0,true];
   default:return [-2,0,0,false]
  }
 })));
 test(dwell,6);test(dwell,32);
 // Three visited blocks with reentry and cursor-stay observations.
 const sweep=Array.from({length:Q},(_,q)=>Array.from({length:A},()=>Array.from({length:A},(_,x)=>{
  const d=[1,1,-1,0,-1,1,-1,0][q];return [q===7?-1:q+1,x,d,q%2===1]
 })));
 test(sweep);
 for(let k=0;k<8;k++)test(Array.from({length:Q},()=>Array.from({length:A},()=>Array.from({length:A},()=>[rnd(Q+2)-2,rnd(A),rnd(3)-1,!!rnd(2)]))));
 ck(counts.unequalSegmentTimes>0&&counts.mixedClockOverruns>0&&counts.threeBlockHybrids>0&&counts.guardedReads>0&&counts.maxResidenceOverruns>0,"nonvacuous controls");
 return counts
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
