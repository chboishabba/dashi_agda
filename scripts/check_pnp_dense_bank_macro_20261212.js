'use strict';
// Actual §155 global table on the §164 exclusive-owner wire.
function ownerTrace(R,groups,blocked=()=>false,forward=false){let events=[],all=(1n<<BigInt(R))-1n,tries=0,valid=0;
  function dfs(g,mask){for(let j=0;j<groups[g].length;j++){let b=groups[g][j],last=g===groups.length-1,deny=blocked(g,j),ok=!deny&&!(mask&b)&&(!last||(mask|b)===all),next=mask;
   // Actual speculative T pass retains old bit on a rejecting cell,
   // writes all other individually admitted row effects, then R restores.
   for(let r=0;r<R;r++){let k=1n<<BigInt(r),old=!!(mask&k),bit=!!(b&k),good=!deny&&!(old&&bit)&&(!last||old||bit);if(good){if(last)next&=~k;else if(bit)next|=k}}
   tries++;events.push({kind:"try",g,j,mask});events.push({kind:"check",g,j,mask:next,old:mask,ok});if(ok){valid++;if(last||(!forward||groups.slice(g+1).every((vs,k)=>vs.some((v,j)=>!blocked(g+1+k,j)&&!((mask|b)&v))))&&dfs(g+1,mask|b))return true}events.push({kind:"restore",g,j,mask});
  }return false}
  let found=dfs(0,0n);return {events,found,tries,valid}
 }
function denseBankAudit(M){
 const ck=(x,m)=>{if(!x)throw Error(m)},T=M.compile(false,false);
 // Exact §164 wire restriction: one real alternative per owner, all
 // rows retained until final owner. No skip, no supplied witness.
 function wire(R,groups){let tape=["H",...Array(R).fill("B/0/0"),"I"],at=[],owners=[];
  for(let g=0;g<groups.length;g++){owners.push(tape.length);tape.push("G0");let A=[];for(let c of groups[g]){A.push(tape.length);tape.push("A0");for(let r=0;r<R;r++){let bit=Number(c>>BigInt(r)&1n),last=g===groups.length-1;tape.push("D/"+(last?(bit?1:3):(bit?2:7))+"/0/0")}}at.push(A)}tape.push("E");return {tape,at,owners}}

 function run(R,groups,cap=1e8,audit=true){let Q=wire(R,groups),t=Q.tape.slice(),E=ownerTrace(R,groups),h=0,q=T.entry,steps=0,ei=0,tryStart=-1,restoreStart=-1,tries=0,restores=0,checks=0,clock=0,navigation=0;
  const bank=()=>{let b=0n;for(let r=0;r<R;r++){ck(/^B\/[01]\/0$/.test(t[1+r]),"clean bank");if(t[1+r][2]==="1")b|=1n<<BigInt(r)}return b};
  const event=(kind)=>{const e=E.events[ei++];ck(e&&e.kind===kind&&Q.at[e.g][e.j]===h&&bank()===e.mask,"original DFS boundary "+JSON.stringify({kind,h,q,ei}));return e};
  while(!["DONE","EMPTY","FAULT"].includes(q)&&steps<cap){const s=t[h];if(q==="find"&&s==="A0"){tries++;if(audit){event("try");tryStart=steps}}
   if(q.startsWith("endAlt/T/")&&s==="A1"){checks++;if(audit){let e=event("check"),dt=steps-tryStart,want=2*(R+1)*(h+1);ck((q==="endAlt/T/0")===e.ok,"check outcome");ck(dt===want,"exact T clock "+dt+" "+want);clock+=dt;
    for(let r=0;r<R;r++){let d=t[h+1+r].split("/");ck(d[2]===String(Number(e.old>>BigInt(r)&1n))&&d[3]==="0","saved original bank")}
   }}
   if(q==="home/R/0"){if(restoreStart<0)restoreStart=steps}
   if(q==="endAlt/R/0"&&s==="A1"){restores++;if(audit){event("restore");let dt=steps-restoreStart,want=2*(R+1)*(h+1)-1;ck(dt===want,"exact R clock "+dt+" "+want);clock+=dt;for(let r=0;r<R;r++)ck(t[h+1+r].endsWith("/0/0"),"clean saved bank")}restoreStart=-1}
   const a=T.rules.get(q+"|"+s);ck(a,"table rule");t[h]=a[1];q=a[0];h+=a[2];steps++;ck(h>=0&&h<t.length,"span");
  }
  if(q==="FAULT")throw Error("fault");
  if(q!=="DONE"&&q!=="EMPTY")return {status:"UNKNOWN",steps};
  if(audit){ck(ei===E.events.length&&E.found===(q==="DONE"),"complete original event trace");navigation=steps-clock;ck(navigation>=0&&navigation<=8*t.length*(tries+1),"navigation bound");ck(steps<=12*(R+1)*(t.length+1)*(tries+1),"whole acquisition envelope");
   if(q==="DONE"){ck(bank()===0n,"final clear");for(let g=0;g<groups.length;g++)ck(Q.at[g].filter(a=>t[a]==="A1").length===1,"original owner");}
   else{ck(bank()===0n,"empty rollback");for(let g=0;g<groups.length;g++){ck(t[Q.owners[g]]==="G0"&&Q.at[g].every(a=>t[a]==="A0"),"root restore");}}
  }
  return {status:q==="DONE"?"WITNESS":"EMPTY",steps,tries,checks,restores,clock,navigation,cells:t.length}
 }
 let seed=369179,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},stats={cases:0,positive:0,empty:0,tries:0,checks:0,restores:0,steps:0,clock:0,navigation:0,caps:0,assignments:0},examples=[];
 for(let t=0;t<350;t++){
  let G=1+rnd(5),R=G+1+rnd(4),groups=Array.from({length:G},(_,g)=>Array.from({length:1+rnd(3)},()=>1n<<BigInt(g)|BigInt(rnd(1<<(R-G)))<<BigInt(G)));
  let z=run(R,groups),want=false;function independent(g,counts){if(g===G){stats.assignments++;if(counts.every(x=>x===1))want=true;return}for(let m of groups[g])independent(g+1,counts.map((x,r)=>x+Number(m>>BigInt(r)&1n)))}independent(0,Array(R).fill(0));
  ck((z.status==="WITNESS")===want,"independent source truth");let a=run(R,groups,z.steps-1,false),b=run(R,groups,z.steps,false);ck(a.status==="UNKNOWN"&&b.status===z.status,"cap");stats.caps++;stats.cases++;stats[want?"positive":"empty"]++;for(let k of ["tries","checks","restores","steps","clock","navigation"])stats[k]+=z[k];
  if(examples.length<2&&z.restores>0)examples.push({R,groups:groups.map(a=>a.map(String)),...z})
 }
 return {stats,examples}
}
if(require.main===module)console.log(JSON.stringify(denseBankAudit(require('./check_pnp_fixed_owner_tape_20261210.js')),null,2));
function rootGuardCampaign(D,C){
 const ck=(x,m)=>{if(!x)throw Error(m)},old=D.compile(false),guard=D.compile(true),results=[];
 for(let n=1;n<=10;n++){
  let F=[2,n-1];for(let i=n-2;i>=0;i--)F=[6,[2,i],F];const w=C.encode(F),Q=C.lower(w),groups=Q.N.map(o=>Q.cols.filter((_,v)=>Q.meta[v].node===o.id)),root=Q.meta.filter(m=>m.node===0);
  let a=ownerTrace(Q.rows,groups),b=ownerTrace(Q.rows,groups,(g,j)=>g===0&&root[j].out===0),af=a.events.filter(e=>e.kind==="try"&&e.g===groups.length-1).length,bf=b.events.filter(e=>e.kind==="try"&&e.g===groups.length-1).length;
  ck(a.found&&b.found&&af===2**n&&bf===1&&b.tries===8*n-3&&2*w.length===3*n*n+15*n-6,"conjunction trace");
  let row={n,bits:w.length,oldTrials:a.tries,newTrials:b.tries,oldFinal:af,newFinal:bf};
  if(n<=4){let x=D.run(old,w,1e8),y=D.run(guard,w,1e8);ck(x.status==="WITNESS"&&y.status==="WITNESS"&&x.out==="1".repeat(n)&&x.out===y.out&&x.trialCount===a.tries&&y.trialCount===b.tries,"literal conjunction");row.oldSteps=x.steps;row.newSteps=y.steps;}
  results.push(row)
 }
 return results
}
function sharedDelayCampaign(D,C,A={ownerTrace}){
 const ck=(x,m)=>{if(!x)throw Error(m)},taut=i=>[7,[2,i],[5,[2,i]]],out=[];
 for(let n=1;n<=7;n++){
  let G=taut(n);for(let j=n-1;j>=1;j--)G=[6,taut(j),G];let w=C.encode([7,taut(0),G]),Q=C.lower(w),groups=Q.N.map(o=>Q.cols.filter((_,v)=>Q.meta[v].node===o.id)),root=Q.meta.filter(m=>m.node===0),shared=Q.N.findIndex(o=>o.t===8&&o.label===0);
  ck(w.length===3*n*n+24*n+18&&shared>0,"original encoding");
  let z=A.ownerTrace(Q.rows,groups,(g,j)=>g===0&&root[j].out===0),start=z.events.findIndex(e=>e.kind==="try"&&e.g===0&&e.j===1),end=z.events.findIndex((e,i)=>i>start&&e.kind==="try"&&e.g===0&&e.j===2);
  ck(start>=0&&end>start&&z.found,"root order");let a=z.events.slice(start,end).filter(e=>e.kind==="check"&&e.g===shared);ck(a.length===2*3**n&&a.every(e=>!e.ok),"delayed shared owner");
  let row={n,L:w.length,failedFirstShared:a.length,totalTrials:z.tries};
  if(n===1){let p=D.run(D.compile(true),w,1e8);ck(p.status==="WITNESS"&&p.trialCount===z.tries,"literal shared delay");row.literalSteps=p.steps;row.literalTrials=p.trialCount}
  out.push(row)
 }
 return out
}
module.exports={denseBankAudit,ownerTrace,rootGuardCampaign,sharedDelayCampaign};
