'use strict';
// Johl Brown / DASHI, agent-assisted. Rooted monotone original payments.
// Reuses source/replay contract of bidi partition synthesis; rooted trade,
// blocker transport and exact requirement branch cover. Classical CSP
// support consistency and memoized search; no universal discovery claim.
function rootedMeet(S,X,h,cap=2000000,opt={},externalPay=()=>{}){
 const ck=(x,m)=>{if(!x)throw Error(m)},STOP=Symbol(),{n,C,post}=S,m=C.length,W=1+Math.ceil((n+m)/32),bit=i=>1n<<BigInt(i);
 let work=0,nodes=0,pruned=0,passes=0,hits=0,forced=0,branches=0,peak=0,closed=0,splits=0,irrelevant=0;
 const pay=(v=1)=>{if(v>cap-work)throw STOP;externalPay(v);work+=v};
 const out=(status,e={})=>({status,work,nodes,pruned,passes,hits,forced,branches,peak,closed,splits,irrelevant,...e});
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isInteger(h)&&h>=0&&h<n,"root scope");pay(W*(n+m+1));let owner=new Int32Array(n).fill(-1),mask=C.map(c=>{let b=0n;for(let r of c){pay(W);b|=bit(r)}return b}),old=new Set(X),paid=0n;
  for(let i of X){pay(W);ck(i>=0&&i<m&&!(paid&mask[i]),"incumbent");paid|=mask[i];for(let r of C[i])owner[r]=i}ck(!(paid&bit(h)),"unpaid root");
  let postMask=post.map(a=>{let b=0n;for(let i of a){pay(W);b|=bit(i)}return b}),all=0n,conflict=[],debt=[],rb=new Map(),cb=new Map();
  for(let r=0;r<n;r++){pay(W);rb.set(bit(r),r)}
  for(let i=0;i<m;i++){pay(W);cb.set(bit(i),i);if(!old.has(i))all|=bit(i);let f=0n,d=0n;for(let r of C[i]){pay(W);f|=postMask[r];if(owner[r]>=0)d|=mask[owner[r]]}conflict.push(f);debt.push(d)}
  function bits(b,fn){while(b){pay(W);let k=b&-b;b^=k;if(fn(k)===false)return false}return true}
  // Candidate greatest fixed point: each forced original row must
  // have a compatible supporting candidate, or the candidate is impossible.
  function reduce(U,L,R){
   if(!opt.support)return L;
   let changed=true;
   while(changed){passes++;changed=false;
    bits(L,k=>{let i=cb.get(k);if(!(L&k))return;let owed=(debt[i]|R)&~(U|mask[i]),compatible=L&~conflict[i];
     let ok=bits(owed,b=>{pay(W);return Boolean(postMask[rb.get(b)]&compatible)});
     if(!ok){pay(W);L&=~k;pruned++;changed=true}
    });
   }return L;
  }
  const failed=new Set(),path=[];
  // Source-owned connected components of *future* footprint plus blocker debt.
  // Rows already paid by the introduced prefix are not live obligations.
  let scopes=null,scopePost=null;
  if(opt.factor){scopes=mask.map((b,i)=>{pay(W);return b|debt[i]});scopePost=Array(n).fill(0n);bits(all,k=>{let i=cb.get(k);bits(scopes[i],b=>{pay(W);scopePost[rb.get(b)]|=k})})}
  function components(U,R,L){let todo=R,G=[],used=0n;
   while(todo){let pending=todo&-todo,rows=0n,live=0n;while(pending){pay(W);let b=pending&-pending;pending^=b;if(rows&b)continue;rows|=b;let next=scopePost[rb.get(b)]&L&~live;live|=next;bits(next,k=>{pay(W);pending|=scopes[cb.get(k)]&~(U|rows)})}todo&=~rows;used|=live;G.push({R:R&rows,L:live})}
   bits(L&~used,()=>{irrelevant++});return G;
  }
  function remember(key){if(opt.memo!==false){pay(W);if(failed.size>=(opt.states??65536))throw STOP;failed.add(key);closed++}}
  function dfs(U,R,L){
   pay(W);nodes++;peak=Math.max(peak,path.length);
   if(!R)return true;
   const key=opt.factor?`${U}:${R}:${L}`:U; if(opt.memo!==false&&failed.has(key)){hits++;return false}
   L=reduce(U,L,R);
   if(opt.factor){let G=components(U,R,L);if(G.length>1){splits++;let start=path.length;
    for(const g of G)if(!dfs(U,g.R,g.L)){path.length=start;remember(key);return false}return true}
    L=G[0].L;
   }
   let options=0n,best=Infinity;
   bits(R,b=>{let p=postMask[rb.get(b)]&L,count=0;bits(p,()=>{count++});if(count<best){best=count;options=p}return best!==0});
   if(best===1)forced++;
   if(best>1&&Number.isFinite(best))branches++;
   let choices=[];bits(options,k=>{let i=cb.get(k),r=(R|debt[i])&~(U|mask[i]),size=0;bits(r,()=>{size++});choices.push({i,r,size})});
   choices.sort((a,b)=>{pay();return a.size-b.size||a.i-b.i});
   for(let {i,r} of choices){pay(W);path.push(i);if(dfs(U|mask[i],r,L&~conflict[i]))return true;path.pop()}
   remember(key);
   return false;
  }
  if(!dfs(0n,bit(h),all))return out("EMPTY");
  let U=0n,D=new Set();for(let i of path){pay(W);ck(!(U&mask[i]),"new overlap");U|=mask[i];for(let r of C[i])if(owner[r]>=0)D.add(owner[r])}
  let chosen=X.filter(i=>!D.has(i)).concat(path),V=0n;for(let i of chosen){pay(W);ck(!(V&mask[i]),"replay overlap");V|=mask[i]}
  ck((V&paid)===paid&&(V&bit(h))&&chosen.length>X.length,"productive original replay");
  return out("POINT",{introduced:path.slice(),removed:[...D],chosen,gain:chosen.length-X.length});
 }catch(e){if(e===STOP)return out("UNKNOWN");throw e}
}
function collectiveMeet(S,X,h,cap=2000000,opt={},externalPay=()=>{}){
 const CUBE=require("./check_pnp_cube_face_join_20261214.js"),{n,C}=S,m=C.length,W=1+Math.ceil((n+m)/32),bit=i=>1n<<BigInt(i),stop=Symbol(),ck=(x,m)=>{if(!x)throw Error(m)};
 let work=0,phase=0,joins=0,nodes=0,phaseTests=0,phaseForced=0,phaseReject=0,binaryCalls=0,binaryHits=0,binaryEmpty=0,frontierBranches=0,frontierDepth=0;
 const pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},out=(status,e={})=>({status,work,phase,joins,nodes,phaseTests,phaseForced,phaseReject,binaryCalls,binaryHits,binaryEmpty,frontierBranches,frontierDepth,...e});
 try{
  pay(W*(n+m+1));let P=0n,old=new Set(X),ids=C.map((_,i)=>i);
  for(let i of X){pay(W);ck(Number.isInteger(i)&&i>=0&&i<m,"incumbent id");for(let r of C[i]){pay(W);ck(!(P&bit(r)),"incumbent disjoint");P|=bit(r)}}
  ck(h>=0&&h<n&&!(P&bit(h)),"unpaid root");
  let required=P|bit(h);if(opt.allHoles)required=bit(n)-1n;
  let z=CUBE.cover(S,[ids],cap-work,{required,pins:opt.pins??[],defer:opt.defer?X:null,phasePull:opt.phasePull===true,binary:opt.binary===true,binaryFrontier:opt.binaryFrontier===true,pressure:opt.pressure!==false,phase:opt.phase!==false,memoStates:opt.states??65536},pay);
  phase=z.phase;joins=z.joins;nodes=z.nodes;phaseTests=z.phaseTests;phaseForced=z.phaseForced;phaseReject=z.phaseReject;binaryCalls=z.binaryCalls;binaryHits=z.binaryHits;binaryEmpty=z.binaryEmpty;frontierBranches=z.frontierBranches;frontierDepth=z.frontierDepth;
  if(z.status==="UNKNOWN")return out("UNKNOWN");if(z.status==="REFUSED")return out("EMPTY");
  let chosen=z.chosen,V=0n,selected=new Set(chosen),introduced=chosen.filter(i=>!old.has(i)),removed=X.filter(i=>!selected.has(i));pay(m+X.length+chosen.length);
  for(let i of chosen)for(let r of C[i]){pay(W);ck(!(V&bit(r)),"collective replay overlap");V|=bit(r)}
  ck((V&required)===required&&chosen.length>X.length,"collective replay progress");
  for(let i of opt.pins??[]){pay();ck(selected.has(i),"original pin replay")}
  return out("POINT",{chosen,introduced,removed,gain:chosen.length-X.length});
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}
function campaign(){
 let seed=3691412,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},ck=(x,m)=>{if(!x)throw Error(m)},stats={sources:0,queries:0,subsets:0,inhabited:0,empty:0,caps:0,pruned:0,cacheHits:0,factorQueries:0,factorCaps:0,factorSplits:0,factorIrrelevant:0,collectiveQueries:0,collectiveCaps:0,collectivePhase:0,collectivePins:0,deferQueries:0,deferCaps:0,phaseQueries:0,phaseCaps:0,phaseTests:0,phaseForced:0,phaseReject:0,binaryQueries:0,binaryCaps:0,binaryCalls:0,binaryHits:0,binaryEmpty:0,frontierQueries:0,frontierCaps:0,frontierBranches:0,frontierDepth:0},bit=i=>1n<<BigInt(i);
 function source(n,C){let post=Array.from({length:n},()=>[]);C.forEach((c,i)=>c.forEach(r=>post[r].push(i)));return {n,C,post}}
 for(let t=0;t<600;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=source(n,C),X=[],U=0n,M=C.map(c=>c.reduce((a,r)=>a|bit(r),0n));for(let i=0;i<m;i++)if(rnd(2)&&!(U&M[i])){X.push(i);U|=M[i]}
  let H=Array.from({length:n},(_,i)=>i).filter(i=>!(U&bit(i))),valid=0n;for(let x=0;x<2**m;x++){let V=0n,ok=true;for(let i=0;i<m;i++)if(x>>i&1){if(V&M[i]){ok=false;break}V|=M[i]}stats.subsets++;if(ok&&(V&U)===U)valid|=V}
  for(let h of H){let expected=Boolean(valid&bit(h)),a=rootedMeet(S,X,h,1e7,{support:false,memo:false}),b=rootedMeet(S,X,h,1e7,{support:true});ck(a.status===(expected?"POINT":"EMPTY")&&b.status===a.status,"rooted oracle");ck(rootedMeet(S,X,h,b.work-1,{support:true}).status==="UNKNOWN","cap");stats.queries++;stats.inhabited+=Number(expected);stats.empty+=Number(!expected);stats.caps++;stats.pruned+=b.pruned;stats.cacheHits+=b.hits;let f=rootedMeet(S,X,h,1e7,{support:true,factor:true});ck(f.status===a.status,"factor oracle");ck(rootedMeet(S,X,h,f.work-1,{support:true,factor:true}).status==="UNKNOWN","factor cap");stats.factorQueries++;stats.factorCaps++;stats.factorSplits+=f.splits;stats.factorIrrelevant+=f.irrelevant;let g=collectiveMeet(S,X,h,1e7);ck(g.status===a.status,'collective oracle');ck(collectiveMeet(S,X,h,g.work-1).status==='UNKNOWN','collective cap');stats.collectiveQueries++;stats.collectiveCaps++;stats.collectivePhase+=g.phase;let j=(t+h)%m,p=collectiveMeet(S,X,h,1e7,{pins:[j]});let has=false;for(let x=0;x<2**m;x++){if(!(x>>j&1))continue;let V=0n,ok=true;for(let i=0;i<m;i++)if(x>>i&1){if(V&M[i]){ok=false;break}V|=M[i]}if(ok&&(V&U)===U&&(V&bit(h))){has=true;break}}ck(p.status===(has?'POINT':'EMPTY'),'conditioned collective oracle');stats.collectivePins++;let d=collectiveMeet(S,X,h,1e7,{defer:true});ck(d.status===a.status,'defer oracle');ck(collectiveMeet(S,X,h,d.work-1,{defer:true}).status==='UNKNOWN','defer cap');stats.deferQueries++;stats.deferCaps++;let p2=collectiveMeet(S,X,h,1e7,{defer:true,phasePull:true});ck(p2.status===a.status,'collective phase oracle');ck(collectiveMeet(S,X,h,p2.work-1,{defer:true,phasePull:true}).status==='UNKNOWN','collective phase cap');stats.phaseQueries++;stats.phaseCaps++;stats.phaseTests+=p2.phaseTests;stats.phaseForced+=p2.phaseForced;stats.phaseReject+=p2.phaseReject;let b2=collectiveMeet(S,X,h,1e7,{defer:true,binary:true});ck(b2.status===a.status,'binary oracle');ck(collectiveMeet(S,X,h,b2.work-1,{defer:true,binary:true}).status==='UNKNOWN','binary cap');stats.binaryQueries++;stats.binaryCaps++;stats.binaryCalls+=b2.binaryCalls;stats.binaryHits+=b2.binaryHits;stats.binaryEmpty+=b2.binaryEmpty;let g2=collectiveMeet(S,X,h,1e7,{defer:true,binaryFrontier:true});ck(g2.status===a.status,'frontier oracle');ck(collectiveMeet(S,X,h,g2.work-1,{defer:true,binaryFrontier:true}).status==='UNKNOWN','frontier cap');stats.frontierQueries++;stats.frontierCaps++;stats.frontierBranches+=g2.frontierBranches;stats.frontierDepth=Math.max(stats.frontierDepth,g2.frontierDepth)}
  stats.sources++;
 }
 let chains=[];for(let k of [8,32,128,512]){let C=[],X=[];for(let i=0;i<k;i++){X.push(C.length);C.push([3*i,3*i+1,3*i+2])}C.push([3*k,3*k+1,0]);for(let i=0;i<k-1;i++)C.push([3*i+1,3*i+2,3*(i+1)]);C.push([3*(k-1)+1,3*(k-1)+2,3*k+2]);let S=source(3*k+3,C),z=rootedMeet(S,X,3*k,1e8,{support:false});ck(z.status==="POINT"&&z.removed.length===k&&z.gain===1,"chain");chains.push({k,work:z.work,nodes:z.nodes,forced:z.forced,gain:z.gain})}
 return {stats,chains};
}
function jointSupportCounterexample(){
 const C=[[0,1,2],[3,4,5],[2,4,6],[3,5,8],[0,1,5],[3,4,6]],X=[0,1],n=9,h=6,post=Array.from({length:n},()=>[]);C.forEach((c,i)=>c.forEach(r=>post[r].push(i)));
 const z=rootedMeet({n,C,post},X,h,100000,{support:true});
 if(z.status!=="EMPTY"||z.branches!==1||z.nodes!==3)throw Error("joint support counterexample");
 return {n,C,X,h,...z};
}
function wideRootedCampaign(Bidi,cap=2000000,options={}){
 const data=[];
 Bidi.wideCampaign({},cap,(n,C,cap,opt)=>{
 if(options.filter&&!options.filter(n,C,opt))return {};let post=Array.from({length:n},()=>[]);for(let i=0;i<C.length;i++)for(let r of C[i])post[r].push(i);
 let S={n,C,post},seed=opt.seed,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},order=C.map((_,i)=>i);
 for(let i=order.length-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
 let paid=new Set(),X=[];for(let i of order)if(C[i].every(r=>!paid.has(r))){X.push(i);for(let r of C[i])paid.add(r)}
 function run(support,memo,factor=false,collective=false,allHoles=false,defer=false,phasePull=false,binary=false,binaryFrontier=false){
 let x=X.slice(),used=n+C.length*4+order.length,repairs=0,nodes=0,pruned=0,hits=0,status="UNKNOWN";
 while(x.length*3<n&&used<cap){
 let p=new Set(x.flatMap(i=>C[i]));used+=n+3*x.length;let h=Array.from({length:n},(_,i)=>i).find(i=>!p.has(i));
 if(used>cap){used=cap;break}
 let z=collective?collectiveMeet(S,x,h,cap-used,{allHoles,defer,phasePull,binary,binaryFrontier}):rootedMeet(S,x,h,cap-used,{support,memo,factor});used+=z.work;nodes+=z.nodes;pruned+=z.pruned??0;hits+=z.hits??0;
 if(z.status!=="POINT"){status=z.status;break}x=z.chosen;repairs++;
 }
 if(x.length*3===n){let p=Bidi.replay(S,x);if(p.some(i=>i<0))throw Error("witness");status="WITNESS"}
 return {status,best:x.length,work:used,repairs,nodes,pruned,hits,...(options.returnPaths?{chosen:x.slice()}: {})};
 }
 data.push({...(options.returnPaths?{C}:{}),n,degree:C.length*3/n,seed:opt.seed,initial:X.length,plain:run(false,false),memo:run(false,true),support:run(true,true),factor:run(true,true,true),collective:run(false,false,false,true),full:run(false,false,false,true,true),defer:run(false,false,false,true,false,true),deferFull:run(false,false,false,true,true,true),phasePull:run(false,false,false,true,false,false,true),deferPhase:run(false,false,false,true,false,true,true),binary:run(false,false,false,true,false,false,false,true),deferBinary:run(false,false,false,true,false,true,false,true),frontier:run(false,false,false,true,false,false,false,true,true),deferFrontier:run(false,false,false,true,false,true,false,true,true)});return {};
 });
 return data;
}
module.exports={collectiveMeet,rootedMeet,campaign,jointSupportCounterexample,wideRootedCampaign};
if(require.main===module)console.log(JSON.stringify(process.argv.includes('--wide')?wideRootedCampaign(require('./check_pnp_bidi_partition_synthesis_20261214.js')):{...campaign(),jointSupport:jointSupportCounterexample()},null,2));
