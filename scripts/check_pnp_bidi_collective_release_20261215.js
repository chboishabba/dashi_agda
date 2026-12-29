"use strict";
// Johl Brown / DASHI, agent-assisted. Core-guided original anchor release; exact bounded radius, no C1 claim.
function engine(Phase){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=j=>1n<<BigInt(j),ids=function*(b){while(b){const t=b&-b;yield t.toString(2).length-1;b^=t;}},pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},mask=a=>a.reduce((s,j)=>s|bit(j),0n),hex=b=>b.toString(16);
 function source(C,n,Y){
  ck(n%3===0&&C.every(a=>a.length===3&&new Set(a).size===3&&a.every(r=>Number.isInteger(r)&&r>=0&&r<n)),"source");
  ck(new Set(Y).size===Y.length&&Y.every(j=>Number.isInteger(j)&&j>=0&&j<C.length),"anchor");
  const M=C.map(mask),A=mask(Y),post=Array.from({length:n},(_,r)=>C.flatMap((a,j)=>a.includes(r)?[j]:[]));
  const B=M.map((m,j)=>mask(Y.filter(k=>k!==j&&!!(m&M[k]))));
  return {M,A,post,B};
 }
 function solve(C,n,Y,opt={}){
  const {M,A,post,B}=source(C,n,Y),radius=opt.radius??Y.length,cap=opt.nodes??10000,callCap=opt.calls??cap,cores=[],domains=post.map((E,r)=>({ref:"r:"+r,E})),proof=[],memo=new Map(),known=new Set(domains.map(d=>mask(d.E))),seen=new Set();
  ck(Number.isInteger(radius)&&radius>=0&&radius<=Y.length,"radius");
  const T={nodes:0,cap,radius,phaseCalls:0,phaseWork:0,phaseNodes:0,phaseProofNodes:0,phaseUnknown:0,cores:0,coreAliases:0,coreChecks:0,blockerChecks:0,dominanceChecks:0,branches:0,radiusPrunes:0,proofNodes:0,memoHits:0,maxRelease:0,open:0,bestUnpaid:n,quotientChecks:0,quotientBefore:0,quotientAfter:0,jointChecks:0,jointJoins:0,jointRefusals:0,jointBranches:0,transportChecks:0,transported:0,priorReplayNodes:0};
  const bank=C.map((_,j)=>j),prior=opt.radiusInventory??[],old=[];
  for(const a of prior){
   ck(a.certificate.status==="REFUSED_AT_RADIUS"&&!(a.certificate.prior||[]).length,"base radius certificate");
   const v=replay(C,n,a.anchor,a.certificate);T.priorReplayNodes+=v.nodes;
   const m=mask(a.anchor);old.push({m,diff:pop(m&~A),radius:a.certificate.T.radius});
  }
  for(const cert of opt.inventory||[]){const E=Phase.verify(C,n,cert),b=mask(E);if(!known.has(b)){const ref="c:"+cores.length;cores.push(cert);domains.push({ref,E});known.add(b);}}
  function add(cert){const E=Phase.verify(C,n,cert),b=mask(E);if(known.has(b)){T.coreAliases++;return domains.find(d=>mask(d.E)===b);}const ref="c:"+cores.length;cores.push(cert);const d={ref,E};domains.push(d);known.add(b);T.cores++;return d;}
  // A query pins Y minus D, allowing re-selection of released columns.
  // A negative search node instead excludes all actual release sets R
  // containing D with |R| <= radius. Keep these two scopes distinct.
  function antichain(pending,account){
   const a=[...new Set(pending)].sort((x,y)=>pop(x)-pop(y)||(x<y?-1:x>y?1:0)),out=[];
   for(const q of a){let redundant=false;for(const p of out){account();if(!(p&~q)){redundant=true;break;}}if(!redundant)out.push(q);}
   return out;
  }
  function branches(d,D){
   if(opt.quotient!==false&&!d.blockers){
    T.quotientBefore+=d.E.length;d.blockers=antichain(d.E.map(j=>B[j]),()=>T.quotientChecks++);T.quotientAfter+=d.blockers.length;
   }
   const pending=new Set();for(const b of (d.blockers??d.E.map(j=>B[j]))){T.blockerChecks++;const q=b&~D;if(!q)return null;if(pop(D|q)<=radius)pending.add(q);else T.radiusPrunes++;}
   return antichain(pending,()=>T.dominanceChecks++);
  }
  // A joint release must satisfy BOTH original necessary payments.
  // Minimal unions exactly represent the upward-closed meet of their
  // blocker relations. This is not independent scalar capacity.
  function joint(left,right,D){
   const pending=new Set();
   for(const a of left)for(const b of right){T.jointChecks++;const q=a|b;if(pop(D|q)<=radius)pending.add(q);else T.radiusPrunes++;}
   return antichain(pending,()=>T.dominanceChecks++);
  }
  function store(D,node){const i=proof.length;proof.push({D:hex(D),...node});memo.set(D,i);T.proofNodes++;return {id:i};}
  let W=null;
  function visit(D){
   if(memo.has(D)){T.memoHits++;return {id:memo.get(D)};}
   if(T.nodes>=cap){T.open++;return {unknown:true};}
   if(seen.has(D)){T.open++;return {unknown:true};}seen.add(D);
   T.nodes++;T.maxRelease=Math.max(T.maxRelease,pop(D));
   for(let i=0;i<old.length;i++){const a=old[i];T.transportChecks++;if(a.diff+radius-pop(D&~a.m)<=a.radius){T.transported++;return store(D,{kind:"transport",prior:i,children:[]});}}
   const K=[...ids(A&~D)];let paid=0n,conflict=null;
   for(const j of K){if(paid&M[j]){conflict=[K.find(k=>k!==j&&!!(M[k]&M[j])),j];break;}paid|=M[j];}
   if(conflict){
    const children=[];let open=false;
    for(const j of conflict){const q=D|bit(j);if(pop(q)>radius){T.radiusPrunes++;continue;}T.branches++;const z=visit(q);if(W)return z;if(z.unknown)open=true;else children.push(z.id);}
    return open?{unknown:true}:store(D,{kind:"overlap",pair:conflict,children});
   }
   T.bestUnpaid=Math.min(T.bestUnpaid,n-pop(paid));
   let best=null,choices=null;const candidates=[];
   // A previously verified necessary payment can supply an exact
   // release split without reacquiring any phase proof.
   for(const d of domains){
    T.coreChecks++;const a=branches(d,D);if(a===null)continue;
    if(choices===null||a.length<choices.length||a.length===choices.length&&a.reduce((s,q)=>s+pop(q),0)<choices.reduce((s,q)=>s+pop(q),0)){best=d;choices=a;}
    if(opt.joint===true&&a.length&&(a.length<=(opt.jointWidth??24)))candidates.push({d,a});
    if(!a.length)break;
   }
   let refs=null;
   if(opt.joint===true&&choices?.length>1){
    candidates.sort((a,b)=>a.a.length-b.a.length);const top=candidates.slice(0,opt.jointCandidates??6);
    for(let i=0;i<top.length;i++)for(let k=i+1;k<top.length;k++){
     if(top[i].a.length*top[k].a.length>(opt.jointProduct??256))continue;
     const a=joint(top[i].a,top[k].a,D);T.jointJoins++;
     if(a.length<choices.length){choices=a;refs=[top[i].d.ref,top[k].d.ref];if(!a.length){T.jointRefusals++;break;}}
    }
   }
   if(!best){
    if(T.phaseCalls>=callCap){T.open++;return {unknown:true};}
    T.phaseCalls++;
    const z=Phase.acquire(C,n,K,bank,{exact:true,work:opt.phaseWork??300000,nodes:opt.phaseNodes??1000,proofLimit:opt.phaseProofLimit??100000,seed:opt.seed??369});
    T.phaseWork+=z.T.work||0;T.phaseNodes+=z.T.exactNodes||0;T.phaseProofNodes+=z.T.exactProofNodes||0;
    if(z.status==="WITNESS"){W=z.W;return {witness:true};}
    if(z.status==="UNKNOWN"){T.phaseUnknown++;T.open++;return {unknown:true};}
    best=add(z.cert);choices=branches(best,D);ck(choices!==null,"refused query must block every demand payer");
   }
   const children=[];let open=false;
   for(const q of choices){
    T.branches++;const z=visit(D|q);if(W)return z;if(z.unknown)open=true;else children.push(z.id);
   }
   if(refs)T.jointBranches+=choices.length;
   return open?{unknown:true}:store(D,refs?{kind:"joint",refs,children}:{kind:"demand",ref:best.ref,children});
  }
  const z=visit(0n);
  if(W){ck(W.length===n/3&&new Set(W).size===W.length&&new Set(W.flatMap(j=>C[j])).size===n&&Y.filter(j=>!W.includes(j)).length<=radius,"original witness");return {status:"WITNESS",W,cores,proof,T,...(prior.length?{prior}:{})};}
  return {status:z.unknown?"UNKNOWN":"REFUSED_AT_RADIUS",root:z.id??null,cores,proof,T,...(prior.length?{prior}:{})};
 }
 function replay(C,n,Y,out,opt={}){
  const {A}=source(C,n,Y),radius=out.T.radius;ck(Number.isInteger(radius)&&radius>=0&&radius<=Y.length,"radius");
  const prior=out.prior??[];let priorReplayNodes=0,transported=0;
  for(const a of prior){ck(a.certificate.status==="REFUSED_AT_RADIUS"&&!(a.certificate.prior||[]).length,"base radius certificate");priorReplayNodes+=replay(C,n,a.anchor,a.certificate,opt).nodes;}
  const row=Array.from({length:n},(_,r)=>new Set(C.flatMap((a,j)=>a.includes(r)?[j]:[]))),D=new Map(row.map((a,r)=>["r:"+r,a])),anchor=new Set(Y),certs=[];
  for(let i=0;i<out.cores.length;i++){const E=Phase.verify(C,n,out.cores[i]);D.set("c:"+i,new Set(E));}
  let alternatives=0,originalAlternatives=0,dominanceChecks=0,childChecks=0,pairChecks=0,radiusSkips=0;
  function subset(a,b){return [...a].every(x=>b.has(x));}
  // Independent set implementation; no producer masks, ordering,
  // quotient tables or previously claimed antichains are trusted.
  function minimal(family){
   const out=[];for(const a of family.slice().sort((a,b)=>a.size-b.size)){
    let dominated=false;for(const b of out){dominanceChecks++;if(subset(b,a)){dominated=true;break;}}
    if(!dominated)out.push(a);
   }return out;
  }
  const blocker=C.map((a,j)=>new Set(Y.filter(k=>k!==j&&C[k].some(r=>a.includes(r))))),cache=new Map();
  function family(ref){
   if(!cache.has(ref)){const a=[...D.get(ref)].map(j=>blocker[j]);cache.set(ref,opt.raw===true?a:minimal(a));}
   return cache.get(ref);
  }
  for(const p of out.proof){
   ck(typeof p.D==="string"&&/^[0-9a-f]+$/.test(p.D),"release state");const released=new Set(ids(BigInt("0x"+p.D)));ck(subset(released,anchor)&&released.size<=radius,"release scope");
   const children=p.children.map(i=>{ck(Number.isInteger(i)&&i>=0&&i<certs.length,"proof child");const s=certs[i];ck(subset(released,s)&&s.size>released.size,"strict release");return s;});
   const cover=q=>{alternatives++;if(q.size>radius){radiusSkips++;return true;}return children.some(s=>{childChecks++;return subset(s,q);});};
   if(p.kind==="transport"){
    ck(Number.isInteger(p.prior)&&p.prior>=0&&p.prior<prior.length&&!children.length,"radius transport reference");
    const a=prior[p.prior],old=new Set(a.anchor),diff=a.anchor.filter(j=>!anchor.has(j)).length,forcedOutside=[...released].filter(j=>!old.has(j)).length;
    ck(diff+radius-forcedOutside<=a.certificate.T.radius,"radius transport bound");transported++;
   }else if(p.kind==="overlap"){
    ck(p.pair.length===2&&p.pair[0]!==p.pair[1]&&p.pair.every(j=>anchor.has(j)&&!released.has(j))&&C[p.pair[0]].some(r=>C[p.pair[1]].includes(r)),"original overlap");
    for(const j of p.pair)ck(cover(new Set([...released,j])),"overlap alternatives");
   }else{
    const refs=p.kind==="joint"?p.refs:[p.ref];ck((p.kind==="demand"||p.kind==="joint")&&Array.isArray(refs)&&refs.length===(p.kind==="joint"?2:1)&&new Set(refs).size===refs.length&&refs.every(r=>D.has(r)),"original necessary demand");
    originalAlternatives+=refs.reduce((s,r)=>s*D.get(r).size,1);
    const families=refs.map(ref=>{
     const a=family(ref).map(b=>new Set([...b].filter(k=>!released.has(k))));
     ck(a.every(b=>b.size>0),"demand not blocked");
     if(opt.raw===true)return a;
     const feasible=a.filter(b=>{if(released.size+b.size>radius){radiusSkips++;return false;}return true;});
     return minimal(feasible);
    });
    if(families.length===1){for(const b of families[0])ck(cover(new Set([...released,...b])),"all release alternatives");}
    else if(opt.raw===true){for(const a of families[0])for(const b of families[1]){pairChecks++;ck(cover(new Set([...released,...a,...b])),"all joint release alternatives");}}
    else{
     const unions=[];
     for(const a of families[0])for(const b of families[1]){
      pairChecks++;const q=new Set([...a,...b]);if(released.size+q.size>radius){radiusSkips++;continue;}unions.push(q);
     }
     for(const q of minimal(unions))ck(cover(new Set([...released,...q])),"all minimal joint release alternatives");
    }
   }
   certs.push(released);
  }
  if(out.status==="WITNESS"){const W=out.W;ck(W.length===n/3&&new Set(W).size===W.length&&W.every(j=>Number.isInteger(j)&&j>=0&&j<C.length)&&new Set(W.flatMap(j=>C[j])).size===n&&Y.filter(j=>!W.includes(j)).length<=radius,"witness replay");}
  else if(out.status==="REFUSED_AT_RADIUS")ck(Number.isInteger(out.root)&&out.root>=0&&out.root<certs.length&&!certs[out.root].size,"root");
  else ck(out.status==="UNKNOWN"&&out.root===null,"unknown scope");
  return {cores:out.cores.length,nodes:certs.length,alternatives,originalAlternatives,dominanceChecks,childChecks,pairChecks,radiusSkips,priorReplayNodes,transported};
 }
 return {solve,replay};
}
module.exports={engine};
