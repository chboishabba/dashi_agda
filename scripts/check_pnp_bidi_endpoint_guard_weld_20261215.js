"use strict";
// Full-depth forward guard -> unrestricted original endpoint constraint.
// Classical nogood learning; no polynomial acquisition claim.
function engine(){
 const bit=j=>1n<<BigInt(j),ids=function*(b){while(b){const k=b&-b;yield k.toString(2).length-1;b^=k;}},mask=a=>a.reduce((v,j)=>v|bit(j),0n),pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},sub=(a,b)=>(a&~b)===0n,ck=(v,m)=>{if(!v)throw Error(m)},hex=s=>BigInt("0x"+s);
 function prepare(C,n,X,inventory,F){
  // Import only fully validated original-source guards. Depth-specific guards
  // cannot constrain the unrestricted backward endpoint.
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const I=new Set(X),M=C.map(mask),owner=Array(n).fill(-1),post=Array(n).fill(0n),ext=[];
  for(const j of X)for(const r of C[j])owner[r]=j;
  for(let j=0;j<C.length;j++){for(const r of C[j])post[r]|=bit(j);if(!I.has(j))ext.push(j);}
  const E=mask(ext),release=C.map(c=>mask(c.map(r=>owner[r]).filter(j=>j>=0)));
  const conflict=C.map(c=>c.reduce((v,r)=>v|post[r],0n)),G=[],keys=new Set();
  const stats={imported:inventory.length,fullDepth:0,impossible:0,duplicates:0,subsumedSupports:0,supports:0,incidences:0};
  for(let k=0;k<inventory.length;k++){
   const g=inventory[k];if(g.limit<n/3)continue;stats.fullDepth++;
   const neg=hex(g.neg),base=g.kind==="endpoint"?C.map((_,j)=>j):ext,eligible=mask(base)&~mask(base.filter(j=>M[j]&neg));
   let supports=[...ids(hex(g.pos))].map(r=>post[r]&eligible);
   for(const j of ids(hex(g.rel)))supports.push(C[j].reduce((v,r)=>v|post[r],0n)&eligible);
   if(supports.some(x=>!x)){stats.impossible++;continue;}
   const before=supports.length;
   supports=[...new Set(supports)].sort((a,b)=>pop(a)-pop(b)||(a<b?-1:a>b?1:0));
   const minimal=[];for(const b of supports)if(!minimal.some(a=>sub(a,b)))minimal.push(b);
   supports=minimal;stats.subsumedSupports+=before-supports.length;
   const key=supports.map(x=>x.toString(16)).join(":");if(keys.has(key)){stats.duplicates++;continue;}keys.add(key);
   const union=supports.reduce((a,b)=>a|b,0n);G.push({k,supports,union,rows:supports.map(S=>[...ids([...ids(S)].reduce((v,j)=>v|M[j],0n))])});
   stats.supports+=supports.length;stats.incidences+=pop(union);
  }
  const index=Array.from({length:C.length},()=>[]);
  for(let k=0;k<G.length;k++)for(const j of ids(G[k].union))index[j].push(k);
  return {C,n,X,M,post,conflict,G,index,stats,release};
 }
 function solve(C,n,X,inventory,F,opts={}){
  const s=prepare(C,n,X,inventory,F),cap=opts.nodes??10000,T={nodes:0,rowScans:0,guardChecks:0,supportChecks:0,guardDeleted:0,guardRefusals:0,empty:0,branches:0,maxDepth:0,unit:0,escapeScans:0,escapeSupportChecks:0,escapeRowChecks:0,escapeDeleted:0,escapeRefusals:0,escapePasses:0};
  const seed=opts.seed??369,hash=j=>Math.imul((j+1)^seed,0x9e3779b1)>>>0;
  // The backward requirements are all original rows exactly once. A forward
  // guard becomes a forbidden simultaneous support of its requirements.
  // Recompute only guards whose satisfaction changes after a new payment.
  function pull(P,A,which){
   let bad=0n;const cert=[];
   for(const k of which){
    const g=s.G[k];T.guardChecks++;
    let missing=0,intersection=A;
    for(const S of g.supports){T.supportChecks++;if(!(S&P)){missing++;intersection&=S;if(!intersection)break;}}
    if(!missing)return {refuse:g.k};
    if(intersection){const removed=intersection&~bad;if(removed){bad|=removed;cert.push({guard:g.k,removed:[...ids(removed)]});}}
   }
   return {bad,cert};
  }
  // Backward exact-one row requirements can force a forward support
  // without selecting its payer yet. A guard must have an unhit support.
  // If every other support is unavoidable, forbid all payers of the last
  // support (or more generally their intersection). No search oracle here.
  const active=s.G.map((_,k)=>k).sort((a,b)=>s.G[a].supports.length-s.G[b].supports.length||a-b).slice(0,opts.escapeLimit??256);
  function escape(U,A,P){
   const cuts=[];let changed=true;
   while(changed){
    changed=false;T.escapePasses++;
    for(const k of active){
     const g=s.G[k];T.escapeScans++;let optional=0,meet=A,inert=false;
     for(let i=0;i<g.supports.length;i++){
      const S=g.supports[i];T.escapeSupportChecks++;
      if(S&P)continue;
      if(!(S&A)){inert=true;break;}
      let mandatory=false;
      for(const r of g.rows[i])if(U&bit(r)){
       T.escapeRowChecks++;const d=s.post[r]&A;
       if(d&&sub(d,S)){mandatory=true;break;}
      }
      if(!mandatory){optional++;meet&=S;if(!meet){inert=true;break;}}
     }
     if(inert)continue;
     if(!optional){T.escapeRefusals++;return {A,cuts,refuse:g.k};}
     if(meet){
      const removed=[...ids(meet)];cuts.push({kind:"escape",guard:g.k,removed});A&=~meet;T.escapeDeleted+=removed.length;changed=true;
     }
    }
   }
   return {A,cuts};
  }
  function go(U,A,P,W,which){
   if(T.nodes>=cap)return {kind:"unknown"};
   T.nodes++;T.maxDepth=Math.max(T.maxDepth,W.length);
   if(!U){ck(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"original endpoint");return {kind:"witness",W};}
   const q=pull(P,A,opts.escapeOnly?[]:which);
   if(q.refuse!==undefined){T.guardRefusals++;return {kind:"guard",guard:q.refuse};}
   A&=~q.bad;T.guardDeleted+=pop(q.bad);
   if(opts.escape){const a=escape(U,A,P);A=a.A;q.cert.push(...a.cuts);if(a.refuse!==undefined)return {kind:"escape-guard",guard:a.refuse,cuts:q.cert};}
   let row=-1,choices=0n,kmin=Infinity;
   for(const r of ids(U)){T.rowScans++;const b=s.post[r]&A,k=pop(b);if(k<kmin){kmin=k;row=r;choices=b;}if(!k)break;}
   if(!choices){T.empty++;return {kind:"empty",row,cuts:q.cert};}
   if(kmin===1)T.unit++;
   const order=[...ids(choices)].sort((a,b)=>{
    if(opts.preferIncumbent){const d=Number(!X.includes(a))-Number(!X.includes(b));if(d)return d;}
    return hash(a)-hash(b);
   });
   T.branches++;const children=[];
   for(const j of order){
    const p=go(U&~s.M[j],A&~s.conflict[j],P|bit(j),W.concat(j),s.index[j]);children.push({j,proof:p});
    if(status(p)!=="REFUSED")break;
   }
   return {kind:"branch",row,cuts:q.cert,children};
  }
  const pins=opts.pins||[];let U=bit(n)-1n,A=bit(C.length)-1n,P=0n;
  for(const j of pins){ck(Number.isInteger(j)&&j>=0&&j<C.length&&(A&bit(j)),"pins");U&=~s.M[j];A&=~s.conflict[j];P|=bit(j);}
  const proof=go(U,A,P,pins.slice(),s.G.map((_,k)=>k));
  return {status:status(proof),proof,T,compiled:s.stats,pins:pins.slice()};
 }
 function status(p){if(p.kind==="witness")return "WITNESS";if(p.kind==="unknown")return "UNKNOWN";if(p.kind==="branch")return p.children.length?status(p.children.at(-1).proof):"UNKNOWN";return "REFUSED";}
 // Independent original set replay. No compiled support or acquisition code
 // is reused; witness requires full original row replay.
 function replay(C,n,X,inventory,F,out){
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const I=new Set(X),S=C.map(c=>new Set(c)),owner=Array(n).fill(-1);for(const j of X)for(const r of C[j])owner[r]=j;
  let checks=0,cuts=0;
  function guard(k,W){
   ck(Number.isInteger(k)&&k>=0&&k<inventory.length,"guard id");const g=inventory[k];ck(g.limit>=n/3,"guard depth");
   const negative=new Set(ids(hex(g.neg))),paid=new Set(),released=new Set();
   for(const j of W)if((g.kind==="endpoint"||!I.has(j))&&[...S[j]].every(r=>!negative.has(r)))for(const r of S[j]){paid.add(r);if(owner[r]>=0)released.add(owner[r]);}
   return [...ids(hex(g.pos))].every(r=>paid.has(r))&&[...ids(hex(g.rel))].every(j=>released.has(j));
  }
  function implied(k,W,U,A){
   ck(Number.isInteger(k)&&k>=0&&k<inventory.length,"implied guard id");const g=inventory[k];ck(g.limit>=n/3,"implied depth");
   const neg=new Set(ids(hex(g.neg))),eligible=C.map((_,j)=>j).filter(j=>(g.kind==="endpoint"||!I.has(j))&&[...S[j]].every(r=>!neg.has(r)));
   const supports=[...ids(hex(g.pos))].map(r=>new Set(eligible.filter(j=>S[j].has(r))));
   for(const o of ids(hex(g.rel)))supports.push(new Set(eligible.filter(j=>[...S[j]].some(r=>S[o].has(r)))));
   return supports.every(s=>{
    if(W.some(j=>s.has(j)))return true;
    for(const r of U){const d=[...A].filter(j=>S[j].has(r));if(d.length&&d.every(j=>s.has(j)))return true;}
    return false;
   });
  }
  function visit(U,A,W,p){
   checks++;
   if(p.kind==="unknown")return "UNKNOWN";
   if(p.kind==="witness"){ck(U.size===0&&p.W.length===W.length&&p.W.every((j,i)=>j===W[i])&&W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n,"witness replay");return "WITNESS";}
   if(p.kind==="guard"){ck(guard(p.guard,W),"guard leaf");return "REFUSED";}
   ck(p.kind==="escape-guard"||(["empty","branch"].includes(p.kind)&&U.has(p.row)),"original row");
   const live=new Set(A);
   for(const e of p.cuts){ck(e.removed.length>0&&new Set(e.removed).size===e.removed.length,"empty cut");for(const j of e.removed){ck(live.has(j)&&(e.kind==="escape"?implied(e.guard,W.concat(j),U,live):guard(e.guard,W.concat(j))),"conditional endpoint cut");cuts++;}for(const j of e.removed)live.delete(j);}
   if(p.kind==="escape-guard"){ck(implied(p.guard,W,U,live),"escape guard");return "REFUSED";}
   const choices=new Set([...live].filter(j=>S[j].has(p.row)));
   if(p.kind==="empty"){ck(!choices.size,"empty row");return "REFUSED";}
   ck(p.children.length,"no children");let z="REFUSED";
   for(const {j,proof} of p.children){ck(z==="REFUSED"&&choices.delete(j),"branch coverage");z=visit(new Set([...U].filter(r=>!S[j].has(r))),new Set([...live].filter(k=>[...S[k]].every(r=>!S[j].has(r)))),W.concat(j),proof);}
   if(z==="REFUSED")ck(!choices.size,"incomplete branch");return z;
  }
  let U=new Set(Array.from({length:n},(_,r)=>r)),A=new Set(C.map((_,j)=>j));const pins=out.pins||[];
  for(const j of pins){ck(A.has(j),"initial pin");U=new Set([...U].filter(r=>!S[j].has(r)));A=new Set([...A].filter(k=>[...S[k]].every(r=>!S[j].has(r))));}
  const got=visit(U,A,pins,out.proof);ck(got===out.status,"status");return {checks,cuts};
 }
 return {prepare,solve,replay};
}
module.exports=engine();
