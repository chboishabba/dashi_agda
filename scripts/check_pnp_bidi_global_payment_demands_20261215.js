"use strict";
// Source-global guard-to-payment demand bridge. Classical clause resolution; no uniform C1 claim.
function engine(W){
 const ck=(x,m)=>{if(!x)throw Error(m)},bit=j=>1n<<BigInt(j),mask=a=>a.reduce((v,j)=>v|bit(j),0n),ids=function*(b){while(b){const t=b&-b;yield t.toString(2).length-1;b^=t;}},pop=b=>{let n=0;while(b){b&=b-1n;n++;}return n;},hex=x=>BigInt("0x"+x);
 function supports(C,X,g){
  const inc=new Set(X),neg=new Set(ids(hex(g.neg))),eligible=C.map((_,j)=>j).filter(j=>(g.kind==="endpoint"||g.kind==="welded"||!inc.has(j))&&C[j].every(r=>!neg.has(r)));
  return [...[...ids(hex(g.pos))].map(r=>eligible.filter(j=>C[j].includes(r))),...[...ids(hex(g.rel))].map(o=>eligible.filter(j=>C[j].some(r=>C[o].includes(r))))];
 }
 function session(C,n,X,inventory,F){
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const G=W.geometry(n,C),P=W.base(G),guards=[],learned=[],known=new Set(P.D.values());
  let specs=null;
  function solve(opts={}){
   const pins=opts.pins||[],bank=opts.bank||C.map((_,j)=>j),st={pins,bank},v=G.carrier(st).V;
   const T={guardCandidates:0,supportChoices:0,guardRowChecks:0,guardDemands:0,guardDuplicates:0,guardWidthSum:0,retainedBefore:learned.length};
   // Bound source-global demand compilation separately from watched search.
   if(!specs)specs=inventory.flatMap((g,k)=>g.limit>=n/3?[{k,S:supports(C,X,g)}]:[]).filter(a=>a.S.every(s=>s.length)).sort((a,b)=>a.S.length-b.S.length||a.k-b.k);
   for(const {k,S} of specs.slice(0,opts.guardLimit??128)){
    T.guardCandidates++;let E=0n;const rows=[];
    for(const a of S){
     T.supportChoices++;const b=mask(a),candidate=new Set(a.flatMap(j=>C[j]));let best=-1,score=null;
     for(const r of candidate){
      const d=G.post[r]&~b,q=E|d,key=[pop(q&v),pop(q),r];T.guardRowChecks++;
      if(!score||key[0]<score[0]||key[0]===score[0]&&(key[1]<score[1]||key[1]===score[1]&&key[2]<score[2])){best=r;score=key;}
     }
     ck(best>=0,"guard payer");rows.push(best);E|=G.post[best]&~b;
    }
    if(known.has(E)){T.guardDuplicates++;continue;}
    const ref="g:"+guards.length;guards.push({ref,guard:k,rows});P.D.set(ref,E);known.add(E);T.guardDemands++;T.guardWidthSum+=pop(E);
   }
   W.dedup(P);
   const z=W.run(G,P,st,opts.work??Math.max(0,(opts.nodes??10000)*1500),{nodeLimit:opts.nodes??10000,retainCompleted:true,width:opts.width??12,watchLimit:opts.watchLimit??2048,extraLimit:opts.extraLimit??96,learnLimit:opts.learnLimit??10000,reverse:opts.reverse??false});
   const offset=learned.length,rename=r=>r.startsWith("w:")?"d:"+(offset+Number(r.slice(2))):r;
   for(const p of z.completed||[]){
    const a={ref:rename(p.ref),base:rename(p.base),branches:p.branches.map(b=>({j:b.j,ref:rename(b.ref)}))};
    const E=W.add(G,P,a.ref,a.base,a.branches);learned.push(a);known.add(E);
   }
   const status=z.status==="CORE"?"REFUSED":z.status;
   const out={status,pins:pins.slice(),bank:bank.slice(),proof:status==="WITNESS"?{kind:"witness",W:z.chosen}:{kind:"demand"},demand:{guards:guards.slice(),learned:learned.slice(),root:z.ref===undefined?null:rename(z.ref),exterior:z.exterior??null},T:{...z.T,...T,retainedAfter:learned.length,escapeScans:0,escapeSupportChecks:0,escapeRowChecks:0}};
   return out;
  }
  return {solve};
 }
 function replay(C,n,X,inventory,F,out){
  F.replay(C,n,X,{status:"UNKNOWN",result:{kind:"unknown"},proofs:inventory,T:{depth:n/3}});
  const post=Array.from({length:n},(_,r)=>new Set(C.flatMap((c,j)=>c.includes(r)?[j]:[]))),D=new Map(post.map((s,r)=>["row:"+r,s]));
  const same=(a,b)=>a.size===b.size&&[...a].every(j=>b.has(j)),conflict=(j,k)=>C[j].some(r=>C[k].includes(r));
  const valid=j=>Number.isInteger(j)&&j>=0&&j<C.length;
  const bank=new Set(out.bank),pins=new Set(out.pins),paid=new Set();ck(bank.size===out.bank.length&&pins.size===out.pins.length&&[...bank].every(valid),"bank");
  for(const j of pins){ck(bank.has(j)&&C[j].every(r=>!paid.has(r)),"pins");for(const r of C[j])paid.add(r);}
  let checks=0,incidences=0;
  const get=r=>{const d=D.get(r);ck(d,"unknown proof reference");return d};
  for(let i=0;i<out.demand.guards.length;i++){
   const a=out.demand.guards[i],g=inventory[a.guard];ck(a.ref==="g:"+i&&g&&g.limit>=n/3,"guard proof");
   const S=supports(C,X,g).map(x=>new Set(x));ck(a.rows.length===S.length,"all supports");
   const E=new Set();
   for(let t=0;t<S.length;t++){
    const r=a.rows[t];ck(Number.isInteger(r)&&r>=0&&r<n,"original payer row");
    for(const j of post[r]){incidences++;if(!S[t].has(j))E.add(j);}
   }
   D.set(a.ref,E);checks++;
  }
  for(let i=0;i<out.demand.learned.length;i++){
   const a=out.demand.learned[i];ck(a.ref==="d:"+i,"learned order");const base=get(a.base),E=new Set(base),seen=new Set();
   for(const b of a.branches){
    const H=get(b.ref);ck(valid(b.j)&&base.has(b.j)&&E.has(b.j)&&!seen.has(b.j)&&!H.has(b.j),"original discharge");
    seen.add(b.j);E.delete(b.j);for(const j of H){incidences++;if(!conflict(j,b.j))E.add(j);}
   }
   D.set(a.ref,E);checks++;
  }
  if(out.status==="REFUSED"){
   const E=get(out.demand.root),V=new Set([...pins,...[...bank].filter(j=>C[j].every(r=>!paid.has(r)))]);
   ck(Array.isArray(out.demand.exterior)&&out.demand.exterior.length===E.size&&same(E,new Set(out.demand.exterior))&&[...E].every(j=>!V.has(j)),"root demand");
  }else if(out.status==="WITNESS"){
   const W=out.proof.W;ck(Array.isArray(W)&&W.length===n/3&&new Set(W).size===W.length&&W.every(j=>bank.has(j))&&[...pins].every(j=>W.includes(j))&&new Set(W.flatMap(j=>C[j])).size===n,"original witness");
  }else ck(out.status==="UNKNOWN"&&out.demand.root===null,"unknown");
  return {checks,cuts:0,incidences,clauses:D.size};
 }
 function solve(C,n,X,inventory,F,opts={}){return session(C,n,X,inventory,F).solve(opts)}
 return {session,solve,replay};
}
module.exports={engine};
