"use strict";
// Joint bank demands on original exact-cover incidence. Conditional on cut provenance.
// No polynomial acquisition claim. All capped work stays UNKNOWN.
function engine(){
"use strict";
function prepare(C,n,cuts,bank=C.map((_,j)=>j)){
  if(!Number.isSafeInteger(n)||n<0||n%3)throw Error("row count");
  for(const c of C)if(c.length!==3||new Set(c).size!==3||c.some(r=>!Number.isInteger(r)||r<0||r>=n))throw Error("incidence");
  const valid=j=>Number.isInteger(j)&&j>=0&&j<C.length;
  if(new Set(bank).size!==bank.length||bank.some(j=>!valid(j)))throw Error("bank");
  const D=cuts.map(c=>{if(!Number.isSafeInteger(c.min)||c.min<0||c.min>n/3||c.bank.some(j=>!valid(j)))throw Error("cut");return {V:new Set(c.bank),min:c.min};});
  return {C,n,D,bank:bank.slice()};
}
function state(s,J){
  const paid=new Set(),chosen=new Set();
  for(const j of J){if(chosen.has(j)||!s.bank.includes(j)||s.C[j].some(r=>paid.has(r)))throw Error("pins");chosen.add(j);s.C[j].forEach(r=>paid.add(r));}
  const U=Array.from({length:s.n},(_,r)=>r).filter(r=>!paid.has(r));
  const A=s.bank.filter(j=>!s.C[j].some(r=>paid.has(r)));
  const post=Array.from({length:s.n},()=>[]);
  for(const j of A)for(const r of s.C[j])post[r].push(j);
  const d=s.D.map(c=>Math.max(0,c.min-J.filter(j=>!c.V.has(j)).length));
  return {U,A,post,d};
}
function prices(s,z,a,T){
  const p=Array(s.C.length).fill(0);
  let rhs=0;
  for(let i=0;i<a.length;i++)if(a[i]){
    rhs+=3*a[i]*z.d[i];
    for(const j of z.A){T.priceTerms++;if(!s.D[i].V.has(j))p[j]+=a[i];}
  }
  if(!Number.isSafeInteger(rhs)||!p.every(x=>Number.isSafeInteger(3*x)))throw Error("integer overflow");
  const u=Array(s.n).fill(0);
  for(const r of z.U)for(const j of z.post[r]){u[r]=Math.max(u[r],p[j]);T.rowScans++;}
  // Every live column initially has sum(u)>=3*p. Decreasing one row
  // at a time to the strongest incident lower bound preserves feasibility.
  const order=z.U.slice().sort((r,t)=>z.post[r].length-z.post[t].length||r-t);
  for(const r of order){
    let b=0;
    for(const j of z.post[r]){
      let v=3*p[j];for(const t of s.C[j])if(t!==r)v-=u[t];
      b=Math.max(b,v);T.rowScans++;
    }
    u[r]=b;
  }
  const lhs=u.reduce((x,y)=>x+y,0);
  if(!Number.isSafeInteger(lhs))throw Error("integer overflow");
  return {a:a.slice(),u,lhs,rhs,margin:rhs-lhs,p};
}
function propose(s,z,T,limit){
  const live=z.d.map((v,i)=>v?i:-1).filter(i=>i>=0);
  if(!live.length||limit<=0)return null;
  const m=z.d.length,seen=new Set();let best=null,trials=0;
  const offer=a=>{
    const key=a.join(",");if(seen.has(key)||trials>=limit)return null;
    seen.add(key);trials++;T.trials++;const q=prices(s,z,a,T);
    if(!best||q.margin>best.margin)best=q;
    return q;
  };
  const all=Array(m).fill(0);for(const i of live)all[i]=1;
  offer(all);if(best.margin>0)return best;
  const ranked=live.map(i=>({i,slack:z.A.filter(j=>!s.D[i].V.has(j)).length-z.d[i]})).sort((a,b)=>a.slack-b.slack||a.i-b.i);
  const singles=[];
  for(const {i} of ranked){if(trials>=limit||best.margin>0)break;const a=Array(m).fill(0);a[i]=1;const q=offer(a);if(q)singles.push({i,margin:q.margin});}
  singles.sort((a,b)=>b.margin-a.margin||a.i-b.i);
  // Weighted combinations, not new exterior-subset realization queries.
  for(let i=0;i<Math.min(12,singles.length)&&trials<limit&&best.margin<=0;i++)
    for(let k=i+1;k<Math.min(12,singles.length)&&trials<limit&&best.margin<=0;k++){
      const a=Array(m).fill(0);a[singles[i].i]=1;a[singles[k].i]=1;offer(a);
    }
  for(let round=0;round<4&&trials<limit&&best.margin<=0;round++){
    const base=best.a.slice();let improved=false;
    for(const {i} of singles.slice(0,12)){
      const a=base.slice();a[i]++;const old=best.margin;offer(a);
      if(best.margin>old)improved=true;
      if(trials>=limit||best.margin>0)break;
    }
    if(!improved)break;
  }
  return best;
}
function solve(C,n,cuts,opts={}){
  const s=prepare(C,n,cuts,opts.bank),pins=opts.pins||[],cap=opts.nodes??1000,limit=opts.trials??64;
  const T={nodes:0,trials:0,priceTerms:0,rowScans:0,dualLeaves:0,emptyLeaves:0,branches:0};
  function go(J){
    if(T.nodes>=cap)return {kind:"unknown"};
    T.nodes++;const z=state(s,J);
    if(!z.U.length){
      if(z.d.some(Boolean)){const i=z.d.findIndex(Boolean);return {kind:"demand",i};}
      return {kind:"witness",W:J.slice()};
    }
    const row=z.U.reduce((r,t)=>z.post[t].length<z.post[r].length?t:r);
    if(!z.post[row].length){T.emptyLeaves++;return {kind:"empty",row};}
    const q=propose(s,z,T,limit);
    if(q&&q.margin>0){T.dualLeaves++;return {kind:"dual",a:q.a,u:q.u};}
    // The row split covers every possible original continuation.
    // Price is a heuristic only, never used as an uncertified exclusion.
    const rank=j=>q?q.p[j]:z.d.reduce((v,d,i)=>v+(d&&!s.D[i].V.has(j)?1:0),0);
    const choices=z.post[row].slice().sort((j,k)=>rank(k)-rank(j)||j-k);
    T.branches++;const children=[];
    for(const j of choices){const proof=go(J.concat(j));children.push({j,proof});const st=status(proof);if(st!=="REFUSED_GIVEN_CUTS")break;}
    return {kind:"branch",row,children};
  }
  const proof=go(pins);return {status:status(proof),proof,T};
}
function status(p){
  if(p.kind==="unknown")return "UNKNOWN";
  if(p.kind==="witness")return "WITNESS";
  if(p.kind==="branch"){const last=p.children.at(-1);return last?status(last.proof):"UNKNOWN";}
  return "REFUSED_GIVEN_CUTS";
}
// Independent replay reconstructs original row sets, not the price optimizer.
function replay(C,n,cuts,opts,out){
  const s=prepare(C,n,cuts,opts.bank),bank=new Set(s.bank),S=C.map(c=>new Set(c)),D=s.D;
  let checked=0;
  function visit(J,p){
    checked++;const occupied=new Set();
    for(const j of J){if(!bank.has(j))throw Error("outside bank");for(const r of S[j]){if(occupied.has(r))throw Error("overlap");occupied.add(r);}}
    const U=new Set(Array.from({length:n},(_,r)=>r).filter(r=>!occupied.has(r)));
    const A=[...bank].filter(j=>[...S[j]].every(r=>U.has(r)));
    const d=D.map(c=>Math.max(0,c.min-J.filter(j=>!c.V.has(j)).length));
    if(p.kind==="unknown")return "UNKNOWN";
    if(p.kind==="witness"){
      if(U.size||d.some(Boolean)||p.W.length!==J.length||p.W.some((j,i)=>j!==J[i]))throw Error("bad witness");
      return "WITNESS";
    }
    if(p.kind==="demand"){if(!Number.isInteger(p.i)||p.i<0||p.i>=d.length||U.size||!d[p.i])throw Error("bad terminal demand");return "REFUSED_GIVEN_CUTS";}
    if(p.kind==="empty"){if(!U.has(p.row)||A.some(j=>S[j].has(p.row)))throw Error("bad empty");return "REFUSED_GIVEN_CUTS";}
    if(p.kind==="dual"){
      if(p.a.length!==D.length||p.u.length!==n||[...p.a,...p.u].some(x=>!Number.isSafeInteger(x)||x<0))throw Error("bad dual");
      const a=p.a.map(BigInt),u=p.u.map(BigInt);
      for(const j of A){
        let price=0n;for(let i=0;i<D.length;i++)if(!D[i].V.has(j))price+=a[i];
        if([...S[j]].reduce((v,r)=>v+u[r],0n)<3n*price)throw Error("dual column");
      }
      if([...U].reduce((v,r)=>v+u[r],0n)>=3n*d.reduce((v,x,i)=>v+BigInt(x)*a[i],0n))throw Error("dual margin");
      return "REFUSED_GIVEN_CUTS";
    }
    if(p.kind!=="branch"||!U.has(p.row)||!p.children.length)throw Error("bad split");
    const choices=new Set(A.filter(j=>S[j].has(p.row)));let last="REFUSED_GIVEN_CUTS";
    for(const {j,proof} of p.children){if(last!=="REFUSED_GIVEN_CUTS"||!choices.delete(j))throw Error("bad child");last=visit(J.concat(j),proof);}
    if(last==="REFUSED_GIVEN_CUTS"&&choices.size)throw Error("incomplete refusal");
    return last;
  }
  const got=visit(opts.pins||[],out.proof);if(got!==out.status)throw Error("status mismatch");return checked;
}
function controls(){
  let seed=3691512;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  const T={sources:0,subsets:0,comparisons:0,dualLeaves:0,zeroCaps:0,sourceDerivedCuts:0,strictJoint:0,tamperRejected:0};
  const C=[[0,1,2],[0,1,2]],cuts=[{bank:[0],min:1},{bank:[1],min:1}];
  for(const c of cuts){const o=solve(C,3,[c]);if(o.status!=="WITNESS")throw Error("marginal control");}
  const q=solve(C,3,cuts);if(q.proof.kind!=="dual"||q.status!=="REFUSED_GIVEN_CUTS")throw Error("joint control");replay(C,3,cuts,{},q);T.strictJoint++;
  const bad=JSON.parse(JSON.stringify(q));bad.proof.u.fill(0);
  try{replay(C,3,cuts,{},bad);throw Error("accepted tamper");}catch(e){if(e.message==="accepted tamper")throw e;T.tamperRejected++;}
  for(let trial=0;trial<300;trial++){
    const n=[3,6,9,12][rnd(4)],m=1+rnd(11),C=[];
    for(let j=0;j<m;j++){const c=new Set();while(c.size<3)c.add(rnd(n));C.push([...c]);}
    const W=[];for(let b=0;b<(1<<m);b++){
      const J=C.map((_,j)=>j).filter(j=>b>>j&1),p=J.flatMap(j=>C[j]);T.subsets++;
      if(p.length===n&&new Set(p).size===n)W.push(J);
    }
    const cuts=[];
    for(let k=0;k<5;k++){
      const bank=C.map((_,j)=>j).filter(()=>rnd(5)<3);
      // Brute-force source-derived demands for controls only, never production.
      const min=W.length?Math.min(...W.map(w=>w.filter(j=>!bank.includes(j)).length)):rnd(n/3+1);
      cuts.push({bank,min});T.sourceDerivedCuts++;
    }
    for(const opts of [{nodes:10000,trials:64},{nodes:10000,trials:0},{nodes:10000,trials:64,bank:C.map((_,j)=>j).filter(()=>rnd(5)<4)}]){
      const o=solve(C,n,cuts,opts),feasible=W.some(w=>!opts.bank||w.every(j=>opts.bank.includes(j)));
      replay(C,n,cuts,opts,o);if(o.status!==(feasible?"WITNESS":"REFUSED_GIVEN_CUTS"))throw Error("oracle mismatch");
      T.comparisons++;T.dualLeaves+=o.T.dualLeaves;
    }
    const o=solve(C,n,cuts,{nodes:0});replay(C,n,cuts,{nodes:0},o);if(o.status!=="UNKNOWN")throw Error("cap");T.zeroCaps++;T.sources++;
  }
  return T;
}
return {prepare,state,prices,propose,solve,replay,controls};
}
const E=engine();
if(typeof module!=="undefined")module.exports=E;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("fs");
 if(process.argv[2]==="test")console.log(JSON.stringify(E.controls()));
 else {const x=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const o=E.solve(x.columns,x.n,x.cuts,x.options||{});o.replay=E.replay(x.columns,x.n,x.cuts,x.options||{},o);console.log(JSON.stringify(o));}
}
