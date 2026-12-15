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
function state(s,J,E=new Set()){
  const paid=new Set(),chosen=new Set();
  for(const j of J){if(chosen.has(j)||!s.bank.includes(j)||s.C[j].some(r=>paid.has(r)))throw Error("pins");chosen.add(j);s.C[j].forEach(r=>paid.add(r));}
  const U=Array.from({length:s.n},(_,r)=>r).filter(r=>!paid.has(r));
  const A=s.bank.filter(j=>!E.has(j)&&!s.C[j].some(r=>paid.has(r)));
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

function charge(s,z,q){
  const B=q.lhs-q.rhs;
  return {B,removed:z.A.filter(j=>s.C[j].reduce((v,r)=>v+q.u[r],0)-3*q.p[j]>B)};
}
// Classical GF(2)/GF(3) elimination with original row provenance.
// Reuse the row-normal discipline of the existing signed dual and row-affine
// receivers. We inspect RREF normals supported in a one-hot row; this is
// not the full projected row annihilator.

function coupledCharge(s,z,q,T){
  const B=BigInt(q.lhs)-BigInt(q.rhs),gap=new Map(z.A.map(j=>[j,s.C[j].reduce((v,r)=>v+BigInt(q.u[r]),0n)-3n*BigInt(q.p[j])]));
  if(B<0n)throw Error("coupled budget");
  const minimum=(row,ban)=>{
    let v=null;
    for(const k of z.post[row]){
      T.coupledScans++;
      if(ban&&s.C[k].some(r=>ban.has(r)))continue;
      const g=gap.get(k);if(v===null||g<v)v=g;
    }
    return v;
  };
  // Every residual selected column pays exactly three rows.
  let lower=0n;
  for(const r of z.U){const g=minimum(r,null);if(g===null)return {refuse:true,removed:[]};lower+=g;}
  if(lower>3n*B)return {refuse:true,removed:[]};
  // Only try conditioned row bounds when nonzero charge is present.
  if(![...gap.values()].some(g=>g>0n))return {refuse:false,removed:[]};
  const removed=[];
  for(const j of z.A){
    const ban=new Set(s.C[j]);let b=3n*gap.get(j),empty=false;
    for(const r of z.U)if(!ban.has(r)){
      const g=minimum(r,ban);
      if(g===null){empty=true;break;}
      b+=g;if(b>3n*B)break;
    }
    if(empty||b>3n*B)removed.push(j);
  }
  return {refuse:false,removed};
}

function affine(s,z,p,T,projected=true){
  const bit=j=>1n<<BigInt(j),idx=b=>b.toString(2).length-1;
  const m=s.C.length,R=bit(m),mask=R-1n;
  const add=(a,b,sign)=>{
    T.affineWordOps+=4;
    if(p===2)return {x:a.x^b.x,y:0n,u:a.u^b.u,v:0n};
    function sum(x,y,z,w){
      if(sign===2)[z,w]=[w,z];
      const e=~(x|y),f=~(z|w);
      return [(x&f)|(e&z)|(y&w),(y&f)|(e&w)|(x&z)];
    }
    const [x,y]=sum(a.x,a.y,b.x,b.y),[u,v]=sum(a.u,a.v,b.u,b.v);
    return {x,y,u,v};
  };
  const norm=(a,k)=>a.x&k?a:{x:a.y,y:a.x,u:a.v,v:a.u};
  const lambda=a=>Array.from({length:s.n},(_,r)=>a.u&bit(r)?1:a.v&bit(r)?2:0);
  const rhs=a=>a.x&R?1:a.y&R?2:0;
  const base=new Map(),post=z.post.map(q=>q.reduce((v,j)=>v|bit(j),0n));
  for(const r of z.U){
    let a={x:post[r]|R,y:0n,u:bit(r),v:0n};
    while(true){
      T.affinePivots++;
      const v=(a.x|a.y)&mask,k=v&-v;
      if(!k){if(rhs(a))return {kind:"affine-refusal",p,lambda:lambda(a)};break;}
      if(!base.has(k)){base.set(k,norm(a,k));break;}
      // subtract pivot-normalized row, coefficient 1 or 2.
      a=add(a,base.get(k),p===2?1:(a.x&k?2:1));
    }
  }
  const keys=[...base.keys()].sort((a,b)=>a>b?-1:a<b?1:0),done=[],forms=new Map();
  for(const k of keys){
    let a=base.get(k);
    for(const [l,b] of done){
      T.affinePivots++;
      if((a.x|a.y)&l)a=add(a,b,p===2?1:(a.x&l?2:1));
    }
    done.push([k,a]);forms.set(k,a);
    const support=(a.x|a.y)&mask,b=rhs(a);
    // The normal is entirely contained in an original row, so exactly one
    // original payer is chosen there. No assumption of affine integrality.
    for(const r of s.C[idx(k)]){
      T.affineRowChecks++;
      if(support&~post[r])continue;
      const removed=z.post[r].filter(j=>(a.x&bit(j)?1:a.y&bit(j)?2:0)!==b);
      if(removed.length)return {kind:"affine-contract",p,lambda:lambda(a),row:r,removed};
    }
  }

  if(!projected)return null;
  // Eliminate free forms with local payer coefficients and original row provenance.
  const checks=[],deleted=new Set();
  for(const r of z.U){
    const K=new Map();
    for(const j of z.post[r]){
      const k=bit(j),a=forms.get(k);
      // Pivot: x_j + free = rhs. Nonpivot: x_j - x_j = 0.
      let f=a?{x:a.x^k,y:a.y,u:a.u,v:a.v}:{x:p===2?k:0n,y:p===3?k:0n,u:0n,v:0n};
      let local={x:k,y:0n,u:0n,v:0n};
      while(true){
        T.projectedPivots++;
        const free=(f.x|f.y)&mask,h=free&-free;
        if(!h){
          const b=rhs(f),removed=z.post[r].filter(j=>(local.x&bit(j)?1:local.y&bit(j)?2:0)!==b);
          if(removed.some(j=>!deleted.has(j))){
            checks.push({row:r,lambda:lambda(f),removed});
            for(const j of removed)deleted.add(j);
          }
          break;
        }
        if(!K.has(h)){K.set(h,{f:norm(f,h),local:f.x&h?local:norm(local,0n)});break;}
        const q=K.get(h),sign=p===2?1:(f.x&h?2:1);
        f=add(f,q.f,sign);local=add(local,q.local,sign);
      }
    }
  }
  if(deleted.size)return {kind:"projected-contract",p,checks,removed:z.A.filter(j=>deleted.has(j))};
  return null;
}

function solve(C,n,cuts,opts={}){
  const s=prepare(C,n,cuts,opts.bank),pins=opts.pins||[],cap=opts.nodes??1000,limit=opts.trials??64;
  const T={nodes:0,trials:0,priceTerms:0,rowScans:0,dualLeaves:0,emptyLeaves:0,branches:0,priceRemoved:0,affineRemoved:0,affineRefusals:0,affinePivots:0,affineWordOps:0,affineRowChecks:0,projectedPivots:0,projectedRemoved:0,coupledScans:0,coupledRemoved:0,coupledRefusals:0,contractions:0};
  function go(J,E=new Set()){
    if(T.nodes>=cap)return {kind:"unknown"};
    T.nodes++;const z=state(s,J,E);
    if(!z.U.length){
      if(z.d.some(Boolean)){const i=z.d.findIndex(Boolean);return {kind:"demand",i};}
      return {kind:"witness",W:J.slice()};
    }
    const row=z.U.reduce((r,t)=>z.post[t].length<z.post[r].length?t:r);
    if(!z.post[row].length){T.emptyLeaves++;return {kind:"empty",row};}
    const q=propose(s,z,T,limit);
    if(q&&q.margin>0){T.dualLeaves++;return {kind:"dual",a:q.a,u:q.u};}
    if(opts.integral!==false){
      if(q){
        const x=charge(s,z,q);
        if(x.removed.length){
          T.priceRemoved+=x.removed.length;T.contractions++;
          return {kind:"price-contract",a:q.a,u:q.u,removed:x.removed,
            child:go(J,new Set([...E,...x.removed]))};
        }
      }
      if(q&&opts.coupled!==false){
        const a=coupledCharge(s,z,q,T);
        if(a.refuse){T.coupledRefusals++;return {kind:"coupled-refusal",a:q.a,u:q.u};}
        if(a.removed.length){T.coupledRemoved+=a.removed.length;T.contractions++;return {kind:"coupled-contract",a:q.a,u:q.u,removed:a.removed,child:go(J,new Set([...E,...a.removed]))};}
      }
      for(const p of [2,3]){
        const a=affine(s,z,p,T,opts.projected!==false);
        if(!a)continue;
        if(a.kind==="affine-refusal"){T.affineRefusals++;return a;}
        T.affineRemoved+=a.removed.length;if(a.kind==="projected-contract")T.projectedRemoved+=a.removed.length;T.contractions++;
        return {...a,child:go(J,new Set([...E,...a.removed]))};
      }
    }
    // The row split covers every possible original continuation.
    // Price is a heuristic only, never used as an uncertified exclusion.
    const rank=j=>q?q.p[j]:z.d.reduce((v,d,i)=>v+(d&&!s.D[i].V.has(j)?1:0),0);
    const choices=z.post[row].slice().sort((j,k)=>rank(k)-rank(j)||j-k);
    T.branches++;const children=[];
    for(const j of choices){const proof=go(J.concat(j),E);children.push({j,proof});const st=status(proof);if(st!=="REFUSED_GIVEN_CUTS")break;}
    return {kind:"branch",row,children};
  }
  const proof=go(pins);return {status:status(proof),proof,T};
}
function status(p){
  if(p.kind==="unknown")return "UNKNOWN";
  if(p.kind==="witness")return "WITNESS";
  if(p.kind==="price-contract"||p.kind==="affine-contract"||p.kind==="projected-contract"||p.kind==="coupled-contract")return status(p.child);
  if(p.kind==="branch"){const last=p.children.at(-1);return last?status(last.proof):"UNKNOWN";}
  return "REFUSED_GIVEN_CUTS";
}
// Independent replay reconstructs original row sets, not the price optimizer.
function replay(C,n,cuts,opts,out){
  const s=prepare(C,n,cuts,opts.bank),bank=new Set(s.bank),S=C.map(c=>new Set(c)),D=s.D;
  let checked=0;
  function visit(J,p,E=new Set()){
    checked++;const occupied=new Set();
    for(const j of J){if(!bank.has(j))throw Error("outside bank");for(const r of S[j]){if(occupied.has(r))throw Error("overlap");occupied.add(r);}}
    const U=new Set(Array.from({length:n},(_,r)=>r).filter(r=>!occupied.has(r)));
    const A=[...bank].filter(j=>!E.has(j)&&[...S[j]].every(r=>U.has(r)));
    const d=D.map(c=>Math.max(0,c.min-J.filter(j=>!c.V.has(j)).length));
    if(p.kind==="unknown")return "UNKNOWN";
    if(p.kind==="witness"){
      if(U.size||d.some(Boolean)||p.W.length!==J.length||p.W.some((j,i)=>j!==J[i]))throw Error("bad witness");
      return "WITNESS";
    }
    if(p.kind==="demand"){if(!Number.isInteger(p.i)||p.i<0||p.i>=d.length||U.size||!d[p.i])throw Error("bad terminal demand");return "REFUSED_GIVEN_CUTS";}
    if(p.kind==="empty"){if(!U.has(p.row)||A.some(j=>S[j].has(p.row)))throw Error("bad empty");return "REFUSED_GIVEN_CUTS";}
    if(["dual","price-contract","coupled-refusal","coupled-contract"].includes(p.kind)){
      if(p.a.length!==D.length||p.u.length!==n||[...p.a,...p.u].some(x=>!Number.isSafeInteger(x)||x<0))throw Error("bad dual");
      const a=p.a.map(BigInt),u=p.u.map(BigInt);
      const gaps=new Map();
      for(const j of A){
        let price=0n;for(let i=0;i<D.length;i++)if(!D[i].V.has(j))price+=a[i];
        const gap=[...S[j]].reduce((v,r)=>v+u[r],0n)-3n*price;
        if(gap<0n)throw Error("dual column");gaps.set(j,gap);
      }
      const B=[...U].reduce((v,r)=>v+u[r],0n)-3n*d.reduce((v,x,i)=>v+BigInt(x)*a[i],0n);
      if(p.kind==="dual"){if(B>=0n)throw Error("dual margin");return "REFUSED_GIVEN_CUTS";}
      if(B<0n)throw Error("negative contraction budget");
      if(p.kind.startsWith("coupled")){
        // Independently construct the compatible residual carrier, then
        // sum row minima. No call to the acquisition algorithm.
        const lower=(available,rows)=>{
          let total=0n;
          for(const r of rows){
            const payers=available.filter(j=>S[j].has(r));
            if(!payers.length)return null;
            total+=payers.reduce((v,j)=>gaps.get(j)<v?gaps.get(j):v,gaps.get(payers[0]));
          }
          return total;
        };
        const L=lower(A,U);
        if(p.kind==="coupled-refusal"){if(L!==null&&L<=3n*B)throw Error("coupled refusal");return "REFUSED_GIVEN_CUTS";}
        if(L===null||L>3n*B)throw Error("coupled root");
        const R=A.filter(j=>{
          const remain=A.filter(k=>[...S[k]].every(r=>!S[j].has(r)));
          const L=lower(remain,[...U].filter(r=>!S[j].has(r)));
          return L===null||3n*gaps.get(j)+L>3n*B;
        });
        if(!R.length||R.length!==p.removed.length||R.some((j,i)=>j!==p.removed[i]))throw Error("coupled contraction");
        return visit(J,p.child,new Set([...E,...R]));
      }
      const R=A.filter(j=>gaps.get(j)>B);
      if(!R.length||R.length!==p.removed.length||R.some((j,i)=>j!==p.removed[i]))throw Error("price contraction");
      return visit(J,p.child,new Set([...E,...R]));
    }
    if(p.kind==="projected-contract"){
      const prime=p.p,deleted=new Set();
      if(![2,3].includes(prime)||!p.checks.length)throw Error("projected prime");
      for(const q of p.checks){
        if(!U.has(q.row)||q.lambda.length!==n||q.lambda.some((v,r)=>!Number.isInteger(v)||v<0||v>=prime||(!U.has(r)&&v)))throw Error("projected normal");
        const b=[...U].reduce((v,r)=>(v+q.lambda[r])%prime,0);
        const coeff=j=>[...S[j]].reduce((v,r)=>(v+q.lambda[r])%prime,0);
        if(A.some(j=>!S[j].has(q.row)&&coeff(j)))throw Error("projected support");
        const R=A.filter(j=>S[j].has(q.row)&&coeff(j)!==b);
        if(!R.length||R.length!==q.removed.length||R.some((j,i)=>j!==q.removed[i]))throw Error("projected exclusions");
        for(const j of R)deleted.add(j);
      }
      const R=A.filter(j=>deleted.has(j));
      if(!R.length||R.length!==p.removed.length||R.some((j,i)=>j!==p.removed[i]))throw Error("projected union");
      return visit(J,p.child,new Set([...E,...R]));
    }
    if(p.kind==="affine-refusal"||p.kind==="affine-contract"){
      const prime=p.p;
      if(![2,3].includes(prime)||p.lambda.length!==n||p.lambda.some((v,r)=>!Number.isInteger(v)||v<0||v>=prime||(!U.has(r)&&v)))throw Error("affine normal");
      const b=[...U].reduce((v,r)=>(v+p.lambda[r])%prime,0);
      const coeff=j=>[...S[j]].reduce((v,r)=>(v+p.lambda[r])%prime,0);
      if(p.kind==="affine-refusal"){
        if(!b||A.some(j=>coeff(j)))throw Error("affine refusal");
        return "REFUSED_GIVEN_CUTS";
      }
      if(!U.has(p.row)||A.some(j=>!S[j].has(p.row)&&coeff(j)))throw Error("affine row support");
      const R=A.filter(j=>S[j].has(p.row)&&coeff(j)!==b);
      if(!R.length||R.length!==p.removed.length||R.some((j,i)=>j!==p.removed[i]))throw Error("affine contraction");
      return visit(J,p.child,new Set([...E,...R]));
    }
    if(p.kind!=="branch"||!U.has(p.row)||!p.children.length)throw Error("bad split");
    const choices=new Set(A.filter(j=>S[j].has(p.row)));let last="REFUSED_GIVEN_CUTS";
    for(const {j,proof} of p.children){if(last!=="REFUSED_GIVEN_CUTS"||!choices.delete(j))throw Error("bad child");last=visit(J.concat(j),proof,E);}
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
return {prepare,state,prices,propose,charge,coupledCharge,affine,solve,replay,controls};
}
const E=engine();
if(typeof module!=="undefined")module.exports=E;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("fs");
 if(process.argv[2]==="test")console.log(JSON.stringify(E.controls()));
 else {const x=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const o=E.solve(x.columns,x.n,x.cuts,x.options||{});o.replay=E.replay(x.columns,x.n,x.cuts,x.options||{},o);console.log(JSON.stringify(o));}
}
