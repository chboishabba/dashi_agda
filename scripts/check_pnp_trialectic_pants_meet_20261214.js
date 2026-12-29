'use strict';
// Johl Brown / DASHI. Original boundary-conditioned two-origin packing.
// Classical bipartite matching; domain-specific costed pullback and paths.
// All costs and seam residuals refer to original integer payments.
const Bidi=require("./check_pnp_bidi_partition_synthesis_20261214.js");
const ck=(v,m)=>{if(!v)throw Error(m)};
function prepare(S,L,R,pay=()=>{}){
 let la=Bidi.replay(S,L,pay),ra=Bidi.replay(S,R,pay),left=new Set(L),A=L.slice(),B=R.filter(i=>!left.has(i)),ai=new Map(A.map((i,j)=>[i,j])),bi=new Map(B.map((i,j)=>[i,j])),union=new Set(A.concat(B));pay(A.length+B.length);
 let adj=A.map(i=>{let b=new Set();for(let r of S.C[i]){pay();let j=bi.get(ra[r]);if(j!==undefined)b.add(j)}return [...b]});
 let p=new Int32Array(A.length).fill(-1),q=new Int32Array(B.length).fill(-1),seen=new Int32Array(B.length),epoch=0;
 function aug(i,p,q,db){pay();for(let j of adj[i]){pay();if(db[j]||seen[j]===epoch)continue;seen[j]=epoch;if(q[j]<0||aug(q[j],p,q,db)){p[i]=j;q[j]=i;return true}}return false}
 let matching=0,empty=new Uint8Array(B.length);for(let i=0;i<A.length;i++){epoch++;if(aug(i,p,q,empty))matching++}
 let optimum=A.length+B.length-matching;
 function blockers(c){let a=new Set(),b=new Set();for(let r of S.C[c]){pay();let i=ai.get(la[r]),j=bi.get(ra[r]);if(i!==undefined)a.add(i);if(j!==undefined)b.add(j)}return {a:[...a],b:[...b]}}
 // Surviving original matching provides a certified upper bound on
 // the conditional packing before doing any further augmentation.
 function bound(a,b){let db=new Set(b),removed=0;for(let i of a){pay();if(p[i]>=0)removed++}let da=new Set(a);for(let j of b){pay();if(q[j]>=0&&!da.has(q[j]))removed++}return optimum-a.length-b.length+removed}
 function conditioned(D,trace=false,known=null){
  let a=new Set(),b=new Set(),rows=new Set();
  for(let c of D){pay();ck(!union.has(c),"boundary outside original origins");for(let r of S.C[c]){pay();ck(!rows.has(r),"boundary disjoint");rows.add(r)}let z=known?.get(c)??blockers(c);for(let i of z.a)a.add(i);for(let j of z.b)b.add(j)}
  let da=new Uint8Array(A.length),db=new Uint8Array(B.length),P=p.slice(),Q=q.slice(),m=matching;pay(A.length+B.length);
  for(let i of a){pay();da[i]=1;if(P[i]>=0){Q[P[i]]=-1;P[i]=-1;m--}}
  for(let j of b){pay();db[j]=1;if(Q[j]>=0){P[Q[j]]=-1;Q[j]=-1;m--}}
  for(let i=0;i<A.length;i++){pay();if(!da[i]&&P[i]<0){epoch++;if(aug(i,P,Q,db))m++}}
  let size=A.length+B.length-a.size-b.size-m,loss=optimum-size;
  if(!trace)return {size,loss,total:size+D.length};
  let zl=new Uint8Array(A.length),zr=new Uint8Array(B.length),queue=[];
  for(let i=0;i<A.length;i++){pay();if(!da[i]&&P[i]<0){zl[i]=1;queue.push(i)}}
  for(let t=0;t<queue.length;t++){let i=queue[t];for(let j of adj[i]){pay();if(db[j]||P[i]===j||zr[j])continue;zr[j]=1;ck(Q[j]>=0,"conditioned maximum");if(!zl[Q[j]]){zl[Q[j]]=1;queue.push(Q[j])}}}
  let leftPath=A.filter((_,i)=>!da[i]&&zl[i]),rightPath=B.filter((_,j)=>!db[j]&&!zr[j]);pay(A.length+B.length);
  let cover=A.filter((_,i)=>!da[i]&&!zl[i]).length+B.filter((_,j)=>!db[j]&&zr[j]).length;ck(cover===m&&leftPath.length+rightPath.length===size,"conditioned dual");
  for(let i=0;i<A.length;i++)if(!da[i])for(let j of adj[i]){pay();if(!db[j])ck(!zl[i]||zr[j],"conditioned edge covered")}
  let chosen=leftPath.concat(rightPath,D),actual=Bidi.replay(S,chosen,pay),lp=Bidi.replay(S,leftPath,pay),rp=Bidi.replay(S,rightPath,pay),bp=Bidi.replay(S,D,pay),seam=[];
  for(let r=0;r<S.n;r++){pay();let l=Number(lp[r]>=0),b=Number(bp[r]>=0),rr=Number(rp[r]>=0),residual=1-l-b-rr;ck(residual>=0&&Number(actual[r]<0)===residual,"integer seam replay");
   ck(1-Number(la[r]>=0)-Number(ra[r]>=0&&!left.has(ra[r]))-(l-Number(la[r]>=0))-(rr-Number(ra[r]>=0&&!left.has(ra[r])))-b===residual,"signed seam balance");seam.push({row:r,left:l,meet:b,right:rr,residual,signLeft:l-Number(la[r]>=0),signRight:rr-Number(ra[r]>=0&&!left.has(ra[r])),signMeet:b,zeroResidual:residual===0,zeroLeft:l===Number(la[r]>=0),zeroRight:rr===Number(ra[r]>=0&&!left.has(ra[r]))})}
  return {size,loss,total:chosen.length,chosen,leftPath,rightPath,meetPath:D.slice(),seam,matching:m}
 }
 return {S,A,B,union,optimum,blockers,bound,conditioned}
}
// Search only the declared boundary family, using conditional cost
// of the entire two-origin fibre, NOT the unconditioned optimum phase.
function pull(S,L,R,cap=100000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},queries=0,bounds=0,pairs=0,lossy=0,candidates=0,best=null;
 const result=(status,extra={})=>({status,work,queries,bounds,pairs,lossy,candidates,...extra});
 try{
  let F=prepare(S,L,R,pay),base=F.conditioned([],true),K=opt.maxExtra??2;ck(Number.isInteger(K)&&K>=1&&K<=2,"costed boundary scope");let known=new Map(),valid=[],baseHoles=new Set(base.seam.filter(s=>s.residual).map(s=>s.row));
  let outside=opt.outside??S.C.map((_,i)=>i);pay(outside.length);
  // Ordering only: outstanding original zero-modes first.
  let score=new Map();for(let i of outside){pay();score.set(i,S.C[i].reduce((s,r)=>s+Number(baseHoles.has(r)),0))}
  outside=outside.slice().sort((a,b)=>{pay();return score.get(b)-score.get(a)||a-b});
  for(let c of outside){pay();if(F.union.has(c))continue;let z=F.blockers(c);known.set(c,z);bounds++;if(F.optimum-F.bound(z.a,z.b)>=K)continue;
   queries++;let q=F.conditioned([c],false,known);if(q.loss>=K)continue;valid.push({c,loss:q.loss,z});candidates++;
   if(q.total>F.optimum){best=[c];if(opt.first!==false)break}
  }
  if(!best&&K>=2)outer:for(let i=0;i<valid.length;i++)for(let j=i+1;j<valid.length;j++){
   let u=valid[i],v=valid[j];pay();pairs++;if(S.C[u.c].some(r=>S.C[v.c].includes(r)))continue;let a=[...new Set(u.z.a.concat(v.z.a))],b=[...new Set(u.z.b.concat(v.z.b))];bounds++;if(F.optimum-F.bound(a,b)>=2)continue;
   queries++;let q=F.conditioned([u.c,v.c],false,known);if(q.total>F.optimum){best=[u.c,v.c];lossy=Number(q.loss>0);break outer}
  }
  if(best){let q=F.conditioned(best,true,known);ck(q.total>F.optimum,"strict destination");return result("POINT",{...q,base:F.optimum,gain:q.total-F.optimum,receipt:destinationReceipt(S,L,R,q.chosen,pay)})}
  return result("REFUSED",{base:F.optimum})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function campaign(){
 let seed=369422,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,conditional:0,pulls:0,hits:0,lossy:0,caps:0};
 for(let t=0;t<600;t++){let n=3+rnd(9),m=1+rnd(11),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),F=prepare(S,L,R),U=[...F.union],O=C.map((_,i)=>i).filter(i=>!F.union.has(i)),best=F.optimum;
  let D=[[]];for(let i of O){D.push([i]);for(let j of O)if(i<j&&C[i].every(r=>!C[j].includes(r)))D.push([i,j])}
  for(let d of D){let opt=0;for(let a=0;a<2**U.length;a++){T.subsets++;let rows=new Set(d.flatMap(i=>C[i])),k=0,ok=true;for(let j=0;j<U.length;j++)if(a>>j&1){k++;for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}}if(ok)opt=Math.max(opt,k)}
   let z=F.conditioned(d,true);ck(z.size===opt&&z.total===opt+d.length,"conditioned optimum oracle");best=Math.max(best,z.total);T.conditional++;
  }
  let z=pull(S,L,R,1e7);ck(z.status!=="UNKNOWN"&&(z.status==="POINT")===(best>F.optimum),"bounded boundary acquisition");if(z.status==="POINT"){T.hits++;T.lossy+=z.lossy}if(z.work>0){ck(pull(S,L,R,z.work-1).status==="UNKNOWN","pants cap");T.caps++}T.sources++;T.pulls++
 }return T
}


// Known boundary row demand q in {0,1}^n, independently of either
// origin. Each origin is a disjoint packing, hence at most one owner
// per row. The F3 equations reduce to pins/complements with an exact
// Boolean lift; never admit the additional affine trit 2 solutions.
function knownMeet(S,L,R,need,pay=()=>{},phaseBits=null){
 let {n,C}=S,la=Bidi.replay(S,L,pay),ra=Bidi.replay(S,R,pay),A=L.slice(),a=new Set(A),B=R.filter(i=>!a.has(i)),U=A.concat(B),id=new Map(U.map((i,j)=>[i,j])),g=U.map(()=>[]),pin=new Int8Array(U.length).fill(-1),pinWhy=Array(U.length).fill(0n),pathWhy=Array(U.length).fill(0n),color=new Int8Array(U.length).fill(-1),component=new Int32Array(U.length).fill(-1),roots=[],members=[],edges=0,free=0;
 pay(n+U.length);ck(need.length===n,"known meet row scope");
 let conflict=0n;function set(i,v,r){pay();let b=1n<<BigInt(r);if(pin[i]>=0){if(pin[i]!==v){conflict=pinWhy[i]|b;return false}return true}pin[i]=v;pinWhy[i]=b;return true}
 for(let r=0;r<n;r++){
  pay();let v=need[r];ck(v===0||v===1,"exact boundary payment");
  let p=la[r]>=0?id.get(la[r]):-1,q=ra[r]>=0?id.get(ra[r]):-1;if(p===q)q=-1;
  let u=p>=0?p:q,w=p>=0?q:-1;
  if(!v){if(u>=0&&!set(u,0,r)||w>=0&&!set(w,0,r))return {status:"REFUSED",reason:"zero demand pin",core:conflict}}
  else if(u<0)return {status:"REFUSED",reason:"unpaid boundary row",core:1n<<BigInt(r)};
  else if(w<0){if(!set(u,1,r))return {status:"REFUSED",reason:"one demand pin",core:conflict}}
  else{g[u].push([w,r]);g[w].push([u,r]);edges++}
 }
 for(let i=0;i<U.length;i++){pay();if(color[i]>=0)continue;let index=roots.length,Q=[i],root=-1,rootWhy=0n;color[i]=0;component[i]=index;
  for(let t=0;t<Q.length;t++){let j=Q[t];pay();if(pin[j]>=0){let q=pin[j]^color[j];let why=pinWhy[j]|pathWhy[j];if(root>=0&&root!==q)return {status:"REFUSED",reason:"phase pin contradiction",core:rootWhy|why};root=q;rootWhy=why}
   for(let [k,r] of g[j]){pay();if(color[k]>=0){if(color[k]===color[j])return {status:"REFUSED",reason:"odd complement",core:pathWhy[j]|pathWhy[k]|1n<<BigInt(r)}}else{color[k]=color[j]^1;component[k]=index;pathWhy[k]=pathWhy[j]|1n<<BigInt(r);Q.push(k)}}
  }roots.push(root);members.push(Q);if(root<0)free++
 }
 function reopen(bits=null){let val=roots.slice(),at=0;for(let j=0;j<val.length;j++){pay();if(val[j]<0){let q=bits?bits[at]:0;ck(q===0||q===1,"binary phase lift");val[j]=q;at++}}if(bits)ck(at===bits.length,"phase address");
  let leftPath=[],rightPath=[];for(let j=0;j<U.length;j++){pay();if(val[component[j]]^color[j]){if(j<A.length)leftPath.push(U[j]);else rightPath.push(U[j])}}
  let chosen=leftPath.concat(rightPath),actual=Bidi.replay(S,chosen,pay);for(let r=0;r<n;r++){pay();ck(Number(actual[r]>=0)===need[r],"known meet original lift")}
  return {chosen,leftPath,rightPath,phase:val}
 }
 // Independent receipt: the requested local payment vector has one
 // unique preimage within each disjoint packing, obtained by postings.
 function predecessor(origin,mask){let rows=Bidi.replay(S,origin,pay),want=new Set();ck(mask.length===n,"predecessor scope");
  for(let r=0;r<n;r++){pay();ck(mask[r]===0||mask[r]===1,"predecessor bool");if(mask[r]){if(rows[r]<0)return null;want.add(rows[r])}}
  for(let i of want)for(let r of C[i]){pay();if(!mask[r])return null}return [...want]
 }
 let z=reopen(phaseBits),lp=Bidi.replay(S,z.leftPath,pay),rp=Bidi.replay(S,z.rightPath,pay),lm=Array.from(lp,v=>Number(v>=0)),rm=Array.from(rp,v=>Number(v>=0)),pl=predecessor(A,lm),pr=predecessor(B,rm);
 ck(pl&&pr&&pl.length===z.leftPath.length&&pr.length===z.rightPath.length,"predecessor lift");pay(n);
 return {status:"POINT",...z,free,components:roots.length,edges,roots,color:Array.from(color),component:Array.from(component),reopen,predecessor,normalizedOrigins:[A,B]}
}
function knownCampaign(){
 let seed=369142,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,hits:0,reopens:0,refused:0,predecessors:0};
 for(let t=0;t<600;t++){let n=3+rnd(8),m=1+rnd(10),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),U=[...new Set(L.concat(R))],by=new Map();
  for(let x=0;x<2**U.length;x++){T.subsets++;let p=new Uint8Array(n),ok=true,ids=[];for(let j=0;j<U.length;j++)if(x>>j&1){ids.push(U[j]);for(let r of C[U[j]]){if(p[r])ok=false;p[r]=1}}if(ok){let key=Array.from(p).join("");if(!by.has(key))by.set(key,new Set());by.get(key).add(ids.slice().sort((a,b)=>a-b).join(","))}}
  let queries=[...by.keys(),Array.from({length:n},()=>rnd(2)).join("")];
  for(let key of queries){let q=Array.from(key,Number),z=knownMeet(S,L,R,q),expected=by.get(key);ck((z.status==="POINT")===Boolean(expected),"known exact feasibility");T.queries++;
   if(!expected){T.refused++;ck(z.core!==undefined&&z.core!==0n,"nonempty original failure core");for(let other of by.keys()){let same=true;for(let r=0;r<n;r++)if(z.core>>BigInt(r)&1n&&other[r]!==key[r])same=false;ck(!same,"failure core excludes every agreeing actual predecessor");T.coreChecks=(T.coreChecks??0)+1}continue}T.hits++;ck(2**z.free===expected.size,"exact generated phase count");
   let have=new Set();for(let p=0;p<2**z.free;p++){let x=z.reopen(Array.from({length:z.free},(_,i)=>(p>>i)&1)),k=x.chosen.slice().sort((a,b)=>a-b).join(",");ck(expected.has(k)&&!have.has(k),"known phase actual path");have.add(k);T.reopens++}
   for(let origin of z.normalizedOrigins){let m=Array.from(Bidi.replay(S,origin),i=>Number(i>=0));let x=z.predecessor(origin,m);ck(x&&x.length===origin.length,"local predecessor identity");T.predecessors++}
  }T.sources++
 }return T
}

// Exact known-boundary completion of two retained packing origins
// plus an arbitrary third original support bank. No fixed exterior.
// The boundary is the path of ORIGINAL column decisions; its row
// payment mask is pulled into both origin fibres. Unit consequences
// propagate backwards through every original row posting.
// When the third support is gone, use the exact two-origin lift.
function exteriorDual(S,L,R,certificate,K,pay=()=>{}){
 const {n,C}=S,Q=certificate.scale,y=certificate.weights,U=new Set(L.concat(R)),slack=[];
 ck(Number.isSafeInteger(Q)&&Q>0&&Number.isSafeInteger(K)&&K>=0&&y.length===n&&y.every(Number.isSafeInteger),"integer dual certificate shape");
 let B=0;for(let w of y){pay();B+=w;ck(Number.isSafeInteger(B),"integer dual bound overflow")}
 // Every positively priced global hit is replayed against the original
 // source. A bounded refusal is never accepted as a global core.
 let cores=[],inc=C.map(()=>[]);if(certificate.cores?.length)pay(C.length);
 for(let entry of certificate.cores??[]){
  pay();ck(Number.isSafeInteger(entry.weight)&&entry.weight>0&&Array.isArray(entry.bank)&&typeof entry.core==="string"&&/^[0-9a-f]+$/.test(entry.core),"core dual shape");
  let mask=BigInt("0x"+entry.core);ck(mask>0n&&!(mask>>BigInt(C.length)),"core dual original IDs");
  let minimum=entry.minimum??1;ck(Number.isInteger(minimum)&&minimum>=1&&minimum<=4,"bounded shell multiplicity");
  if(entry.proof==="affineShell"){
   let bank=new Set(entry.bank),outside=0n;for(let k=0;k<C.length;k++){pay(1+Math.ceil(C.length/32));if(!bank.has(k))outside|=1n<<BigInt(k)}
   ck(outside===mask,"shell complement scope");
   let z=shellAffineMeet(S,entry.bank,Number.MAX_SAFE_INTEGER,{maxExtra:minimum-1,maxFree:4,guardGroups:12},pay);
   ck(z.status==="REFUSED","replayed global shell cardinality proof")
  }else{
   ck(entry.proof===undefined&&minimum===1,"single hit proof scope");
   let z=bankMeet(S,L,R,entry.bank,Number.MAX_SAFE_INTEGER,{omittedProof:true},pay);
   ck(z.status==="REFUSED"&&z.core===mask,"replayed global omitted core")
  }
  let ids=[];for(let k=0;k<C.length;k++){pay(1+Math.ceil(C.length/32));if(mask>>BigInt(k)&1n){ids.push(k);inc[k].push(cores.length)}}
  cores.push({ids,weight:entry.weight,minimum});B+=entry.weight*minimum;ck(Number.isSafeInteger(B),"core bound overflow")
 }
 let budget=K*Q-B;ck(Number.isSafeInteger(budget),"integer dual budget overflow");let abs=BigInt(Q)*BigInt(K+n+1);for(let w of y){pay();abs+=BigInt(Math.abs(w))*BigInt(n+1)}for(let c of cores){pay();abs+=BigInt(c.weight)*BigInt(n+1+c.minimum)}ck(abs*3n<=BigInt(Number.MAX_SAFE_INTEGER),'exact dual arithmetic envelope');
 let bank=[];for(let i=0;i<C.length;i++){pay();let v=0;for(let r of C[i]){pay();v+=y[r];ck(Number.isSafeInteger(v),"integer dual column overflow")}for(let k of inc[i]){pay();v+=cores[k].weight;ck(Number.isSafeInteger(v),'core column overflow')}let d=(U.has(i)?0:Q)-v;ck(Number.isSafeInteger(d)&&d>=0,"original incidence dual inequality");slack.push(d);if(d<=budget)bank.push(i)}
 return {bound:B,scale:Q,budget,slack,bank,cores,inc,minimum:Math.max(0,Math.ceil(B/Q))};
}
function bankMeet(S,L,R,third,cap=200000,opt={},externalPay=()=>{}){
 return bankMeetInternal(S,L,R,third,cap,opt,externalPay);
}
function bankMeetInternal(S,L,R,third,cap=200000,opt={},externalPay=()=>{},verified=null){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},nodes=0,forced=0,pairQueries=0,pairExits=0,pairRefusals=0,branches=0,best=0,phaseBranches=0,phaseColumns=0,dualBound=null,dualBank=null,dualPruned=0,dualRejects=0,exteriorPruned=0,frontierVisits=0,residualDualPasses=0,residualDualRaised=0,residualDualPruned=0,residualDualRefusals=0,coreProofWork=0,coreForces=0,coreRefusals=0,coreOverpay=0,coreBranches=0;
 const {n,C}=S,m=C.length,result=(status,extra={})=>({status,work,nodes,forced,pairQueries,pairExits,pairRefusals,branches,best,phaseBranches,phaseColumns,dualBound,dualBank,dualPruned,dualRejects,exteriorPruned,frontierVisits,residualDualPasses,residualDualRaised,residualDualPruned,residualDualRefusals,coreProofWork,coreForces,coreRefusals,coreOverpay,coreBranches,...extra});
 try{
  ck(n%3===0,"uniform source");Bidi.replay(S,L,pay);Bidi.replay(S,R,pay);
  let a=new Set(L),b=new Set(R.filter(i=>!a.has(i))),U=[...new Set([...L,...R,...third])],post=Array.from({length:n},()=>[]),active=new Uint8Array(m),live=new Uint8Array(n).fill(1),kind=new Uint8Array(m),left=0,right=0,extra=0;pay(n+m+U.length);
  let K=opt.maxOutside??null,D=null,usedSlack=0,usedOutside=0,usedCore=0,hit=[],costBank=opt.costBank?new Set(opt.costBank):null;let costly=null;if(costBank){ck(K!==null&&!opt.dual&&!opt.omittedProof,'independent shell scope');for(let i of costBank){pay();ck(Number.isInteger(i)&&i>=0&&i<m,'original shell id')}for(let i of a){pay();ck(costBank.has(i),'left origin in shell')}for(let i of b){pay();ck(costBank.has(i),'right origin in shell')}costly=new Uint8Array(m);for(let i=0;i<m;i++){pay();costly[i]=Number(!costBank.has(i))}}const isOutside=i=>costly?costly[i]:Number(kind[i]===3);ck(K===null||Number.isSafeInteger(K)&&K>=0,'outside count scope');if(opt.dual||verified){ck(K!==null&&!opt.omittedProof&&!costBank,'dual bounded proof scope');let before=work;if(verified){ck(K<=verified.Kmax,'verified dual budget range');let budget=K*verified.D.scale-verified.D.bound,bank=[];for(let i=0;i<m;i++){pay();if(verified.D.slack[i]<=budget)bank.push(i)}D={...verified.D,budget,bank}}else D=exteriorDual(S,L,R,opt.dual,K,pay);coreProofWork=verified?0:work-before;hit=Array(D.cores.length).fill(0);dualBound=D.bound;if(D.budget<0)return result('REFUSED');let allowed=new Set(D.bank);for(let k=U.length-1;k>=0;k--){pay();if(!allowed.has(U[k])){U.splice(k,1);dualPruned++}}dualBank=U.length}ck(K===null||!opt.omittedProof,'bounded exterior not global omitted proof');
  for(let i of U){pay();ck(i>=0&&i<m,"original bank id");active[i]=1;kind[i]=a.has(i)?1:b.has(i)?2:3;if(kind[i]===1)left++;else if(kind[i]===2)right++;else extra++;for(let r of C[i]){pay();post[r].push(i)}}
  let omitted=null,failure=0n,coreRows=0,W=1+Math.ceil(m/32);if(opt.omittedProof){omitted=Array.from({length:n},()=>[]);pay(n+m);for(let i=0;i<m;i++){pay();if(kind[i])continue;for(let r of C[i]){pay();omitted[r].push(i)}}}
  let frontier=[],outsideFrontier=[],cut=0,outsideCut=false,mark=m+U.length+1;if(K!==null&&opt.dualFrontier){frontier=D?U.slice().sort((a,b)=>{pay();return D.slack[b]-D.slack[a]||a-b}):[];outsideFrontier=U.filter(i=>{pay();return isOutside(i)})}
  function outsideRow(r){if(!omitted)return 0n;let mask=0n;coreRows++;for(let i of omitted[r]){pay(W);if(C[i].every(q=>{pay();return live[q]}))mask|=1n<<BigInt(i)}return mask}
  function outsideCore(rows){let mask=0n;for(let r=0;r<n;r++){pay(W);if(rows>>BigInt(r)&1n)mask|=outsideRow(r)}return mask}
  let deg=Int32Array.from(post,q=>q.length),buckets=Array.from({length:Math.max(0,...post.map(p=>p.length))+1},()=>new Set()),chosen=[],trail=[],remaining=n;for(let r=0;r<n;r++){pay();buckets[deg[r]].add(r)}
  function remove(i){pay();if(!active[i])return;active[i]=0;trail.push(i);if(kind[i]===1)left--;else if(kind[i]===2)right--;else extra--;for(let r of C[i]){pay();if(live[r])buckets[deg[r]].delete(r);deg[r]--;if(live[r])buckets[deg[r]].add(r)}}
  function select(i){ck(active[i],"boundary choice");pay();chosen.push(i);if(K!==null)usedOutside+=isOutside(i);if(D){usedSlack+=D.slack[i];for(let k of D.inc[i]){pay();if(hit[k]++>=D.cores[k].minimum){usedCore+=D.cores[k].weight;coreOverpay+=D.cores[k].weight}}}for(let r of C[i]){pay();ck(live[r],"boundary disjoint");live[r]=0;buckets[deg[r]].delete(r);remaining--;trail.push(-r-1)}for(let r of C[i])for(let j of post[r])remove(j)}
  function undo(t,c){while(trail.length>t){let i=trail.pop();pay();if(i===mark){outsideCut=false}else if(i>=m){cut=i-m}else if(i<0){let r=-i-1;live[r]=1;remaining++;buckets[deg[r]].add(r)}else{active[i]=1;if(kind[i]===1)left++;else if(kind[i]===2)right++;else extra++;for(let r of C[i]){pay();if(live[r])buckets[deg[r]].delete(r);deg[r]++;if(live[r])buckets[deg[r]].add(r)}}}if(K!==null||D)for(let j=chosen.length-1;j>=c;j--){pay();let i=chosen[j];if(K!==null)usedOutside-=isOutside(i);if(D){usedSlack-=D.slack[i];for(let k of D.inc[i]){pay();if(--hit[k]>=D.cores[k].minimum)usedCore-=D.cores[k].weight}}}chosen.length=c}
  function reduceBudget(){
   if(usedOutside>K||D&&usedSlack+usedCore>D.budget)return false;
   if(opt.dualFrontier){
    if(D&&cut<frontier.length&&D.slack[frontier[cut]]>D.budget-usedSlack-usedCore){trail.push(m+cut);pay();while(cut<frontier.length&&D.slack[frontier[cut]]>D.budget-usedSlack-usedCore){pay();frontierVisits++;let i=frontier[cut++];if(active[i]){dualPruned++;remove(i)}}}
    if(usedOutside===K&&!outsideCut){trail.push(mark);outsideCut=true;pay();for(let i of outsideFrontier){pay();frontierVisits++;if(active[i]){exteriorPruned++;remove(i)}}}
   }else for(let i of U){pay();if(active[i]&&(usedOutside===K&&isOutside(i)||D&&D.slack[i]>D.budget-usedSlack-usedCore)){if(D&&D.slack[i]>D.budget-usedSlack-usedCore)dualPruned++;else exteriorPruned++;remove(i)}}
   return true;
  }
  // Conditional residual dual on the actual live original bank.
  // Raise one original row price at a time, paid from compatible column slack.
  // All remaining original covers satisfy the raised-bound identity.
  function residualDual(){
   residualDualPasses++;let w=D.slack.slice(),B=0;pay(m);
   let limit=D.budget-usedSlack-usedCore;
   for(let d=1;d<buckets.length;d++)for(let r of buckets[d]){pay();let v=Infinity;
    for(let i of post[r]){pay();if(active[i])v=Math.min(v,w[i])}
    ck(Number.isFinite(v)&&v>=0,"live residual dual");
    if(!v)continue;B+=v;residualDualRaised+=v;if(B>limit)return -1;
    for(let i of post[r]){pay();if(active[i])w[i]-=v}
   }
   let pruned=0;for(let i of U){pay();if(active[i]&&w[i]>limit-B){remove(i);pruned++;residualDualPruned++}}
   return pruned;
  }
  function pair(){
   let LL=L.filter(i=>{pay();return active[i]}),RR=R.filter(i=>{pay();return active[i]&&!a.has(i)});pairQueries++;
   let k=knownMeet(S,LL,RR,Array.from(live),pay);if(k.status==="POINT"){pairExits++;return {witness:chosen.concat(k.chosen),leftPath:k.leftPath,rightPath:k.rightPath,meetPath:chosen.slice()}}
   if(!extra){pairRefusals++;return {dead:true,core:omitted?outsideCore(k.core):0n}}
   let z=Bidi.join(S,LL,RR,pay);if(!omitted&&3*(z.X.length+extra)<remaining){pairRefusals++;return {dead:true}}
   return {open:true}
  }
  function pathScope(){return opt.residualDualRemaining===undefined||remaining<=opt.residualDualRemaining?0:-1}
  function dfs(){pay();nodes++;let t=trail.length,c=chosen.length,proof=0n;
   let row=-1,d=0,coreChoice=null;
   for(;;){
    best=Math.max(best,chosen.length);
    if(K!==null&&!reduceBudget()){dualRejects++;undo(t,c);return null}
    if(!remaining)return {witness:chosen.slice(),leftPath:[],rightPath:[],meetPath:chosen.slice()};
    for(d=0;d<buckets.length;d++){pay();if(buckets[d].size){row=buckets[d].values().next().value;break}}
    if(!d||!omitted&&3*(left+right+extra)<remaining){if(!d&&omitted)proof|=outsideRow(row);undo(t,c);failure=proof;return null}
    coreChoice=null;if(D&&D.cores.length&&opt.corePull){for(let k=0;k<D.cores.length;k++){pay();let need=D.cores[k].minimum-hit[k];if(need<=0)continue;let choices=[];for(let i of D.cores[k].ids){pay();if(active[i])choices.push(i)}if(choices.length<need){coreRefusals++;undo(t,c);return null}if(choices.length===need){coreChoice=choices;break}if(!coreChoice||choices.length<coreChoice.length)coreChoice=choices}if(coreChoice){let forcedCore=false;for(let k=0;k<D.cores.length;k++){pay();let need=D.cores[k].minimum-hit[k];if(need<=0)continue;let num=0,last=-1;for(let i of D.cores[k].ids){pay();if(active[i]){num++;last=i}}if(num===need){coreForces++;select(last);forcedCore=true;break}}if(forcedCore)continue}}
    if(D&&opt.dualRowBound){let debt=0;for(let r=0;r<n;r++){pay();if(!live[r])continue;let v=Infinity;for(let i of post[r]){pay();if(active[i])v=Math.min(v,D.slack[i])}debt+=v}if(debt>3*(D.budget-usedSlack-usedCore)){dualRejects++;undo(t,c);return null}}
    if(d!==1){if(D&&opt.residualDual&&(pathScope()>=0)){let z=residualDual();if(z<0){residualDualRefusals++;undo(t,c);return null}if(z)continue}break}
    let i=post[row].find(j=>{pay();return active[j]});ck(i!==undefined,"boundary unit");if(omitted)proof|=outsideRow(row);forced++;select(i)
   }
   // Query the whole remaining pair only if its cardinality bound
   // could be productive, or if it is the exact terminal carrier.
   if(!extra||(extra<=(opt.pairThreshold??8)&&3*(left+right)>=remaining)){
    let z=pair();if(z.witness)return z;if(z.dead){proof|=z.core??0n;undo(t,c);failure=proof;return null}
   }
   // Select the most constrained original row. Prefer, among equal
   // degrees, a row whose supply includes fewer third-bank choices.
   if(opt.coreBranch&&coreChoice&&coreChoice.length<d){let mid=trail.length,cm=chosen.length;coreChoice.sort((a,b)=>{pay();return D.slack[a]-D.slack[b]||a-b});for(let i of coreChoice){pay();if(!active[i])continue;let mt=trail.length;branches++;coreBranches++;select(i);let z=dfs();if(z)return z;undo(mt,cm);remove(i)}undo(mid,cm);undo(t,c);return null}
   if(d===2&&opt.phase!==false){
    let start=post[row].find(i=>{pay();return active[i]}),color=new Map([[start,0]]),Q=[start],parts=[[],[]],odd=false;
    for(let j=0;j<Q.length;j++){let i=Q[j],v=color.get(i);pay();parts[v].push(i);for(let r of C[i]){pay();if(!live[r]||deg[r]!==2)continue;if(omitted)proof|=outsideRow(r);for(let k of post[r]){pay();if(!active[k]||k===i)continue;if(color.has(k)){if(color.get(k)===v)odd=true}else{color.set(k,v^1);Q.push(k)}}}}
    if(odd){undo(t,c);failure=proof;return null}
    let choices=parts.filter(part=>{if(K!==null){let k=usedOutside,w=usedSlack;for(let i of part){pay();k+=isOutside(i);if(D)w+=D.slack[i]}if(k>K||D&&w>D.budget)return false}let rows=new Set();for(let i of part)for(let r of C[i]){pay();if(rows.has(r))return false;rows.add(r)}return true});
    choices.sort((a,b)=>{pay();return b.length-a.length});let mid=trail.length,cm=chosen.length;
    for(let part of choices){branches++;phaseBranches++;phaseColumns+=part.length;for(let i of part){ck(active[i],"collective phase");select(i)}let z=dfs();if(z)return z;proof|=failure;undo(mid,cm)}
    undo(t,c);failure=proof;return null
   }
   let rr=row,minExtra=Infinity;
   for(let r of buckets[d]){pay();let count=0;for(let i of post[r]){pay();if(active[i]&&isOutside(i))count++}if(count<minExtra){minExtra=count;rr=r}if(!count)break}
   let options=post[rr].filter(i=>{pay();return active[i]});options.sort((i,j)=>{pay();return (opt.dualOrder&&D?D.slack[i]-D.slack[j]:0)||isOutside(i)-isOutside(j)||Number(kind[i]===3)-Number(kind[j]===3)||i-j});
   let mid=trail.length,cm=chosen.length;if(omitted)proof|=outsideRow(rr);
   for(let i of options){branches++;select(i);let z=dfs();if(z)return z;proof|=failure;undo(mid,cm)}
   undo(t,c);failure=proof;return null
  }
  let z=dfs();if(!z){if(omitted)for(let i of U){pay(W);ck(!(failure>>BigInt(i)&1n),"phase proof outside bank")}return result("REFUSED",omitted?{core:failure,coreRows}: {})}
  let out=z.witness,rr=Bidi.replay(S,out,pay);ck(out.length*3===n&&rr.every(i=>i>=0),"original meet full replay");if(K!==null){let outside=0;for(let i of out){pay();outside+=Number(costBank?!costBank.has(i):!a.has(i)&&!b.has(i))}ck(outside<=K,'original bounded exterior replay')}
  // Original split retained: the path may commit either origin or
  // third-bank columns. It is not a privileged fixed exterior.
  let own=[[],[],[]];for(let i of out){pay();own[kind[i]-1].push(i)}
  return result("WITNESS",{chosen:out,paths:own,boundary:z.meetPath,pairPaths:[z.leftPath,z.rightPath],receipt:destinationReceipt(S,L,R,out,pay)})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function dualSectionSession(S,L,R,certificate,Kmax,cap){
 let work=0,stop=Symbol(),pay=(k=1)=>{if(k>cap-work)throw stop;work+=k};
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&Number.isSafeInteger(Kmax)&&Kmax>=0,"dual section scope");
  // Copy the original incidence and origin identities. No caller can
  // mutate or supply the verified section after this admission.
  let C=S.C.map(c=>{pay(c.length+1);return c.slice()}),source=Bidi.source(S.n,C,pay),left=L.slice(),right=R.slice();pay(left.length+right.length);Bidi.replay(source,left,pay);Bidi.replay(source,right,pay);
  let D=exteriorDual(source,left,right,certificate,Kmax,pay),verified={Kmax,D},all=C.map((_,i)=>i);pay(C.length);
  const openWork=work;
  return {status:"VERIFIED",work:openWork,bound:D.bound,minimum:D.minimum,
   query(K,allowance,opt={}){
    ck(Number.isSafeInteger(K)&&K>=0&&K<=Kmax&&Number.isSafeInteger(allowance)&&allowance>=0,"dual section query");
    ck(!opt.dual&&!opt.costBank&&!opt.omittedProof,"immutable verified scope");
    let q=bankMeetInternal(source,left,right,all,Math.min(allowance,cap-work),{...opt,maxOutside:K,dualFrontier:true},()=>{},verified);work+=q.work;
    return {...q,totalWork:work,remaining:cap-work}
   },
   state(){return {work,openWork,remaining:cap-work}}
  }
 }catch(e){if(e===stop)return {status:"UNKNOWN",work};throw e}
}

function bankMeetCampaign(){
 let seed=369978,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0,pairQueries:0,pairExits:0};
 for(let t=0;t<700;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),third=C.map((_,i)=>i).filter(()=>rnd(2)),U=[...new Set(L.concat(R,third))],hit=false;
  for(let a=0;a<2**U.length;a++){T.subsets++;let rows=new Set(),ok=true;for(let j=0;j<U.length;j++)if(a>>j&1)for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}if(ok&&rows.size===n)hit=true}
  let z=bankMeet(S,L,R,third,1e7);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"bank meet oracle");if(hit)T.hits++;else T.refused++;
  T.pairQueries+=z.pairQueries;T.pairExits+=z.pairExits;if(z.work){ck(bankMeet(S,L,R,third,z.work-1).status==="UNKNOWN","bank meet cap");T.caps++}T.sources++
 }return T
}


// Exact quotient of F3^rows by the ORIGINAL two-origin incidence
// image. Each row has 0, 1 or 2 owners. Spanning-tree forms retain
// the two signs separately; non-tree and extra pin normals are the
// actual cokernel. No enumeration of the affine carrier.
const z3=[0n,0n];
function add3(a,b){let [p,n]=a,[q,s]=b,u=~(p|n),v=~(q|s);return [(p&v)|(u&q)|(n&s),(n&v)|(u&s)|(p&q)]}
const neg3=a=>[a[1],a[0]],sub3=(a,b)=>add3(a,neg3(b)),eq3=(a,b)=>a[0]===b[0]&&a[1]===b[1],key3=a=>a[0]+":"+a[1];
function boundaryQuotient(S,L,R,pay=()=>{}){
 let {n,C}=S,la=Bidi.replay(S,L,pay),ra=Bidi.replay(S,R,pay),A=L.slice(),left=new Set(A),B=R.filter(i=>!left.has(i)),U=A.concat(B),id=new Map(U.map((i,j)=>[i,j])),g=U.map(()=>[]),pins=U.map(()=>[]),edges=[],normals=[],missing=[],W=1+Math.ceil(n/32);
 let rowBits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),ord=new Map(rowBits.map((x,i)=>[x,i]));pay(n+U.length);
 let e=r=>[rowBits[r],0n],add=(a,b)=>{pay(W);return add3(a,b)},sub=(a,b)=>{pay(W);return sub3(a,b)},append=a=>{pay(W);if(a[0]||a[1])normals.push(a)};
 for(let r=0;r<n;r++){pay();let u=la[r]>=0?id.get(la[r]):-1,v=ra[r]>=0?id.get(ra[r]):-1;if(u===v)v=-1;if(u<0){u=v;v=-1}
  if(u<0){missing.push(r);append(e(r))}
  else if(v<0)pins[u].push(r);
  else{g[u].push([v,r]);g[v].push([u,r]);edges.push([u,v,r])}
 }
 let color=new Int8Array(U.length).fill(-1),h=Array(U.length),root=Array(U.length),unpinned=0;
 for(let i=0;i<U.length;i++){pay();if(color[i]>=0)continue;let Q=[i],fixed=null;color[i]=0;h[i]=z3;root[i]=i;
  for(let j=0;j<Q.length;j++){let u=Q[j];for(let [v,r] of g[u]){pay();if(color[v]<0){color[v]=color[u]^1;h[v]=sub(e(r),h[u]);root[v]=i;Q.push(v)}else ck(color[v]!==color[u],"bipartite quotient")}
   for(let r of pins[u]){let t=sub(e(r),h[u]);if(color[u])t=neg3(t);if(fixed===null)fixed=t;else append(sub(t,fixed))}
  }if(fixed===null)unpinned++;
 }
 for(let [u,v,r] of edges){pay();append(sub(sub(e(r),h[u]),h[v]))}
 ck(normals.length===n-U.length+unpinned,"cokernel rank");
 let rowSig=Array.from({length:n},()=>[0n,0n]),dim=normals.length,V=1+Math.ceil(dim/32);
 for(let j=0;j<dim;j++){let bit=1n<<BigInt(j);for(let s=0;s<2;s++){let a=normals[j][s];while(a){pay(W+V);let p=a&-a;a^=p;rowSig[ord.get(p)][s]|=bit}}}
 function signature(rows){let v=z3;for(let r of rows){pay(V);v=add3(v,rowSig[r])}return v}
 function image(rhs){let v=z3;ck(rhs.length===n,"quotient rhs");for(let r=0;r<n;r++){pay(V);let x=rhs[r];ck(x===0||x===1||x===2,"ternary rhs");if(x)v=add3(v,x===1?rowSig[r]:neg3(rowSig[r]))}return v}
 for(let i of U){ck(eq3(signature(C[i]),z3),"origin image normal")}
 let target=signature(Array.from({length:n},(_,i)=>i));
 return {A,B,U,dim,missing,target,signature,image,normals,rank:U.length-unpinned}
}
// Pull complementary signed boundary signatures, then the exact
// ORIGINAL Boolean predecessor of each origin. Supports up to four
// outside triples; no completeness outside this explicit family.
function affinePull(S,L,R,cap=300000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},queries=0,pairVisits=0,syndromeHits=0,liftRefusals=0,prefixes=0,dim=0,missing=0,columns=0,found=null;
 const result=(status,extra={})=>({status,work,queries,pairVisits,syndromeHits,liftRefusals,prefixes,dim,missing,columns,...extra});
 try{
  const {n,C,post}=S;ck(n%3===0,"uniform source");let Q=boundaryQuotient(S,L,R,pay),K=opt.maxExtra??4;ck(Number.isInteger(K)&&K>=0&&K<=4,"bounded boundary width");dim=Q.dim;missing=Q.missing.length;let W=1+Math.ceil((n+dim)/32);
  let union=new Set(Q.U),Cands=[],byId=new Map(),single=new Map(),seen=new Set(),missingMask=Q.missing.reduce((a,r)=>a|1n<<BigInt(r),0n);
  for(let i of new Set(opt.outside??C.map((_,i)=>i))){pay();if(union.has(i))continue;let s=Q.signature(C[i]),mask=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n),v={id:i,s,mask,index:Cands.length};Cands.push(v);byId.set(i,v);let key=key3(s);pay(W);if(!single.has(key))single.set(key,[]);single.get(key).push(v)}
  columns=Cands.length;
  function test(D,mask){pay(W);let key=D.map(v=>v.id).sort((a,b)=>a-b).join(",");if(seen.has(key))return false;seen.add(key);syndromeHits++;
   let need=Array.from({length:n},(_,r)=>Number(!(mask>>BigInt(r)&1n)));pay(n);queries++;let z=knownMeet(S,L,R,need,pay);if(z.status!=="POINT"){liftRefusals++;return false}
   let boundary=D.map(v=>v.id),chosen=z.chosen.concat(boundary),p=Bidi.replay(S,chosen,pay);ck(chosen.length*3===n&&p.every(i=>i>=0),"affine pull full original replay");
   found={chosen,meetPath:boundary,leftPath:z.leftPath,rightPath:z.rightPath,phase:z.phase,free:z.free,knownPayment:need};return true
  }
  function lookup(s){pay(W);return single.get(key3(s))??[]}
  const subtract=(a,b)=>{pay(W);return sub3(a,b)},plus=(a,b)=>{pay(W);return add3(a,b)};
  // If an original row has no owner on either origin, the boundary
  // MUST pay it. Pull through its source posting, not all addresses.
  function dfs(D,mask,target,left){
   pay(W);prefixes++;
   let holes=missingMask&~mask;if(holes){
    if(!left)return false;let best=null;
    for(let r of Q.missing){pay(W);if(!(holes>>BigInt(r)&1n))continue;let opts=[];for(let i of post[r]){pay();let v=byId.get(i);if(v&&!(v.mask&mask))opts.push(v)}if(!opts.length)return false;if(best===null||opts.length<best.length)best=opts}
    for(let a of best)if(dfs(D.concat(a),mask|a.mask,subtract(target,a.s),left-1))return true;return false
   }
   if(eq3(target,z3)&&test(D,mask))return true;
   if(!left)return false;
   for(let a of lookup(target)){pay(W);if(!(mask&a.mask)&&test(D.concat(a),mask|a.mask))return true}
   if(left<2)return false;
   for(let a of Cands){pay(W);if(mask&a.mask)continue;for(let b of lookup(subtract(target,a.s))){pay(W);if(b.index<=a.index||(b.mask&(mask|a.mask)))continue;if(test(D.concat(a,b),mask|a.mask|b.mask))return true}}
   if(left<3)return false;
   // For 3/4 additions, pair signature plus one / complementary pair.
   // Retain pair paths, not just the scalar signature. Exact on the
   // scoped boundary, with explicit work and retained-table caps.
   let P=new Map(),stored=0,limit=opt.pairStates??100000;
   for(let i=0;i<Cands.length;i++){let a=Cands[i];pay(W);if(mask&a.mask)continue;
    for(let j=i+1;j<Cands.length;j++){let b=Cands[j];pay(W);pairVisits++;if(b.mask&(mask|a.mask))continue;let s=plus(a.s,b.s),m=a.mask|b.mask,t=subtract(target,s);
     for(let c of lookup(t)){pay(W);if(c.index<=b.index||(c.mask&(mask|m)))continue;if(test(D.concat(a,b,c),mask|m|c.mask))return true}
     if(left>=4){let candidates=P.get(key3(t))??[];pay(W);for(let q of candidates){pay(W);if(q.mask&m)continue;if(test(D.concat(a,b,q.a,q.b),mask|m|q.mask))return true}
      if(stored>=limit)throw stop;let k=key3(s);if(!P.has(k))P.set(k,[]);P.get(k).push({a,b,mask:m});stored++
     }
    }
   }return false
  }
  if(dfs([],0n,Q.target,K))return result("WITNESS",{...found,receipt:destinationReceipt(S,L,R,found.chosen,pay)});
  return result("REFUSED")
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function affineCampaign(){
 let seed=369822,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,ternary:0,imageQueries:0,subsets:0,hits:0,refused:0,caps:0,lifts:0,projectionFalsePositives:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(3)),m=1+rnd(11),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),Q=boundaryQuotient(S,L,R),U=new Set(Q.U),im=new Set();
  for(let a=0;a<3**Q.U.length;a++){T.ternary++;let v=Array(n).fill(0),q=a;for(let i of Q.U){let x=q%3;q=Math.floor(q/3);for(let r of C[i])v[r]=(v[r]+x)%3}im.add(v.join(""));ck(eq3(Q.image(v),z3),"image normal")}
  ck(im.size===3**Q.rank,"image rank oracle");
  for(let j=0;j<10;j++){let v=Array.from({length:n},()=>rnd(3));ck(eq3(Q.image(v),z3)===im.has(v.join("")),"exact quotient kernel");T.imageQueries++}
  let k=rnd(5),hit=false;for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true,d=0;for(let i=0;i<m;i++)if(a>>i&1){if(!U.has(i))d++;for(let r of C[i]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&rows.size===n&&d<=k)hit=true}
  let z=affinePull(S,L,R,1e7,{maxExtra:k});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"affine bounded exact pull");if(hit)T.hits++;else T.refused++;T.lifts+=z.queries;T.projectionFalsePositives+=z.liftRefusals;
  if(z.work){ck(affinePull(S,L,R,z.work-1,{maxExtra:k}).status==="UNKNOWN","affine cap");T.caps++}T.sources++
 }return T
}



// Bidirectional Boolean lift of a boundary affine packet. Original
// exact-one rows are never replaced by modular equations. Selected
// sparse kernel equations only add necessary signed implications.
// Full row replay certifies exactness even if dense equations omitted.
function constrainedLift(S,L,R,D,base,kernels,freeIds,extras,pay,opt={},stats={}){
 let {n,C}=S,U=[...new Set(L.concat(R,D,extras.map(e=>e.id)))],idx=new Map(U.map((i,j)=>[i,j])),N=U.length,post=Array.from({length:n},()=>[]),rows=[],linear=[],inc=Array.from({length:N},()=>[]),value=new Int8Array(N).fill(-1),trail=[],queue=[],at=0;
 pay(n+N);for(let j=0;j<N;j++)for(let r of C[U[j]]){pay();post[r].push(j)}
 for(let r=0;r<n;r++){pay();if(!post[r].length)return null;rows.push({vars:post[r],sum:0,left:post[r].length});for(let j of post[r])inc[j].push([0,r,1])}
 let freeSet=new Set(freeIds),terms=Array.from({length:D.length},()=>[]),bits=new Map(D.map((_,i)=>[1n<<BigInt(i),i])),W=1+Math.ceil(D.length/32);
 for(let j=0;j<kernels.length;j++){let v=kernels[j],u=idx.get(D[freeIds[j]]);for(let sign=0;sign<2;sign++){let x=v[sign];while(x){pay(W);let p=x&-x;x^=p;let i=bits.get(p);if(!freeSet.has(i))terms[i].push([u,sign?2:1])}}}
 for(let i=0;i<D.length;i++){pay(W);if(freeSet.has(i)||terms[i].length>(opt.maxLinearTerms??12))continue;
  let bit=1n<<BigInt(i),c=base[0]&bit?1:base[1]&bit?2:0,ts=terms[i].concat([[idx.get(D[i]),2]]),r=linear.length;
  linear.push({terms:ts,rhs:(3-c)%3,sum:0,left:ts.length});for(let [j,k] of ts){pay();inc[j].push([1,r,k])}
 }
 stats.linearRows=(stats.linearRows??0)+linear.length;
 function assign(j,v){pay();if(value[j]>=0)return value[j]===v;value[j]=v;trail.push(j);
  for(let [typ,r,c] of inc[j]){pay();let p=typ?linear[r]:rows[r];p.left--;p.sum+=v*c;queue.push([typ,r])}return true
 }
 function undo(t){while(trail.length>t){let j=trail.pop(),v=value[j];pay();value[j]=-1;for(let [typ,r,c] of inc[j]){pay();let p=typ?linear[r]:rows[r];p.left++;p.sum-=v*c}}queue=[];at=0}
 function propagate(){
  while(at<queue.length){let [typ,r]=queue[at++];pay();let p=typ?linear[r]:rows[r];
   if(!typ){
    if(p.sum>1||!p.left&&p.sum!==1)return false;
    if(p.sum===1||p.left===1){for(let j of p.vars){pay();if(value[j]<0){if(!assign(j,p.sum===1?0:1))return false;stats.rowForces=(stats.rowForces??0)+1}}}
   }else{
    if(p.left>2)continue;let rhs=((p.rhs-p.sum)%3+3)%3;
    if(!p.left){if(rhs)return false;continue}
    let unknown=p.terms.filter(([j])=>{pay();return value[j]<0}),support=unknown.map(()=>0),ok=false;
    for(let a=0;a<2**unknown.length;a++){pay();let s=0;for(let i=0;i<unknown.length;i++){pay();s+=unknown[i][1]*(a>>i&1)}if(s%3!==rhs)continue;ok=true;for(let i=0;i<unknown.length;i++){pay();support[i]|=1<<(a>>i&1)}}
    if(!ok)return false;for(let i=0;i<unknown.length;i++)if(support[i]!==3){if(!assign(unknown[i][0],support[i]===2?1:0))return false;stats.linearForces=(stats.linearForces??0)+1}
   }
  }queue=[];at=0;return true
 }
 for(let r=0;r<rows.length;r++){pay();queue.push([0,r])}
 for(let r=0;r<linear.length;r++){pay();queue.push([1,r])}
 for(let e of extras)if(!assign(idx.get(e.id),1))return null;
 function dfs(){pay();stats.liftNodes=(stats.liftNodes??0)+1;let t=trail.length;if(!propagate()){undo(t);return null}
  let row=-1,d=Infinity;
  for(let r=0;r<n;r++){pay();let p=rows[r];if(!p.sum&&p.left<d){row=r;d=p.left}}
  if(row<0){let out=[];for(let j=0;j<N;j++){pay();if(value[j]===1)out.push(U[j])}let a=Bidi.replay(S,out,pay);ck(out.length*3===n&&a.every(i=>i>=0),"constrained original replay");return out}
  let q=rows[row].vars.filter(j=>{pay();return value[j]<0}),mid=trail.length;
  // Favor original columns with stronger active signed relations,
  // not a particular origin. Cardinality and all row obligations paid.
  q.sort((a,b)=>{pay();return inc[b].length-inc[a].length||U[a]-U[b]});
  for(let j of q){if(assign(j,1)){let z=dfs();if(z)return z}undo(mid)}
  undo(t);return null
 }
 return dfs()
}

// Third-bank boundary image acquisition. A basis stores ORIGINAL
// coefficient paths; each dependent column supplies one actual
// kernel translation. The free coefficients are original columns,
// so only Boolean free phases are considered by the exact lift.
function affineBank(S,L,R,third,cap=100000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},rank=0,free=0,dim=0,columns=0,queries=0,boolean=0,overlaps=0,liftRefusals=0,attempted=0,extraQueries=0,extraMatches=0,extraColumns=0,closure={};
 const result=(status,extra={})=>({status,work,rank,free,dim,columns,queries,boolean,overlaps,liftRefusals,attempted,extraQueries,extraMatches,extraColumns,...closure,...extra});
 try{
  let Q=boundaryQuotient(S,L,R,pay),U=new Set(Q.U),D=[...new Set(third)].filter(i=>!U.has(i)),basis=new Map(),kernels=[],freeIds=[],W=1+Math.ceil((S.n+Q.dim+D.length)/32);dim=Q.dim;columns=D.length;pay(D.length);
  const add=(a,b)=>{pay(W);return add3(a,b)},sub=(a,b)=>{pay(W);return sub3(a,b)};
  for(let j=0;j<D.length;j++){let v=Q.signature(S.C[D[j]]),trace=[1n<<BigInt(j),0n];
   for(;;){pay(W);let pivot=(v[0]|v[1])&-(v[0]|v[1]);if(!pivot){kernels.push(trace);freeIds.push(j);free++;break}
    let p=basis.get(pivot),positive=Boolean(v[0]&pivot);
    if(!p){if(!positive){v=neg3(v);trace=neg3(trace)}basis.set(pivot,{v,trace});rank++;break}
    if(positive){v=sub(v,p.v);trace=sub(trace,p.trace)}else{v=add(v,p.v);trace=add(trace,p.trace)}
   }
  }
  // Canonical reduction modulo the third bank: retain the remainder
  // AND original coefficient path. Nonpivot coordinates must survive.
  function reduce(v){let rem=z3,trace=z3;
   for(;;){pay(W);let p=(v[0]|v[1])&-(v[0]|v[1]);if(!p)break;let q=basis.get(p);
    if(!q){if(v[0]&p){rem=[rem[0]|p,rem[1]];v=[v[0]^p,v[1]]}else{rem=[rem[0],rem[1]|p];v=[v[0],v[1]^p]}continue}
    if(v[0]&p){v=sub(v,q.v);trace=add(trace,q.trace)}else{v=add(v,q.v);trace=sub(trace,q.trace)}
   }return {rem,trace}
  }
  let target=reduce(Q.target);
  let masks=D.map(i=>S.C[i].reduce((a,r)=>a|1n<<BigInt(r),0n)),bits=new Map(D.map((_,j)=>[1n<<BigInt(j),j]));pay(D.length*W);
  function lift(x,extras=[]){pay(W);attempted++;if(x[1])return null;boolean++;let p=x[0],mask=0n,path=[];for(let e of extras){pay(W);if(mask&e.mask)return null;mask|=e.mask;path.push(e.id)}
   while(p){pay(W);let b=p&-p;p^=b;let j=bits.get(b);if(mask&masks[j]){overlaps++;return null}mask|=masks[j];path.push(D[j])}
   let need=Array.from({length:S.n},(_,r)=>Number(!(mask>>BigInt(r)&1n)));pay(S.n);queries++;let z=knownMeet(S,L,R,need,pay);if(z.status!=="POINT"){liftRefusals++;return null}
   let chosen=z.chosen.concat(path),actual=Bidi.replay(S,chosen,pay);ck(chosen.length*3===S.n&&actual.every(i=>i>=0),"third affine original replay");
   return {chosen,meetPath:path,leftPath:z.leftPath,rightPath:z.rightPath,phase:z.phase,boundaryCoefficient:x.map(String)}
  }
  let truncated=false,max=opt.maxFree??16;ck(Number.isInteger(max)&&max>=0&&max<=24,"Boolean free cap");
  function solve(base,extras=[]){
   let z=lift(base,extras);if(z)return z;
   if(opt.cubeLift){
    let W=require("./check_pnp_cube_face_join_20261214.js"),q=W.affineCover(S,[L,R,D,extras.map(e=>e.id)],cap-work,{pins:extras.map(e=>e.id)},pay);
    closure.cubeLifts=(closure.cubeLifts??0)+1;closure.cubeWidth=Math.max(closure.cubeWidth??0,q.faceWidth??0);
    if(q.status==="UNKNOWN"){truncated=true;return null}if(q.status!=="WITNESS")return null;
    let set=new Set(q.chosen),x=[0n,0n];for(let i=0;i<D.length;i++){pay();if(set.has(D[i]))x[0]|=1n<<BigInt(i)}return lift(x,extras)
   }
   if(opt.propagate){let out=constrainedLift(S,L,R,D,base,kernels,freeIds,extras,pay,opt,closure);if(!out)return null;let set=new Set(out),x=[0n,0n];for(let i=0;i<D.length;i++){pay();if(set.has(D[i]))x[0]|=1n<<BigInt(i)}return lift(x,extras)}if(free>max){truncated=true;return null}
   // Binary free coordinates are original outside-column selections.
   let x=base,prior=0;for(let i=1;i<2**free;i++){pay(W);let g=i^(i>>1),d=g^prior,j=31-Math.clz32(d);x=g&d?add(x,kernels[j]):sub(x,kernels[j]);prior=g;
    z=lift(x,extras);if(z)return z
   }return null
  }
  let initial=eq3(target.rem,z3),out=initial?solve(target.trace):null;
  if(out)return result("WITNESS",{...out,receipt:destinationReceipt(S,L,R,out.chosen,pay)});
  let maxOutside=opt.maxOutside??0;ck(Number.isInteger(maxOutside)&&maxOutside>=0&&maxOutside<=3,"outside rank pull scope");
  if(!maxOutside)return result(truncated?"UNKNOWN":"REFUSED",{reason:truncated?"Boolean kernel dimension":initial?"Boolean boundary lift":"third-bank affine image"});
  let inside=new Set(D.concat(Q.U)),available=new Uint8Array(S.n);for(let i of inside)for(let r of S.C[i]){pay();available[r]=1}
  let absent=[];for(let r=0;r<S.n;r++){pay();if(!available[r])absent.push(r)}
  if(absent.length>3*maxOutside)return result("REFUSED",{reason:"third-bank source holes"});
  // The quotient of the third bank is a LINEAR map. Reduce each
  // original row once, then acquire arbitrary source column
  // signatures by three additions, retaining original traces.
  let row=Array.from({length:S.n},(_,r)=>reduce(Q.signature([r]))),cand=[],index=new Map();
  for(let i of new Set(opt.outside??S.C.map((_,i)=>i))){pay();if(inside.has(i))continue;
   let rem=z3,trace=z3,mask=0n;for(let r of S.C[i]){pay(W);rem=add(rem,row[r].rem);trace=add(trace,row[r].trace);mask|=1n<<BigInt(r)}
   let q={id:i,rem,trace,mask,ordinal:cand.length};cand.push(q);let key=key3(rem);pay(W);if(!index.has(key))index.set(key,[]);index.get(key).push(q)
  }
  extraColumns=cand.length;
  let absentMask=absent.reduce((a,r)=>a|1n<<BigInt(r),0n);
  function query(extras){pay(W);let mask=0n,base=target.trace;for(let q of extras){pay(W);if(q.mask&mask)return null;mask|=q.mask;base=sub(base,q.trace)}
   if(absentMask&~mask)return null;extraMatches++;extraQueries++;return solve(base,extras)
  }
  for(let q of index.get(key3(target.rem))??[]){pay(W);out=query([q]);if(out)return result("WITNESS",{...out,receipt:destinationReceipt(S,L,R,out.chosen,pay)})}
  if(maxOutside>=2)for(let q of cand){pay(W);let comp=sub(target.rem,q.rem);for(let p of index.get(key3(comp))??[]){pay(W);if(p.ordinal<=q.ordinal)continue;out=query([q,p]);if(out)return result("WITNESS",{...out,receipt:destinationReceipt(S,L,R,out.chosen,pay)})}}
  // Three-column admissible join: two original signed directions
  // determine the third residual face. Retain all matching original
  // columns, never just one representative for an equal signature.
  if(maxOutside>=3){
   let thirdPairs=0;
   function pairPull(q,p){
    pay(W);if(q.mask&p.mask)return null;thirdPairs++;
    let comp=sub(sub(target.rem,q.rem),p.rem);for(let v of index.get(key3(comp))??[]){pay(W);if(v.ordinal<=p.ordinal)continue;let x=query([q,p,v]);if(x)return x}return null
   }
   if(absent.length){
    // Any complete triple contains a column paying this original
    // absent row. Orient that one first; deduplicate via original IDs.
    let first=absent[0],bit=1n<<BigInt(first),seen=new Set();
    for(let q of cand)if(q.mask&bit)for(let p of cand){pay(W);if(p===q||(q.mask&p.mask))continue;
     let comp=sub(sub(target.rem,q.rem),p.rem);for(let v of index.get(key3(comp))??[]){pay(W);if(v===q||v.ordinal<=p.ordinal)continue;let key=[q.ordinal,p.ordinal,v.ordinal].sort((a,b)=>a-b).join(":");if(seen.has(key))continue;seen.add(key);let x=query([q,p,v]);if(x)return result("WITNESS",{...x,receipt:destinationReceipt(S,L,R,x.chosen,pay)})}
    }
   }else for(let i=0;i<cand.length;i++)for(let j=i+1;j<cand.length;j++){let x=pairPull(cand[i],cand[j]);if(x)return result("WITNESS",{...x,receipt:destinationReceipt(S,L,R,x.chosen,pay)})}
  }
  return result(truncated?"UNKNOWN":"REFUSED",{reason:truncated?"Boolean kernel dimension":"bounded third-bank lift"})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function affineBankCampaign(){
 let seed=369922,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0,affineRefusals:0,booleanRefusals:0,maxFree:0};
 for(let t=0;t<700;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),D=C.map((_,i)=>i).filter(()=>rnd(2)),U=[...new Set(L.concat(R,D))],hit=false;
  for(let a=0;a<2**U.length;a++){T.subsets++;let rows=new Set(),ok=true;for(let j=0;j<U.length;j++)if(a>>j&1)for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}if(ok&&rows.size===n)hit=true}
  let z=affineBank(S,L,R,D,1e7,{maxFree:20}),p=affineBank(S,L,R,D,1e7,{propagate:true,maxFree:0});ck(p.status===z.status,"constrained affine equality");T.closureNodes=(T.closureNodes??0)+(p.liftNodes??0);T.linearForces=(T.linearForces??0)+(p.linearForces??0);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"third affine bank oracle");
  T.hits+=Number(hit);T.refused+=Number(!hit);T.affineRefusals+=Number(z.reason==="third-bank affine image");T.booleanRefusals+=Number(z.reason==="Boolean boundary lift");T.maxFree=Math.max(T.maxFree,z.free);
  if(z.work){ck(affineBank(S,L,R,D,z.work-1,{maxFree:20}).status==="UNKNOWN","affine bank cap");T.caps++}T.sources++
 }
 // Explicit modular false positive: left x,z and right y,w form a
 // path. Known boundary forces x=w=1, y=z=2 over F3. It has no Boolean
 // origin predecessor despite exact ternary quotient compatibility.
 let S=Bidi.source(9,[[0,1,2],[3,4,5],[0,1,3],[4,5,6],[0,1,7],[4,5,8]]),L=[0,1],R=[2,3],D=[4,5],Q=boundaryQuotient(S,L,R),need=Array.from({length:9},(_,i)=>Number(![0,1,4,5,7,8].includes(i)));
 ck(eq3(add3(Q.signature(S.C[4]),Q.signature(S.C[5])),Q.target),"modular counterexample");ck(knownMeet(S,L,R,need).status==="REFUSED","Boolean predecessor counterexample");let z=affineBank(S,L,R,D,1e6);ck(z.status==="REFUSED"&&z.liftRefusals>0,"guarded affine counterexample");let d=directedMeet(S,L,R,1e6,{maxExtra:2,outside:D});ck(d.status==="REFUSED"&&d.zeroRefusals>0,"zero syndrome not generated destination");T.modularCounterexample=1;T.zeroCounterexample=d.zeroRefusals;
 return T
}


function bankPullCampaign(){
 let seed=369923,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0,extraHits:0,extraQueries:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),D=C.map((_,i)=>i).filter(()=>rnd(2)),U=new Set(L.concat(R,D)),k=1+rnd(2),hit=false,initial=false;
  for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true,d=0;for(let j=0;j<m;j++)if(a>>j&1){if(!U.has(j))d++;for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&rows.size===n&&d<=k){hit=true;if(!d)initial=true}}
  let z=affineBank(S,L,R,D,1e7,{maxFree:20,maxOutside:k}),p=affineBank(S,L,R,D,1e7,{propagate:true,maxFree:0,maxOutside:k});ck(p.status===z.status,"constrained residual equality");T.closureNodes=(T.closureNodes??0)+(p.liftNodes??0);T.linearForces=(T.linearForces??0)+(p.linearForces??0);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"third-bank residual pull oracle");
  T.hits+=Number(hit);T.refused+=Number(!hit);T.extraHits+=Number(hit&&!initial);T.extraQueries+=z.extraQueries;
  if(z.work){ck(affineBank(S,L,R,D,z.work-1,{maxFree:20,maxOutside:k}).status==="UNKNOWN","bank pull cap");T.caps++}T.sources++
 }return T
}


// Boundary-first search in the exact two-origin cokernel. The meet
// owns an ORIGINAL row mask and an actual selected-column path.
// Residual/zero mode is not a witness: failed Boolean phase lifts
// return a source row core which a later boundary must change.
function pairConflictCores(S,L,R,need,pay=()=>{}){
 let a=Bidi.replay(S,L,pay),b=Bidi.replay(S,R,pay),U=[...new Set(L.concat(R))],id=new Map(U.map((v,i)=>[v,i])),g=U.map(()=>[]),pins=U.map(()=>[]),cores=[],W=1+Math.ceil(S.n/32);pay(S.n+U.length);ck(need.length===S.n,"original required pattern");
 function add(mask){for(let c of cores){pay(W);if((c&mask)===c)return}cores=cores.filter(c=>{pay(W);return (c&mask)!==mask});cores.push(mask)}
 for(let r=0;r<S.n;r++){pay(W);let p=a[r]>=0?id.get(a[r]):-1,q=b[r]>=0?id.get(b[r]):-1;if(p===q)q=-1;if(p<0){p=q;q=-1}let bit=1n<<BigInt(r),v=need[r];ck(v===0||v===1,"Boolean original payment");
  if(!v){if(p>=0)pins[p].push({v:0,bit});if(q>=0)pins[q].push({v:0,bit})}
  else if(p<0)add(bit);else if(q<0)pins[p].push({v:1,bit});else{g[p].push({to:q,bit});g[q].push({to:p,bit})}
 }
 // A path of complement rows transfers a pin with alternating parity.
 // Every opposite pin is a proof, not just the first encountered.
 for(let root=0;root<U.length;root++){pay();if(!pins[root].length)continue;let col=new Int8Array(U.length).fill(-1),path=Array(U.length).fill(0n),Q=[root];pay(U.length);col[root]=0;
  for(let k=0;k<Q.length;k++){let i=Q[k];pay(W);for(let p of pins[root])for(let q of pins[i]){pay(W);if((p.v^col[i])!==q.v)add(p.bit|path[i]|q.bit)}
   for(let e of g[i]){pay(W);if(col[e.to]>=0){ck(col[e.to]!==col[i],"two-origin bipartite phase");continue}col[e.to]=col[i]^1;path[e.to]=path[i]|e.bit;Q.push(e.to)}
  }
 }
 return {status:cores.length?"REFUSED":"POINT",cores};
}
function integerPairCycles(S,L,R,pay=()=>{},opt={}){
 const a=Bidi.replay(S,L,pay),b=Bidi.replay(S,R,pay),left=new Set(L),U=[...new Set(L.concat(R))],id=new Map(U.map((v,i)=>[v,i])),ground=U.length,g=Array.from({length:ground+1},()=>[]),edges=[],normals=[],seen=new Set(),W=1+Math.ceil(S.n/32);
 const bit=r=>1n<<BigInt(r),rowId=new Map(Array.from({length:S.n},(_,r)=>[bit(r),r]));pay(S.n);
 function rows(p){let a=[];while(p){pay(W);let b=p&-p;p^=b;a.push(rowId.get(b))}return a}
 function append(p,m){pay(W);ck(!(p&m),"integer cycle simple signs");if(!p&&!m)return;let k=(p|m)&-(p|m);if(m&k)[p,m]=[m,p];let key=p+":"+m;if(seen.has(key))return;seen.add(key);let plus=rows(p),minus=rows(m);normals.push({p,m,plus,minus,target:plus.length-minus.length})}
 for(let r=0;r<S.n;r++){pay(W);let l=a[r],h=b[r];if(l===h)h=-1;if(l<0&&h>=0&&left.has(h)){l=h;h=-1}
  let u=l<0?ground:id.get(l),v=h<0?ground:id.get(h);
  if(u===ground&&v===ground){append(bit(r),0n);continue}
  let e={u,v,r};edges.push(e);g[u].push({e,to:v,sign:1});g[v].push({e,to:u,sign:-1});
 }
 let tree=new Set,visited=new Uint8Array(g.length);for(let root=0;root<g.length;root++){pay();if(visited[root])continue;visited[root]=1;let Q=[root];for(let k=0;k<Q.length;k++)for(let x of g[Q[k]]){pay();if(visited[x.to])continue;visited[x.to]=1;tree.add(x.e);Q.push(x.to)}}
 function path(e,treeOnly){let q=[e.u],prev=new Map([[e.u,null]]);for(let k=0;k<q.length&&!prev.has(e.v);k++)for(let x of g[q[k]]){pay();if(x.e===e||treeOnly&&!tree.has(x.e)||prev.has(x.to))continue;prev.set(x.to,{from:q[k],x});q.push(x.to)}
  if(!prev.has(e.v))return;let p=bit(e.r),m=0n;for(let v=e.v;v!==e.u;){pay(W);let z=prev.get(v);if(z.x.sign===1)m|=bit(z.x.e.r);else p|=bit(z.x.e.r);v=z.from}append(p,m)
 }
 for(let e of edges){pay();if(!tree.has(e))path(e,true)}let basis=normals.length;
 for(let e of edges){pay();path(e,false)}
 const cycleCount=normals.length;
 for(let z of normals){z.low=z.target;z.high=z.target}
 // Exact integer box projection: a ground path fixes a potential;
 // on free components every pair of translated intervals must meet.
 let guardSeen=new Set(),bounds=U.map(v=>left.has(v)?[0,1]:[-1,0]).concat([[0,0]]);
 function guard(p,m,u,v){pay(W);let lo=bounds[u][0]-bounds[v][1],hi=bounds[u][1]-bounds[v][0],plus=[],minus=[];
  let k=(p|m)&-(p|m);if(m&k){[p,m]=[m,p];[lo,hi]=[-hi,-lo]}
  plus=rows(p);minus=rows(m);
  let t=plus.length-minus.length,low=t-hi,high=t-lo;if(low<=-minus.length&&high>=plus.length)return;let key=p+":"+m+":"+low+":"+high;if(guardSeen.has(key))return;guardSeen.add(key);normals.push({p,m,plus,minus,target:t,low,high})
 }
 function bfs(root,maxDepth=Infinity){let d=new Int32Array(g.length).fill(-1),P=Array(g.length).fill(0n),M=Array(g.length).fill(0n),Q=[root];pay(g.length);d[root]=0;
  for(let k=0;k<Q.length;k++){let u=Q[k];pay();if(d[u]>=maxDepth)continue;for(let x of g[u]){pay(W);let v=x.to;if(d[v]>=0)continue;d[v]=d[u]+1;P[v]=P[u];M[v]=M[u];if(x.sign===1)P[v]|=bit(x.e.r);else M[v]|=bit(x.e.r);Q.push(v)}}
  return {Q,P,M,d};
 }
 if(opt.guards){let fixed=bfs(ground),covered=new Set(fixed.Q);for(let v of fixed.Q)if(v!==ground)guard(fixed.P[v],fixed.M[v],ground,v);
  for(let u=0;u<ground;u++){pay();if(covered.has(u))continue;let z=bfs(u);for(let v of z.Q)if(v>u)guard(z.P[v],z.M[v],u,v)}
  if(opt.shortGuards)for(let u=0;u<ground;u++){let z=bfs(u,opt.shortGuards);for(let v of z.Q)if(v>u&&v!==ground&&z.d[v]>=2)guard(z.P[v],z.M[v],u,v)}
 }
 // Direct original incidence check: each cycle normal annihilates every origin.
 let byRow=Array.from({length:S.n},()=>[]);for(let k=0;k<normals.length;k++){let z=normals[k];for(let r of z.plus){pay();byRow[r].push([k,1])}for(let r of z.minus){pay();byRow[r].push([k,-1])}}
 function signature(rows){let a=new Map;for(let r of rows)for(let [k,v] of byRow[r]){pay();a.set(k,(a.get(k)??0)+v)}return [...a].filter(([k,v])=>{pay();return v!==0})}
 for(let i of U)ck(!signature(S.C[i]).some(([k])=>k<cycleCount),"integer normal annihilates original pair");
 return {basis,cycleCount,guards:normals.length-cycleCount,normals,signature};
}
function binaryRowImplications(S,I,pay=()=>{}){
 const n=S.n,W=1+Math.ceil(n/32),bit=r=>1n<<BigInt(r),g=Array.from({length:2*n},()=>new Set()),units=[];let clauses=0;
 function edge(a,b){pay();g[a].add(b)}
 for(let z of I.normals){pay();let a=z.plus.map(r=>[r,1]).concat(z.minus.map(r=>[r,-1]));if(a.length>2||!a.length)continue;
  for(let t=0;t<(1<<a.length);t++){pay();let v=a.reduce((x,[r,c],j)=>x+c*((t>>j)&1),0);if(v>=z.low&&v<=z.high)continue;clauses++;let p=2*a[0][0]+(t&1);if(a.length===1){units.push(p^1);edge(p,p^1)}else{let q=2*a[1][0]+((t>>1)&1);edge(p,q^1);edge(q,p^1)}}
 }
 let reach=Array.from({length:2*n},()=>[0n,0n]),base=[0n,0n];for(let p=0;p<2*n;p++){pay(W);let Q=[p],seen=new Set([p]);for(let k=0;k<Q.length;k++){let q=Q[k];pay(W);reach[p][q&1]|=bit(q>>1);for(let z of g[q]){pay();if(!seen.has(z)){seen.add(z);Q.push(z)}}}
  if(reach[p][0]&reach[p][1])units.push(p^1)
 }
 for(let p of units){pay(W);base[0]|=reach[p][0];base[1]|=reach[p][1]}
 const rowAt=new Map(Array.from({length:n},(_,r)=>[bit(r),r]));pay(n);
 function close(one,zero){let a=zero|base[0],b=one|base[1];for(let v=0;v<2;v++){let p=v?one:zero;while(p){pay(W);let k=p&-p;p^=k;let r=rowAt.get(k),q=reach[2*r+v];a|=q[0];b|=q[1]}}return a&b?null:{one:b,zero:a}}
 return {clauses,close,reach};
}
function directedMeet(S,L,R,cap=200000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},nodes=0,queries=0,cores=0,zeroRefusals=0,cacheHits=0,peak=0,dim=0,missing=0,packedBounds=0,depths=0,learned=0,coreReuse=0,coreTests=0,coreEmpty=0,batchCores=0,integerBasis=0,integerNormals=0,integerRefusals=0,integerDemands=0,integerGuards=0,boxPasses=0,boxForced=0,boxForbidden=0,boxPruned=0,boxRefusals=0,binaryRowClauses=0,binaryRowPruned=0,binaryRowPasses=0,binaryRowForced=0,binaryRowRefusals=0;
 const result=(status,extra={})=>({status,work,nodes,queries,cores,zeroRefusals,cacheHits,peak,dim,missing,packedBounds,depths,learned,coreReuse,coreTests,coreEmpty,batchCores,integerBasis,integerNormals,integerRefusals,integerDemands,integerGuards,boxPasses,boxForced,boxForbidden,boxPruned,boxRefusals,binaryRowClauses,binaryRowPruned,binaryRowPasses,binaryRowForced,binaryRowRefusals,...extra});
 try{
  let Q=boundaryQuotient(S,L,R,pay),U=new Set(Q.U),F=prepare(S,L,R,pay),K=opt.maxExtra??10,W=1+Math.ceil((S.n+Q.dim)/32);ck(Number.isSafeInteger(K)&&K>=0,"boundary size");dim=Q.dim;missing=Q.missing.length;
  let I=opt.integerCycles?integerPairCycles(S,L,R,pay,{guards:opt.integerGuards,shortGuards:opt.shortGuards}):null,ir=I?I.normals.map(z=>z.low):null,width=I?I.normals.map(z=>z.high-z.low):null,ip=I?I.normals.map(()=>[0n,0n,0n,0n,0n,0n]):null;if(I){integerBasis=I.basis;integerNormals=I.cycleCount;integerGuards=I.guards;ck(I.basis===Q.dim,'integer and ternary cokernel rank agreement')}
  let Cands=[],post=Array(Q.dim).fill(0n),rowPost=Array(S.n).fill(0n),bits=Array.from({length:Q.dim},(_,i)=>1n<<BigInt(i)),ord=new Map(bits.map((x,i)=>[x,i])),missingMask=Q.missing.reduce((a,r)=>a|1n<<BigInt(r),0n),at=new Map(),CW=1+Math.ceil(S.C.length/32);
  for(let i of new Set(opt.outside??S.C.map((_,i)=>i))){pay();if(U.has(i))continue;let s=Q.signature(S.C[i]),mask=S.C[i].reduce((a,r)=>a|1n<<BigInt(r),0n),z=F.blockers(i),bit=1n<<BigInt(Cands.length),v={id:i,s,mask,z,bit};Cands.push(v);at.set(bit,v);if(I){v.is=I.signature(S.C[i]);for(let [k,c] of v.is){pay(CW);ck(Math.abs(c)<=3,'triple signed coefficient');ip[k][(c>0?0:3)+Math.abs(c)-1]|=bit}}
   let m=s[0]|s[1];while(m){pay(W+CW);let b=m&-m;m^=b;post[ord.get(b)]|=bit}
   for(let r of S.C[i]){pay(CW);rowPost[r]|=bit}
  }
  for(let v of Cands){pay(CW);v.conflict=S.C[v.id].reduce((a,r)=>a|rowPost[r],0n);v.loss=F.optimum-F.bound(v.z.a,v.z.b)}
  let full=(1n<<BigInt(Cands.length))-1n,memo=new Set(),path=[],selectedMask=0n,answer=null,clauses=[],clauseKeys=new Set();
  // Original row-pattern core, reusable across siblings and depths.
  function rememberCore(core){pay(W);let on=core&selectedMask,off=core&~selectedMask,key=on+':'+off;if(clauseKeys.has(key))return;let posts=0n;for(let r=0;r<S.n;r++){pay(W);if(off>>BigInt(r)&1n)posts|=rowPost[r]}if(clauses.length<(opt.coreStates??4096)){clauseKeys.add(key);clauses.push({on,off,posts});learned++}}
  function activeCores(avail,demand){let found=false;for(let c of clauses){pay(W+CW);coreTests++;if((selectedMask&c.on)!==c.on||(selectedMask&c.off))continue;coreReuse++;found=true;if(!demand(c.posts)){coreEmpty++;return -1}}return found?1:0}
  if(opt.coreBatch){let z=pairConflictCores(S,L,R,Array(S.n).fill(1),pay);for(let c of z.cores){rememberCore(c);batchCores++}}
  function add(v){pay(W);path.push(v);selectedMask|=v.mask;if(I)for(let [k,c] of v.is){pay();ir[k]-=c}}
  function remove(v){pay(W);ck(path.pop()===v,"boundary path");selectedMask^=v.mask;if(I)for(let [k,c] of v.is){pay();ir[k]+=c}}
  // Wordwise population count; charge actual 32-bit chunks rather
  // than scan the individual candidate addresses in a posting.
  function count(x){let k=0;while(x){pay();let v=Number(x&0xffffffffn)>>>0;x>>=32n;v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);k+=(((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24}return k}
  // Original row-domain closure for the exact signed interval projection.
  // All deletions are conditional on this selected original prefix.
  function boxClosure(avail){
   const allRows=(1n<<BigInt(S.n))-1n;let one=selectedMask,zero=0n,changed=true;
   while(changed){boxPasses++;changed=false;
    for(let r=0;r<S.n;r++){pay(CW);let b=1n<<BigInt(r);if(!(selectedMask&b)&&!(rowPost[r]&avail))zero|=b}
    if(one&zero)return null;
    let beforeOne=one,beforeZero=zero;
    for(let z of I.normals){pay(W);let free=allRows&~(one|zero),p=z.p&free,m=z.m&free,base=count(z.p&one)-count(z.m&one),lo=base-count(m),hi=base+count(p);
     if(lo>z.high||hi<z.low)return null;
     if(lo===z.high){zero|=p;one|=m}
     if(hi===z.low){one|=p;zero|=m}
     if(one&zero)return null
    }
    let newZero=zero&~beforeZero;while(newZero){pay(CW);let b=newZero&-newZero;newZero^=b;let r=ordRow.get(b),bad=avail&rowPost[r];if(bad){boxPruned+=count(bad);avail&=~bad;changed=true}}
    if(one!==beforeOne){boxForced+=count(one&~beforeOne);changed=true}
    boxForbidden+=count(zero&~beforeZero);
    // Any already forced row must retain at least one original support.
    let need=one&~selectedMask;while(need){pay(CW);let b=need&-need;need^=b;if(!(rowPost[ordRow.get(b)]&avail))return null}
   }
   return {avail,need:one&~selectedMask};
  }
  let ordRow=null,BR=null;if(opt.boxClosure||opt.binaryRowPull){ordRow=new Map(Array.from({length:S.n},(_,r)=>[1n<<BigInt(r),r]));pay(S.n)}if(opt.binaryRowPull){ck(I&&opt.integerGuards,'binary row pull requires integer guards');BR=binaryRowImplications(S,I,pay);binaryRowClauses=BR.clauses}
  function binaryPull(avail,initial=false){
   let changed=true,need=0n;while(changed){binaryRowPasses++;changed=false;let zero=0n;
    for(let r=0;r<S.n;r++){pay(CW);let b=1n<<BigInt(r);if(!(selectedMask&b)&&!(rowPost[r]&avail))zero|=b}
    let z=BR.close(selectedMask,zero);if(!z)return null;need=z.one&~selectedMask;
    let p=z.zero;while(p){pay(CW);let b=p&-p;p^=b;let bad=avail&rowPost[ordRow.get(b)];if(bad){binaryRowPruned+=count(bad);avail&=~bad;changed=true}}
    p=need;while(p){pay(CW);let b=p&-p;p^=b;if(!(rowPost[ordRow.get(b)]&avail))return null}
    if(initial&&opt.binaryCandidatePull){let p=avail;
     while(p){pay(CW);let b=p&-p;p^=b;if(!(avail&b))continue;let v=at.get(b),t=BR.close(z.one|v.mask,z.zero),ok=!!t;
      if(t){let live=avail&~v.conflict,r=t.zero;while(r){pay(CW);let k=r&-r;r^=k;live&=~rowPost[ordRow.get(k)]}
       r=t.one&~(selectedMask|v.mask);while(r){pay(CW);let k=r&-r;r^=k;if(!(rowPost[ordRow.get(k)]&live)){ok=false;break}}}
      if(!ok){pay(CW);avail&=~b;binaryRowPruned++;changed=true}
     }
    }
   }binaryRowForced+=count(need);return {avail,need};
  }
  function dfs(target,left,avail){pay(W+CW);nodes++;peak=Math.max(peak,path.length);let key=selectedMask+":"+left;if(memo.has(key)){cacheHits++;return false}
   let forcedRows=0n;if(BR){let z=binaryPull(avail,path.length===0);if(!z){binaryRowRefusals++;return false}avail=z.avail;forcedRows=z.need;if(count(forcedRows)>3*left){binaryRowRefusals++;return false}}if(opt.boxClosure){ck(I&&opt.integerGuards,'box closure requires exact integer guards');let z=boxClosure(avail);if(!z){boxRefusals++;return false}avail=z.avail;forcedRows|=z.need;if(count(forcedRows)>3*left){boxRefusals++;return false}}
   let absent=missingMask&~selectedMask,opts=null,min=Infinity,demands=[];
   function demand(mask){pay(CW);let v=mask&avail;if(!v)return false;let d=count(v);if(d<min){opts=v;min=d}demands.push({v,d});return true}
   while(forcedRows){pay(CW);let b=forcedRows&-forcedRows;forcedRows^=b;if(!demand(rowPost[ordRow.get(b)])){boxRefusals++;return false}}
   if(absent){if(count(absent)>3*left)return false;for(let r of Q.missing){pay(W);if(absent>>BigInt(r)&1n&&!demand(rowPost[r]))return false}}
   let nonzero=0;if(I){for(let k=0;k<ir.length;k++){pay();let b=ir[k]>0?ir[k]:Math.min(0,ir[k]+width[k]);if(!b)continue;nonzero++;integerDemands++;let p=ip[k],o=b>0?0:3,v=(p[o]|p[o+1]|p[o+2])&avail;pay(CW);if(!v){integerRefusals++;return false}let max=(p[o+2]&avail)?3:(p[o+1]&avail)?2:1;if(Math.abs(b)>left*max||!demand(v)){integerRefusals++;return false}}}
   let active=0;if(opt.signedCores){active=activeCores(avail,demand);if(active<0)return false}
   if(!absent&&(I?nonzero===0:(eq3(target,z3)||opt.signedCores&&active===0))){
    let need=Array.from({length:S.n},(_,r)=>Number(!(selectedMask>>BigInt(r)&1n)));pay(S.n);queries++;let z=knownMeet(S,L,R,need,pay);
    if(z.status==="POINT"){ck(eq3(target,z3),"original predecessor quotient agreement");let boundary=path.map(v=>v.id),chosen=z.chosen.concat(boundary),a=Bidi.replay(S,chosen,pay);ck(chosen.length*3===S.n&&a.every(i=>i>=0),"directed original lift");answer={chosen,meetPath:boundary,leftPath:z.leftPath,rightPath:z.rightPath,phase:z.phase,knownPayment:need};return true}
    zeroRefusals++;cores++;ck(z.core!==undefined,"actual Boolean failure path");if(opt.signedCores){if(opt.coreBatch){let batch=pairConflictCores(S,L,R,need,pay);for(let c of batch.cores){rememberCore(c);batchCores++}}else rememberCore(z.core)}let core=z.core&~selectedMask;if(!core||!left)return false;let a=0n;
    for(let r=0;r<S.n;r++){pay(W);if(core>>BigInt(r)&1n){pay(CW);a|=rowPost[r]}}
    if(!demand(a))return false;
   }
   if(!left)return false;
   // Even if mandatory source holes exist, all other nonzero signed
   // quotient coordinates supply additional necessary obligations.
   let m=I?0n:target[0]|target[1];while(m){pay(W);let b=m&-m;m^=b;if(!demand(post[ord.get(b)]))return false}
   ck(opts!==null,"nonzero demand");
   // A disjoint collection of candidate-support demands must consume
   // distinct original columns. Exact necessary lower bound.
   demands.sort((a,b)=>{pay();return a.d-b.d});let taken=0n,lower=0;
   for(let d of demands){pay(CW);if(!(taken&d.v)){taken|=d.v;lower++;if(lower>left){packedBounds++;return false}}}
   if(path.length&&opt.matchBound!==false){let a=new Set(),b=new Set();for(let v of path){pay();for(let i of v.z.a)a.add(i);for(let j of v.z.b)b.add(j)}if(F.bound([...a],[...b])+path.length+left<S.n/3)return false}
   let ordered=[];while(opts){pay(CW);let bit=opts&-opts;opts^=bit;let v=at.get(bit),t=sub3(target,v.s),d=count(t[0]|t[1]),h=count(v.mask&absent);if(I){d=0;for(let [k,c] of v.is){pay();let a=ir[k],b=a-c,w=width[k];d+=Math.max(0,b,-b-w)-Math.max(0,a,-a-w)}}ordered.push({v,t,score:d-4*h+v.loss})}
   ordered.sort((a,b)=>{pay();return a.score-b.score||a.v.id-b.v.id});
   for(let q of ordered){add(q.v);if(dfs(q.t,left-1,avail&~q.v.conflict))return true;remove(q.v)}
   if(memo.size>=(opt.memoStates??65536))throw stop;memo.add(key);return false
  }
  let start=opt.deepen?Math.max(0,S.n/3-F.optimum,Math.ceil(Q.missing.length/3)):K;
  for(let d=start;d<=K;d++){depths++;if(dfs(Q.target,d,full))return result("WITNESS",{...answer,receipt:destinationReceipt(S,L,R,answer.chosen,pay)})}
  return result("REFUSED")
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function directedCampaign(){
 let seed=369924,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0,nodes:0,zeroRefusals:0,cacheHits:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),U=new Set(L.concat(R)),k=rnd(7),hit=false;
  for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true,d=0;for(let j=0;j<m;j++)if(a>>j&1){if(!U.has(j))d++;for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&rows.size===n&&d<=k)hit=true}
  let z=directedMeet(S,L,R,1e7,{maxExtra:k}),v=directedMeet(S,L,R,1e7,{maxExtra:k,deepen:true});ck(v.status===z.status,"iterative boundary scope");T.packedBounds=(T.packedBounds??0)+z.packedBounds;ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"directed boundary oracle");
  T.hits+=Number(hit);T.refused+=Number(!hit);T.nodes+=z.nodes;T.zeroRefusals+=z.zeroRefusals;T.cacheHits+=z.cacheHits;
  if(z.work){ck(directedMeet(S,L,R,z.work-1,{maxExtra:k}).status==="UNKNOWN","directed cap");T.caps++}T.sources++
 }
 return T
}


// Canonical source-owner receipt. The three paths are a disjoint
// ownership partition of original IDs, not three independent copies.
// Row and activation signs describe before/after differences, not a
// claim that every intermediate single flip preserves exact cover.
function destinationReceipt(S,L,R,chosen,pay=()=>{}){
 let A=new Set(L),B=new Set(R.filter(i=>!A.has(i))),U=new Set([...A,...B]),X=new Set(chosen),lp=chosen.filter(i=>A.has(i)),rp=chosen.filter(i=>B.has(i)),meet=chosen.filter(i=>!U.has(i));pay(L.length+R.length+chosen.length);
 let oldL=Bidi.replay(S,[...A],pay),oldR=Bidi.replay(S,[...B],pay),l=Bidi.replay(S,lp,pay),r=Bidi.replay(S,rp,pay),m=Bidi.replay(S,meet,pay),all=Bidi.replay(S,chosen,pay),rows=[],signs=[];
 for(let i=0;i<S.C.length;i++){pay();let old=Number(U.has(i)),now=Number(X.has(i)),sign=now-old;signs.push({column:i,owner:A.has(i)?"left":B.has(i)?"right":"meet",sign,zeroChange:sign===0,selected:now})}
 for(let i=0;i<S.n;i++){pay();let a=Number(l[i]>=0),b=Number(r[i]>=0),c=Number(m[i]>=0),oa=Number(oldL[i]>=0),ob=Number(oldR[i]>=0),before=1-oa-ob,after=1-a-b-c,da=a-oa,db=b-ob;
  ck(before-da-db-c===after&&after===Number(all[i]<0),"destination signed balance");
  rows.push({row:i,left:a,right:b,meet:c,signLeft:da,signRight:db,signMeet:c,residualBefore:before,residual:after,zeroResidual:after===0,zeroChange:da===0&&db===0&&c===0})
 }
 let known=rows.map(s=>s.left+s.right);pay(S.n);
 let z=knownMeet(S,L,R,known,pay);ck(z.status==="POINT","destination to boundary");
 let ids=z.normalizedOrigins.flat(),phase=Array(z.roots.length).fill(-1);for(let j=0;j<ids.length;j++){pay();let p=Number(X.has(ids[j]))^z.color[j],k=z.component[j];if(phase[k]>=0)ck(phase[k]===p,"same original phase address");else phase[k]=p}
 let address=[];for(let j=0;j<phase.length;j++){pay();if(z.roots[j]<0)address.push(phase[j]);else ck(z.roots[j]===phase[j],"fixed phase receipt")}
 let recovered=z.reopen(address).chosen.concat(meet);pay(recovered.length);ck(recovered.length===X.size&&recovered.every(i=>X.has(i)),"destination boundary origin destination roundtrip");
 return {leftPath:lp,rightPath:rp,meetPath:meet,commonOrigin:L.filter(i=>R.includes(i)),originLeft:[...A],originRight:[...B],rows,signs,phaseAddress:address,knownOriginPayment:known}
}


function threeBankPullCampaign(){
 let seed=369193,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,hits:0,refused:0,caps:0,requiresThree:0,extraQueries:0,cubeLifts:0};
 for(let t=0;t<600;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=Bidi.source(n,C);
  function packing(){let rows=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(3)===0&&C[i].every(r=>!rows.has(r))){X.push(i);for(let r of C[i])rows.add(r)}return X}
  let L=packing(),R=packing(),D=C.map((_,i)=>i).filter(()=>rnd(4)===0),U=new Set(L.concat(R,D)),minimum=Infinity;
  for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true,d=0;for(let j=0;j<m;j++)if(a>>j&1){if(!U.has(j))d++;for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&rows.size===n)minimum=Math.min(minimum,d)}
  let opt={maxFree:20,maxOutside:3},z=affineBank(S,L,R,D,1e7,opt),q=affineBank(S,L,R,D,1e7,{...opt,cubeLift:true});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===(minimum<=3)&&q.status===z.status,"rank-three meet oracle");
  T.hits+=Number(minimum<=3);T.refused+=Number(minimum>3);T.requiresThree+=Number(minimum===3);T.extraQueries+=z.extraQueries;T.cubeLifts+=q.cubeLifts??0;
  if(z.work){ck(affineBank(S,L,R,D,z.work-1,opt).status==="UNKNOWN","three meet cap");T.caps++}T.sources++
 }return T
}

function neutralMeet(S,L,origins,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},best=L,pool=[],keys=new Set,queries=0,zero=0,gains=0,pairs=0,cores=0,events=[],seenPairs=new Set,exhausted=false,verifiedBest=false;
 function retain(x){pay(x.length);Bidi.replay(S,x,pay);let key=x.slice().sort((a,b)=>{pay();return a-b}).join(",");pay(x.length);if(keys.has(key))return false;keys.add(key);pool.push(x.slice());return true}
 const result=(status)=>({status,best:best.length,chosen:best,work,queries,zero,gains,pairs,cores,pool:pool.length,events,...(opt.retainPaths?{paths:pool}: {})});
 try{retain(L);verifiedBest=true;for(let x of origins){retain(x);if(x.length>best.length)best=x}let seed=opt.seed??369,rnd=n=>{pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 for(let t=0;t<(opt.rounds??10000)&&best.length*3<S.n;t++){pay();if(pool.length<2){exhausted=true;break}let i=t<pool.length-1?0:pool.length-1-rnd(Math.min(pool.length,12)),j=t<pool.length-1?t+1:rnd(pool.length);if(i===j)continue;let key=Math.min(i,j)+":"+Math.max(i,j);if(seenPairs.has(key))continue;seenPairs.add(key);
  let a=pool[i],b=pool[j];if(Math.max(a.length,b.length)<best.length-1)continue;let F=prepare(S,a,b,pay);pairs++;
  if(F.optimum>best.length){let q=F.conditioned([],true);retain(q.chosen);best=q.chosen;gains++;events.push({t,size:best.length,method:"pair",work});if(best.length*3===S.n)break}
  if(F.optimum<best.length-1)continue;
  let z=knownMeet(S,a,b,Array(S.n).fill(1),pay);if(z.status==="POINT"){retain(z.chosen);best=z.chosen;gains++;events.push({t,size:best.length,method:"known",work});break}cores++;let core=z.core,inside=F.union,ids=new Set();for(let r=0;r<S.n;r++){pay();if(core>>BigInt(r)&1n)for(let c of S.post[r]){pay();if(!inside.has(c))ids.add(c)}}let cand=[...ids];for(let k=cand.length-1;k>0;k--){let j=rnd(k+1);[cand[k],cand[j]]=[cand[j],cand[k]]}
  let kept=0;for(let c of cand){pay();let h=F.blockers(c);if(F.bound(h.a,h.b)+1<best.length)continue;let v=F.conditioned([c]);queries++;if(v.total<best.length)continue;let q=F.conditioned([c],true),isNew=retain(q.chosen);if(q.total>best.length){best=q.chosen;gains++;events.push({t,size:best.length,c,method:"core",work});if(best.length*3===S.n)break}else if(isNew)zero++;if(isNew&&++kept>=(opt.keep??3))break}
 }
 return result(verifiedBest&&best.length*3===S.n?"WITNESS":"UNKNOWN");
 }catch(e){if(e!==stop)throw e;return result(verifiedBest&&best.length*3===S.n?"WITNESS":"UNKNOWN")}
}
function neutralCampaign(){
 let seed=369231,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,paths:0,zero:0,gains:0,witnesses:0,caps:0};
 for(let t=0;t<240;t++){let n=3*(1+rnd(3)),m=1+rnd(11),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function packing(){let a=[],rows=new Set();for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=packing(),R=[packing(),packing(),packing()],z=neutralMeet(S,L,R,100000,{seed:t+369,rounds:60,retainPaths:true});ck(z.best>=Math.max(L.length,...R.map(x=>x.length)),"retained original size");for(let x of z.paths){Bidi.replay(S,x);T.paths++}Bidi.replay(S,z.chosen);ck(z.status!=="WITNESS"||z.chosen.length*3===n,"neutral witness");T.zero+=z.zero;T.gains+=z.gains;T.witnesses+=Number(z.status==="WITNESS");let a=neutralMeet(S,L,R,Math.max(0,z.work-1),{seed:t+369,rounds:60});ck(a.work<=Math.max(0,z.work-1),"neutral shared cap");T.caps++;T.sources++
 }
 return T;
}
function signedCoreCampaign(){
 let seed=369832,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,patterns:0,cores:0,coreImplications:0,queries:0,positive:0,caps:0,learned:0,reused:0};
 for(let t=0;t<300;t++){let n=3*(1+rnd(3)),m=1+rnd(11),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function packing(){let a=[],rows=new Set();for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=packing(),R=packing(),U=new Set(L.concat(R)),valid=new Set(),K=rnd(6),hit=false;
  for(let x=0;x<2**m;x++){T.subsets++;let rows=0n,ok=true,count=0,inside=true;for(let i=0;i<m;i++)if(x>>i&1){let b=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(rows&b){ok=false;break}rows|=b;if(!U.has(i)){inside=false;count++}}if(ok){if(inside)valid.add(rows);if(rows===(1n<<BigInt(n))-1n&&count<=K)hit=true}}
  for(let a=0;a<Math.min(64,2**n);a++){let mask=BigInt(a===0?2**n-1:rnd(2**n)),need=Array.from({length:n},(_,r)=>Number(mask>>BigInt(r)&1n)),z=knownMeet(S,L,R,need);ck((z.status==="POINT")===valid.has(mask),"known payment oracle");T.patterns++;if(z.status==="REFUSED"){T.cores++;ck(z.core!==undefined&&z.core>0n,"nonempty original core");for(let v of valid){T.coreImplications++;ck((v&z.core)!==(mask&z.core),"signed failure core universal implication")}}}
  let z=directedMeet(S,L,R,1e7,{maxExtra:K,deepen:true,signedCores:true,matchBound:false});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===hit,"signed core original oracle");T.queries++;T.positive+=Number(hit);T.learned+=z.learned;T.reused+=z.coreReuse;
  if(z.work){ck(directedMeet(S,L,R,z.work-1,{maxExtra:K,deepen:true,signedCores:true,matchBound:false}).status==="UNKNOWN","signed core cap");T.caps++}T.sources++
 }
 return T;
}
function bankProofCampaign(){
 let seed=369041,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,cores:0,empty:0,witnesses:0,phaseBranches:0,caps:0,coreRows:0};
 for(let t=0;t<600;t++){let n=3*(1+rnd(4)),m=1+rnd(13),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function packing(){let a=[],rows=new Set();for(let i=0;i<m;i++)if(rnd(3)===0&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=packing(),R=packing(),D=C.map((_,i)=>i).filter(()=>rnd(3)===0),U=new Set(L.concat(R,D)),H=[],bank=false;
  for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true,inside=true;for(let j=0;j<m;j++)if(a>>j&1){if(!U.has(j))inside=false;for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&rows.size===n){H.push(BigInt(a));if(inside)bank=true}}
  let z=bankMeet(S,L,R,D,1e7,{omittedProof:true});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===bank,"phase proof bank oracle");if(z.status==="REFUSED"){ck(z.core!==undefined&&H.every(x=>Boolean(x&z.core)),"phase proof original omitted implication");T.cores++;T.empty+=Number(z.core===0n);T.coreRows+=z.coreRows}else T.witnesses++;
  ck(bankMeet(S,L,R,D,z.work-1,{omittedProof:true}).status==="UNKNOWN","phase proof cap");T.caps++;T.phaseBranches+=z.phaseBranches;T.sources++;
 }return T;
}
function pairCoreCampaign(){
 let seed=369208,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,patterns:0,cores:0,implications:0,positive:0,batchQueries:0,batchCaps:0};
 for(let t=0;t<350;t++){let n=3*(1+rnd(3)),m=1+rnd(11),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=[...new Set(L.concat(R))],valid=new Set,yes=false,K=rnd(6);
  for(let x=0;x<2**m;x++){let p=0n,ok=true,outside=0;for(let i=0;i<m;i++)if(x>>i&1){let mask=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(p&mask){ok=false;break}p|=mask;outside+=Number(!U.includes(i))}if(ok){if(!outside)valid.add(p);if(outside<=K&&p===(1n<<BigInt(n))-1n)yes=true}}
  for(let k=0;k<Math.min(32,2**n);k++){let p=BigInt(k===0?2**n-1:rnd(2**n)),need=Array.from({length:n},(_,r)=>Number(p>>BigInt(r)&1n)),z=pairConflictCores(S,L,R,need);ck((z.status==="POINT")===valid.has(p),"batch phase exact pattern");T.patterns++;T.positive+=Number(z.status==="POINT");for(let c of z.cores){T.cores++;for(let v of valid){T.implications++;ck((v&c)!==(p&c),"batch original path implication")}}}
  let z=directedMeet(S,L,R,1e7,{maxExtra:K,deepen:true,signedCores:true,coreBatch:true,matchBound:false});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"batch directed source oracle");T.batchQueries++;ck(directedMeet(S,L,R,z.work-1,{maxExtra:K,deepen:true,signedCores:true,coreBatch:true,matchBound:false}).status==="UNKNOWN","batch directed cap");T.batchCaps++;T.sources++
 }
 return T
}
function integerCycleCampaign(){
 let seed=369651,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,positive:0,caps:0,normals:0,basis:0,demands:0,refusals:0,patterns:0,imageChecks:0};
 for(let t=0;t<400;t++){let n=3*(1+rnd(3)),m=1+rnd(11),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),K=rnd(6),yes=false,I=integerPairCycles(S,L,R),Q=boundaryQuotient(S,L,R);
  ck(I.basis===Q.dim,"integer basis rank");T.basis+=I.basis;T.normals+=I.normals.length;
  for(let x=0;x<2**m;x++){T.subsets++;let p=0n,ok=true,outside=0;for(let i=0;i<m;i++)if(x>>i&1){let mask=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(p&mask){ok=false;break}p|=mask;outside+=Number(!U.has(i))}if(ok&&outside<=K&&p===(1n<<BigInt(n))-1n)yes=true}
  for(let k=0;k<Math.min(32,2**n);k++){let p=BigInt(rnd(2**n)),need=Array.from({length:n},(_,r)=>Number(p>>BigInt(r)&1n)),z=knownMeet(S,L,R,need),zero=I.normals.every(v=>v.plus.reduce((a,r)=>a+need[r],0)===v.minus.reduce((a,r)=>a+need[r],0));T.patterns++;if(z.status==="POINT"){ck(zero,"integer image necessary");T.imageChecks++}}
  let z=directedMeet(S,L,R,1e7,{maxExtra:K,deepen:true,signedCores:true,integerCycles:true,matchBound:false});ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"integer directed original oracle");T.queries++;T.positive+=Number(yes);T.demands+=z.integerDemands;T.refusals+=z.integerRefusals;ck(directedMeet(S,L,R,z.work-1,{maxExtra:K,deepen:true,signedCores:true,integerCycles:true,matchBound:false}).status==="UNKNOWN","integer directed cap");T.caps++;T.sources++
 }return T
}
function integerGuardCampaign(){
 let seed=369652,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,positive:0,caps:0,patterns:0,patternPositive:0,guards:0,cycles:0,refusals:0};
 for(let t=0;t<400;t++){let n=3*(1+rnd(3)),m=1+rnd(11),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),K=rnd(6),yes=false,I=integerPairCycles(S,L,R,()=>{},{guards:true,shortGuards:2});T.guards+=I.guards;T.cycles+=I.cycleCount;
  for(let x=0;x<2**m;x++){T.subsets++;let p=0n,ok=true,outside=0;for(let i=0;i<m;i++)if(x>>i&1){let mask=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(p&mask){ok=false;break}p|=mask;outside+=Number(!U.has(i))}if(ok&&outside<=K&&p===(1n<<BigInt(n))-1n)yes=true}
  for(let p=0;p<2**n;p++){let need=Array.from({length:n},(_,r)=>(p>>r)&1),z=knownMeet(S,L,R,need),ok=I.normals.every(v=>{let w=v.plus.reduce((a,r)=>a+1-need[r],0)-v.minus.reduce((a,r)=>a+1-need[r],0);return w>=v.low&&w<=v.high});ck(ok===(z.status==="POINT"),"integer box exact Boolean projection");T.patterns++;T.patternPositive+=Number(ok)}
  let opt={maxExtra:K,deepen:true,signedCores:true,integerCycles:true,integerGuards:true,shortGuards:2,matchBound:false},z=directedMeet(S,L,R,1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"guard directed original oracle");T.queries++;T.positive+=Number(yes);T.refusals+=z.integerRefusals;ck(directedMeet(S,L,R,z.work-1,opt).status==="UNKNOWN","guard cap");T.caps++;T.sources++
 }return T
}
function boxClosureCampaign(){
 let seed=369782,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,positive:0,caps:0,passes:0,forced:0,forbidden:0,pruned:0,refusals:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),K=rnd(6),yes=false;
  for(let x=0;x<2**m;x++){T.subsets++;let p=0n,ok=true,outside=0;for(let i=0;i<m;i++)if(x>>i&1){let mask=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(p&mask){ok=false;break}p|=mask;outside+=Number(!U.has(i))}if(ok&&outside<=K&&p===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxExtra:K,deepen:true,integerCycles:true,integerGuards:true,boxClosure:true,matchBound:false},z=directedMeet(S,L,R,1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"signed box closure original oracle");T.queries++;T.positive+=Number(yes);T.passes+=z.boxPasses;T.forced+=z.boxForced;T.forbidden+=z.boxForbidden;T.pruned+=z.boxPruned;T.refusals+=z.boxRefusals;ck(directedMeet(S,L,R,z.work-1,opt).status==="UNKNOWN","box closure cap");T.caps++;T.sources++
 }return T
}
function binaryRowCampaign(){
 let seed=369849,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,positive:0,caps:0,clauses:0,passes:0,forced:0,pruned:0,refusals:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),K=rnd(6),yes=false;
  for(let x=0;x<2**m;x++){T.subsets++;let p=0n,ok=true,outside=0;for(let i=0;i<m;i++)if(x>>i&1){let mask=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(p&mask){ok=false;break}p|=mask;outside+=Number(!U.has(i))}if(ok&&outside<=K&&p===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxExtra:K,deepen:true,integerCycles:true,integerGuards:true,shortGuards:2,binaryRowPull:true,binaryCandidatePull:true,matchBound:false},z=directedMeet(S,L,R,1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"binary row pull original oracle");T.queries++;T.positive+=Number(yes);T.clauses+=z.binaryRowClauses;T.passes+=z.binaryRowPasses;T.forced+=z.binaryRowForced;T.pruned+=z.binaryRowPruned;T.refusals+=z.binaryRowRefusals;ck(directedMeet(S,L,R,z.work-1,opt).status==="UNKNOWN","binary row cap");T.caps++;T.sources++
 }return T
}
function dualExteriorCampaign(){
 let seed=369371,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,queries:0,positive:0,caps:0,pruned:0,rejected:0,residualPasses:0,residualRaised:0,residualPruned:0,residualRefused:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),K=rnd(6),yes=false,Q=12,y=Array(n).fill(-Q);
  for(let k=0;k<3;k++)for(let r=0;r<n;r++){if(!S.post[r].length)continue;let room=Math.min(...S.post[r].map(i=>(U.has(i)?0:Q)-C[i].reduce((a,q)=>a+y[q],0)));y[r]+=t%2===0?room:Math.min(room,rnd(Q+1))}
  let cert={scale:Q,weights:y};for(let x=0;x<2**m;x++){T.subsets++;let mask=0n,ok=true,outside=0;for(let i=0;i<m;i++)if(x>>i&1){let z=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(mask&z){ok=false;break}mask|=z;outside+=Number(!U.has(i))}if(ok&&outside<=K&&mask===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxOutside:K,dual:cert,dualRowBound:true,dualFrontier:true,residualDual:true},D=C.map((_,i)=>i),z=bankMeet(S,L,R,D,1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"dual bank bounded original oracle");ck(bankMeet(S,L,R,D,z.work-1,opt).status==="UNKNOWN","dual bank cap");T.queries++;T.positive+=Number(yes);T.pruned+=z.dualPruned;T.rejected+=z.dualRejects;T.residualPasses+=z.residualDualPasses;T.residualRaised+=z.residualDualRaised;T.residualPruned+=z.residualDualPruned;T.residualRefused+=z.residualDualRefusals;T.caps++;T.sources++
 }return T
}
function coreDualCampaign(){
 let seed=369917,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,positives:0,priced:0,cores:0,caps:0,forced:0,refused:0,branches:0,overpay:0};
 for(let t=0;t<350;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),K=rnd(5),Q=12,weights=Array(n).fill(0),slack=C.map((_,i)=>U.has(i)?0:Q),cores=[],yes=false;
  for(let k=0;k<3;k++){let bank=C.flatMap((_,i)=>U.has(i)||rnd(3)===0?[i]:[]),z=bankMeet(S,L,R,bank,1e7,{omittedProof:true});if(z.status!=="REFUSED"||!z.core)continue;let ids=C.flatMap((_,i)=>z.core>>BigInt(i)&1n?[i]:[]),w=Math.min(...ids.map(i=>slack[i]),1+rnd(6));if(!w)continue;for(let i of ids)slack[i]-=w;cores.push({bank,core:z.core.toString(16),weight:w})}
  T.priced+=Number(!!cores.length);T.cores+=cores.length;
  for(let x=0;x<2**m;x++){T.subsets++;let mask=0n,ok=true,out=0;for(let i=0;i<m;i++)if(x>>i&1){let z=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(mask&z){ok=false;break}mask|=z;out+=Number(!U.has(i))}if(ok&&out<=K&&mask===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxOutside:K,dual:{scale:Q,weights,cores},dualFrontier:true,corePull:true,coreBranch:true},z=bankMeet(S,L,R,C.map((_,i)=>i),1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"core dual original oracle");ck(bankMeet(S,L,R,C.map((_,i)=>i),z.work-1,opt).status==="UNKNOWN","core dual cap");T.sources++;T.caps++;T.positives+=Number(yes);T.forced+=z.coreForces;T.refused+=z.coreRefusals;T.branches+=z.coreBranches;T.overpay+=z.coreOverpay;
 }return T
}
function shellCountCampaign(){
 let seed=369916,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,positives:0,caps:0,exteriorPruned:0};
 for(let t=0;t<400;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),costBank=C.flatMap((_,i)=>U.has(i)||rnd(3)===0?[i]:[]),A=new Set(costBank),K=rnd(5),yes=false;
  for(let x=0;x<2**m;x++){T.subsets++;let mask=0n,ok=true,out=0;for(let i=0;i<m;i++)if(x>>i&1){let z=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(mask&z){ok=false;break}mask|=z;out+=Number(!A.has(i))}if(ok&&out<=K&&mask===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxOutside:K,costBank,dualFrontier:true},z=bankMeet(S,L,R,C.map((_,i)=>i),1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"shell cardinality original oracle");ck(bankMeet(S,L,R,C.map((_,i)=>i),z.work-1,opt).status==="UNKNOWN","shell cardinality cap");T.sources++;T.caps++;T.positives+=Number(yes);T.exteriorPruned+=z.exteriorPruned
 }return T
}
function shellAffineMeet(S,bank,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},rank=0,free=0,setup=0,prefixes=0,joins=0,guards=0,lifts=0,boolean=0,depths=0;
 let result=(status,extra={})=>({status,work,rank,free,setup,prefixes,joins,guards,lifts,boolean,depths,...extra});
 try{
  let {n,C}=S,U=[...new Set(bank)],inside=new Set(U),N=U.length,K=opt.maxExtra??3,W=1+Math.ceil((n+N)/32),CW=1+Math.ceil(C.length/32),basis=new Map(),kernels=[];
  ck(Number.isInteger(K)&&K>=0&&K<=3,"shell bounded depth");pay(n+C.length+N);
  const add=(a,b)=>{pay(W);return add3(a,b)},sub=(a,b)=>{pay(W);return sub3(a,b)},mask=rows=>rows.reduce((a,r)=>{pay();return a|1n<<BigInt(r)},0n);
  for(let j=0;j<N;j++){let id=U[j];ck(Number.isInteger(id)&&id>=0&&id<C.length,"shell column");let v=[mask(C[id]),0n],x=[1n<<BigInt(j),0n];for(;;){pay(W);let p=(v[0]|v[1])&-(v[0]|v[1]);if(!p){kernels.push(x);free++;break}let a=basis.get(p);if(!a){if(!(v[0]&p)){v=neg3(v);x=neg3(x)}basis.set(p,{v,x});rank++;break}if(v[0]&p){v=sub(v,a.v);x=sub(x,a.x)}else{v=add(v,a.v);x=add(x,a.x)}}}
  if(free>(opt.maxFree??4))return result("UNKNOWN",{reason:"retained kernel cap"});
  function reduce(v){let rem=z3,x=z3;for(;;){pay(W);let p=(v[0]|v[1])&-(v[0]|v[1]);if(!p)break;let a=basis.get(p);if(!a){if(v[0]&p){rem=[rem[0]|p,rem[1]];v=[v[0]^p,v[1]]}else{rem=[rem[0],rem[1]|p];v=[v[0],v[1]^p]}continue}if(v[0]&p){v=sub(v,a.v);x=add(x,a.x)}else{v=add(v,a.v);x=sub(x,a.x)}}return {rem,x}}
  let row=Array.from({length:n},(_,r)=>reduce([1n<<BigInt(r),0n])),target={rem:z3,x:z3};
  for(let a of row){target.rem=add(target.rem,a.rem);target.x=add(target.x,a.x)}
  let phases=[target.x];for(let k of kernels){let m=phases.length;for(let i=0;i<m;i++)phases.push(add(phases[i],k))}
  let A=[],remPost=new Map(),rowPost=Array(n).fill(0n),at=new Map();
  for(let id=0;id<C.length;id++){pay();if(inside.has(id))continue;let rem=z3,x=z3;for(let r of C[id]){rem=add(rem,row[r].rem);x=add(x,row[r].x)}let bit=1n<<BigInt(A.length),a={id,rem,x,bit,mask:mask(C[id]),ord:A.length};A.push(a);at.set(bit,a);let key=key3(rem);pay(CW);remPost.set(key,(remPost.get(key)??0n)|bit);for(let r of C[id]){pay(CW);rowPost[r]|=bit}}
  const all=(1n<<BigInt(A.length))-1n;
  for(let a of A){pay(CW);a.after=all&~((a.bit<<1n)-1n);a.conflict=C[a.id].reduce((v,r)=>{pay(CW);return v|rowPost[r]},0n)}
  // Four-coordinate projected guard tables. For a given target cheap
  // coefficient block, the final exterior trace must avoid residue 2.
  // These are necessary filters; full chart and original rank replay
  // remain authoritative. No product of all Boolean cheap phases.
  let groups=[],num=Math.min(Math.ceil(N/4),opt.guardGroups??12);
  for(let g=0;g<num;g++){let shift=BigInt(4*g),len=Math.min(4,N-4*g),lo=(1n<<BigInt(len))-1n,post=Array.from({length:len},()=>[0n,0n,0n]);
   for(let a of A)for(let b=0;b<len;b++){pay(CW);let bit=1n<<(shift+BigInt(b)),v=a.x[0]&bit?1:a.x[1]&bit?2:0;post[b][v]|=a.bit}
   let T=new Map();for(let z=0;z<3**len;z++){let x=z,p=0,m=0,live=all;for(let b=0;b<len;b++){pay(CW);let c=x%3;x=Math.floor(x/3);if(c===1)p|=1<<b;if(c===2)m|=1<<b;live&=~post[b][(c+1)%3]}T.set(p|(m<<4),live)}
   groups.push({shift,lo,T})
  }
  setup=work;
  function count(v){let k=0;while(v){pay();let x=Number(v&0xffffffffn)>>>0;v>>=32n;x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);k+=(((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}return k}
  function lift(x,rem,chosen){pay(W);lifts++;if(rem[0]||rem[1]||x[1])return null;boolean++;if(count(x[0])+chosen.length!==n/3)return null;let ids=chosen.map(a=>a.id);for(let j=0;j<N;j++){pay();if(x[0]>>BigInt(j)&1n)ids.push(U[j])}let z=Bidi.replay(S,ids,pay);ck(ids.length*3===n&&z.every(i=>i>=0),"shell exact original replay");return ids}
  function final(x,rem,chosen,avail){pay(CW);let live=avail&(remPost.get(key3(rem))??0n);if(!live)return null;for(let g of groups){pay(CW);guards++;let k=Number((x[0]>>g.shift)&g.lo)|(Number((x[1]>>g.shift)&g.lo)<<4);live&=g.T.get(k);if(!live)return null}while(live){pay(CW);let b=live&-live;live^=b;let a=at.get(b);joins++;let z=lift(sub(x,a.x),sub(rem,a.rem),chosen.concat(a));if(z)return z}return null}
  for(let x of phases){let z=lift(x,target.rem,[]);if(z)return result("WITNESS",{chosen:z,exterior:0})}
  depths=1;if(K===0)return result("REFUSED");
  for(let x of phases){let z=final(x,target.rem,[],all);if(z)return result("WITNESS",{chosen:z,exterior:1})}
  depths=2;if(K===1)return result("REFUSED");
  for(let a of A){pay(W);prefixes++;let rem=sub(target.rem,a.rem),avail=a.after&~a.conflict;for(let x of phases){let z=final(sub(x,a.x),rem,[a],avail);if(z)return result("WITNESS",{chosen:z,exterior:2})}}
  depths=3;if(K===2)return result("REFUSED");
  for(let a of A){let rem=sub(target.rem,a.rem),base=phases.map(x=>sub(x,a.x));let avail=a.after&~a.conflict;while(avail){pay(CW);let b=avail&-avail;avail^=b;let p=at.get(b);prefixes++;let rr=sub(rem,p.rem),rest=avail&~p.conflict;for(let x of base){let z=final(sub(x,p.x),rr,[a,p],rest);if(z)return result("WITNESS",{chosen:z,exterior:3})}}}
  depths=4;return result("REFUSED");
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function shellAffineCampaign(){
 let seed=369310,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,positive:0,caps:0,prefixes:0,guards:0,lifts:0,refused:0,kernelUnknown:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C),bank=C.flatMap((_,i)=>rnd(2)?[i]:[]),inside=new Set(bank),K=rnd(4),yes=false;
  for(let x=0;x<2**m;x++){T.subsets++;let mask=0n,ok=true,out=0;for(let i=0;i<m;i++)if(x>>i&1){let z=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(mask&z){ok=false;break}mask|=z;out+=Number(!inside.has(i))}if(ok&&out<=K&&mask===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxExtra:K,maxFree:4,guardGroups:3},z=shellAffineMeet(S,bank,1e7,opt);if(z.status==="UNKNOWN"){ck(z.reason==="retained kernel cap","unexpected shell cap");T.kernelUnknown++;continue}ck((z.status==="WITNESS")===yes,"affine shell original oracle");ck(shellAffineMeet(S,bank,z.work-1,opt).status==="UNKNOWN","affine shell cap");T.sources++;T.caps++;T.positive+=Number(yes);T.refused+=Number(!yes);T.prefixes+=z.prefixes;T.guards+=z.guards;T.lifts+=z.lifts
 }return T
}
function shellDualCampaign(){
 let seed=369624,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,positives:0,priced:0,multi:0,caps:0,forces:0,refused:0,overpay:0};
 for(let t=0;t<400;t++){let n=3*(1+rnd(4)),m=1+rnd(12),C=Array.from({length:m},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(3)===0&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),bank=C.flatMap((_,i)=>U.has(i)||rnd(4)===0?[i]:[]),A=new Set(bank),K=rnd(5),Q=12,weights=Array(n).fill(0),cores=[],yes=false,minimum=0;
  for(let k=0;k<=3;k++){let z=shellAffineMeet(S,bank,1e7,{maxExtra:k,maxFree:4,guardGroups:12});if(z.status!=="REFUSED")break;minimum=k+1}
  let mask=C.reduce((a,_,i)=>A.has(i)?a:a|1n<<BigInt(i),0n);if(minimum&&mask){cores.push({bank,core:mask.toString(16),weight:1+rnd(Q),minimum,proof:"affineShell"});T.priced++;T.multi+=Number(minimum>1)}
  for(let x=0;x<2**m;x++){T.subsets++;let mask=0n,ok=true,out=0;for(let i=0;i<m;i++)if(x>>i&1){let z=C[i].reduce((a,r)=>a|1n<<BigInt(r),0n);if(mask&z){ok=false;break}mask|=z;out+=Number(!U.has(i))}if(ok&&out<=K&&mask===(1n<<BigInt(n))-1n)yes=true}
  let opt={maxOutside:K,dual:{scale:Q,weights,cores},dualFrontier:true,corePull:true,coreBranch:true},z=bankMeet(S,L,R,C.map((_,i)=>i),1e7,opt);ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===yes,"shell dual original oracle");ck(bankMeet(S,L,R,C.map((_,i)=>i),z.work-1,opt).status==="UNKNOWN","shell dual cap");T.sources++;T.caps++;T.positives+=Number(yes);T.forces+=z.coreForces;T.refused+=z.coreRefusals;T.overpay+=z.coreOverpay
 }return T
}
function dualSessionCampaign(){
 let seed=369130,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,caps:0,mutation:0,total:0,positive:0,proof:0};
 for(let t=0;t<300;t++){let n=3*(1+rnd(3)),m=1+rnd(10),C=Array.from({length:m},()=>{let a=new Set;while(a.size<3)a.add(rnd(n));return [...a]}),S=Bidi.source(n,C);
  function pack(){let a=[],rows=new Set;for(let i=0;i<m;i++)if(rnd(3)===0&&C[i].every(r=>!rows.has(r))){a.push(i);for(let r of C[i])rows.add(r)}return a}
  let L=pack(),R=pack(),U=new Set(L.concat(R)),bank=C.flatMap((_,i)=>U.has(i)||rnd(4)===0?[i]:[]),A=new Set(bank),Kmax=3,cert={scale:12,weights:Array(n).fill(0),cores:[]},minimum=0;
  for(let k=0;k<=2;k++){let z=shellAffineMeet(S,bank,1e7,{maxExtra:k,maxFree:4,guardGroups:12});if(z.status!=="REFUSED")break;minimum=k+1}
  let mask=C.reduce((a,_,i)=>A.has(i)?a:a|1n<<BigInt(i),0n);if(minimum&&mask){cert.cores.push({bank,core:mask.toString(16),weight:1+rnd(12),minimum,proof:"affineShell"});T.proof++}
  let expected=[];for(let K=0;K<=Kmax;K++){let z=bankMeet(S,L,R,C.map((_,i)=>i),1e7,{maxOutside:K,dual:cert,dualFrontier:true,corePull:true,coreBranch:true});ck(z.status!=="UNKNOWN","direct session comparison");expected.push(z.status)}
  let open=dualSectionSession(S,L,R,cert,Kmax,1e7);ck(open.status==="VERIFIED","dual section admission");ck(dualSectionSession(S,L,R,cert,Kmax,open.work-1).status==="UNKNOWN","section admission cap");T.caps++;
  let oldC=C[0].slice();C[0][0]=-1;cert.weights[0]=999999;L.push(-1);T.mutation++;
  let total=open.work;for(let K=0;K<=Kmax;K++){let z=open.query(K,1e7,{corePull:true,coreBranch:true});ck(z.status===expected[K],"immutable verified query");ck(z.coreProofWork===0,"no proof reopen");total+=z.work;ck(z.totalWork===total,"all inclusive section charge");T.queries++;T.positive+=Number(z.status==="WITNESS")}
  ck(open.state().work===total,"retained section state");ck(open.query(Kmax,0).status==="UNKNOWN"&&open.state().work===total,"atomic exhausted query");T.total+=total;T.sources++;
 }return T
}
module.exports={dualSectionSession,dualSessionCampaign,shellDualCampaign,shellAffineMeet,shellAffineCampaign,shellCountCampaign,coreDualCampaign,exteriorDual,dualExteriorCampaign,binaryRowImplications,binaryRowCampaign,boxClosureCampaign,integerGuardCampaign,integerPairCycles,integerCycleCampaign,pairConflictCores,pairCoreCampaign,bankProofCampaign,neutralMeet,neutralCampaign,signedCoreCampaign,prepare,pull,campaign,bankMeet,bankMeetCampaign,knownMeet,knownCampaign,boundaryQuotient,affinePull,affineCampaign,affineBank,affineBankCampaign,bankPullCampaign,directedMeet,directedCampaign,destinationReceipt,threeBankPullCampaign};
if(require.main===module)console.log(JSON.stringify({conditioned:campaign(),bank:bankMeetCampaign(),bankProof:bankProofCampaign(),dualExterior:dualExteriorCampaign(),coreDual:coreDualCampaign(),shellCount:shellCountCampaign(),shellAffine:shellAffineCampaign(),shellDual:shellDualCampaign(),dualSession:dualSessionCampaign(),known:knownCampaign(),affine:affineCampaign(),affineBank:affineBankCampaign(),bankPull:bankPullCampaign(),directed:directedCampaign(),signedCores:signedCoreCampaign(),pairCores:pairCoreCampaign(),integerCycles:integerCycleCampaign(),integerGuards:integerGuardCampaign(),boxClosure:boxClosureCampaign(),binaryRows:binaryRowCampaign(),neutral:neutralCampaign(),three:threeBankPullCampaign()}));
