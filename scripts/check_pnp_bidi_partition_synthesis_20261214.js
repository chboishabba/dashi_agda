'use strict';
// Johl Brown / DASHI. Two-sided original partial-cover synthesis.
// Classical Konig matching/vertex-cover duality, applied to the
// cross-conflict graph of two disjoint original partial packings.
// No promise that an arbitrary pair contains a full cover.
const ck=(v,m)=>{if(!v)throw Error(m)};
function source(n,C,pay=()=>{}){
 let post=Array.from({length:n},()=>[]);pay(n+C.length);
 for(let i=0;i<C.length;i++){ck(C[i].length===3&&new Set(C[i]).size===3,"triple");for(let r of C[i]){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");post[r].push(i)}}
 return {n,C,post}
}
function replay(S,X,pay=()=>{}){let a=new Int32Array(S.n).fill(-1);pay(S.n);for(let i of X){pay();ck(Number.isInteger(i)&&i>=0&&i<S.C.length,"column");for(let r of S.C[i]){pay();ck(a[r]<0,"disjoint original packing");a[r]=i}}return a}
function join(S,L,R,pay=()=>{},retainRelation=false){
 const la=replay(S,L,pay),ra=replay(S,R,pay),right=new Set(R),left=new Set(L),common=L.filter(i=>right.has(i)),A=L.filter(i=>!right.has(i)),B=R.filter(i=>!left.has(i));pay(L.length+R.length);
 let ri=new Map(B.map((v,j)=>[v,j])),adj=A.map(i=>{let q=new Set();for(let r of S.C[i]){pay();let j=ri.get(ra[r]);if(j!==undefined)q.add(j)}return [...q]});
 let p=new Int32Array(A.length).fill(-1),q=new Int32Array(B.length).fill(-1),matching=0,vis=new Int32Array(B.length),epoch=0;
 function augment(i){pay();for(let j of adj[i]){pay();if(vis[j]===epoch)continue;vis[j]=epoch;if(q[j]<0||augment(q[j])){p[i]=j;q[j]=i;return true}}return false}
 for(let i=0;i<A.length;i++){epoch++;if(augment(i))matching++}
 // Alternate from unmatched left vertices. Complement of Konig cover
 // is maximum independent set. The dual certificate is checked.
 let zl=new Uint8Array(A.length),zr=new Uint8Array(B.length),queue=[];
 for(let i=0;i<A.length;i++){pay();if(p[i]<0){zl[i]=1;queue.push(i)}}
 for(let t=0;t<queue.length;t++){let i=queue[t];for(let j of adj[i]){pay();if(p[i]===j||zr[j])continue;zr[j]=1;let h=q[j];ck(h>=0,"augmenting path after maximum");if(!zl[h]){zl[h]=1;queue.push(h)}}}
 let X=common.concat(A.filter((_,i)=>zl[i]),B.filter((_,j)=>!zr[j])),cover=A.filter((_,i)=>!zl[i]).length+B.filter((_,j)=>zr[j]).length;
 pay(A.length+B.length);ck(cover===matching&&X.length===common.length+A.length+B.length-matching,"dual size");
 for(let i=0;i<A.length;i++)for(let j of adj[i]){pay();ck(!zl[i]||zr[j],"edge covered")}
 replay(S,X,pay);

 // All minimum vertex covers hit every matched edge exactly once
 // and contain no unmatched vertex. Phase 1 retains the left endpoint;
 // phase 0 retains the right endpoint. A cross-edge i->j enforces
 // phase(i) <= phase(mate(j)); unmatched endpoints induce pins.
 function phaseRelation(){
  let g=Array.from({length:A.length},()=>[]),h=Array.from({length:A.length},()=>[]),dom=new Int8Array(A.length).fill(-1),queue=[];pay(A.length+B.length);
  let contradiction=false;function set(i,b){pay();if(dom[i]===b)return;if(dom[i]>=0){contradiction=true;return}dom[i]=b;queue.push(i)}
  for(let i=0;i<A.length;i++)for(let j of adj[i]){pay();let k=q[j];if(p[i]<0){ck(k>=0,"unmatched edge");set(k,1)}else if(k<0)set(i,0);else if(k!==i){g[i].push(k);h[k].push(i)}}
  function propagate(){for(let t=0;t<queue.length;t++){let i=queue[t],b=dom[i];for(let j of b?g[i]:h[i]){pay();set(j,b)}}queue=[]}
  propagate();ck(!contradiction,"maximum matching phase consistency");
  let support=common.concat(A.filter((_,i)=>p[i]<0||dom[i]!==0),B.filter((_,j)=>q[j]<0||dom[q[j]]!==1));pay(A.length+B.length);
  let root=dom.slice(),free=[];for(let i=0;i<A.length;i++){pay();if(p[i]>=0&&root[i]<0)free.push(i)}
  function materialize(pins=[],rnd=null){dom=root.slice();queue=[];contradiction=false;pay(A.length);
   for(let [i,b] of pins){ck(Number.isInteger(i)&&i>=0&&i<A.length&&p[i]>=0&&(b===0||b===1),"phase pin");set(i,b);propagate();if(contradiction)return null}
   let order=free.slice();if(rnd)for(let i=order.length-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
   for(let i of order){pay();if(dom[i]<0){set(i,rnd?rnd(2):0);propagate();ck(!contradiction,"free phase extension")}}
   let Y=common.concat(A.filter((_,i)=>p[i]<0||dom[i]===1),B.filter((_,j)=>q[j]<0||dom[q[j]]===0));pay(A.length+B.length);
   ck(Y.length===X.length,"phase cardinality");replay(S,Y,pay);return Y
  }

  // Pull new original columns through the whole optimum relation,
  // not through a chosen realization. A Horn phase closure with
  // unary pins is inconsistent iff positive and negative closures meet.
  function extend(maxExtra=2){
   const {n,C,post}=S, W=1+Math.ceil(A.length/32), ai=new Map(A.map((i,j)=>[i,j])),bi=new Map(B.map((i,j)=>[i,j])),both=new Set(common),cache=[new Map(),new Map()];
   let base=[0n,0n];for(let i=0;i<A.length;i++){pay(W);if(root[i]>=0)base[root[i]]|=1n<<BigInt(i)}
   function reach(i,v){let M=cache[v];pay();if(M.has(i))return M.get(i);let seen=new Set([i]),Q=[i],mask=0n;for(let t=0;t<Q.length;t++){let j=Q[t];pay(W);mask|=1n<<BigInt(j);for(let k of v?g[j]:h[j]){pay();if(!seen.has(k)){seen.add(k);Q.push(k)}}}M.set(i,mask);return mask}
   function close(pins){let a=base[0],b=base[1];for(let [i,v] of pins){pay(W);if(v)b|=reach(i,1);else a|=reach(i,0)}return a&b?null:[a,b]}
   let rows=Array(n).fill(null),possible=0;
   for(let j=0;j<n;j++){
    pay();let pins=[],ok=true;
    if(la[j]>=0){let i=ai.get(la[j]);if(both.has(la[j])||i===undefined||p[i]<0)ok=false;else pins.push([i,0])}
    if(ra[j]>=0){let i=bi.get(ra[j]);if(both.has(ra[j])||i===undefined||q[i]<0)ok=false;else pins.push([q[i],1])}
    if(ok&&close(pins)){rows[j]=pins;possible++}
   }
   let checked=new Set(),cand=[],union=new Set(L.concat(R));
   for(let j=0;j<n;j++)if(rows[j]!==null)for(let i of post[j]){
    pay();if(checked.has(i)||union.has(i))continue;checked.add(i);if(C[i].some(k=>rows[k]===null))continue;
    let pins=C[i].flatMap(k=>rows[k]),z=close(pins);if(z)cand.push({i,pins,z})
   }
   let chosen=cand.length?[cand[0]]:[];
   // Pairwise compatibility suffices for any set of these unary
   // closures. Here materialize at most two additional disjoint columns.
   if(maxExtra>=2)outer:for(let a=0;a<cand.length;a++)for(let b=a+1;b<cand.length;b++){
    pay(W);let u=cand[a],v=cand[b];if((u.z[0]&v.z[1])||(u.z[1]&v.z[0])||C[u.i].some(j=>C[v.i].includes(j)))continue;chosen=[u,v];break outer
   }
   if(!chosen.length)return {X:null,possible,candidates:cand.length,gain:0};
   let Y=materialize(chosen.flatMap(c=>c.pins));ck(Y!==null,"phase pull closure");Y=Y.concat(chosen.map(c=>c.i));replay(S,Y,pay);return {X:Y,possible,candidates:cand.length,gain:chosen.length}
  }

  return {support,free:free.length,materialize,extend,A,B,matched:[...p],mate:[...q],forced:[...root]}
 }

 return {X,matching,cover,common:common.length,left:A.length,right:B.length,...(retainRelation?{phase:phaseRelation()}:{})}
}
function campaign(){
 let seed=369073,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,joins:0,strict:0};
 for(let t=0;t<700;t++){
  let n=3+rnd(10),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=source(n,C);
  function packing(){let used=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!used.has(r))){X.push(i);for(let r of C[i])used.add(r)}return X}
  let L=packing(),R=packing(),U=[...new Set(L.concat(R))],best=0;
  for(let mask=0;mask<2**U.length;mask++){T.subsets++;let rows=new Set(),k=0,ok=true;for(let j=0;j<U.length;j++)if(mask>>j&1){k++;for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}}if(ok)best=Math.max(best,k)}
  let z=join(S,L,R,()=>{},true),y=join(S,R,L);ck(z.X.length===best&&y.X.length===best,"two-sided union optimum");let support=new Set();for(let mask=0;mask<2**U.length;mask++){let rows=new Set(),k=0,ok=true;for(let j=0;j<U.length;j++)if(mask>>j&1){k++;for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&k===best){let selected=new Set(U.filter((_,j)=>mask>>j&1));for(let i of selected)support.add(i);let pins=z.phase.A.flatMap((i,j)=>z.phase.matched[j]>=0?[[j,Number(selected.has(i))]]:[]),Y=z.phase.materialize(pins);ck(Y&&Y.length===selected.size&&Y.every(i=>selected.has(i)),"all optimal manifestations reopen");T.fullPhaseReopens=(T.fullPhaseReopens??0)+1}}ck(support.size===z.phase.support.length&&z.phase.support.every(i=>support.has(i)),"complete optimum support");for(let j=0;j<4;j++)ck(z.phase.materialize([],rnd).length===best,"phase optimum");for(let j=0;j<z.phase.A.length;j++)if(z.phase.matched[j]>=0)for(let b=0;b<2;b++){let Y=z.phase.materialize([[j,b]]);ck(Boolean(Y)===support.has(b?z.phase.A[j]:z.phase.B[z.phase.matched[j]]),"phase pin feasibility");T.pinChecks=(T.pinChecks??0)+1}let aug=z.phase.extend(2),maxGain=0;for(let mask=0;mask<2**U.length;mask++){let rows=new Set(),k=0,ok=true;for(let j=0;j<U.length;j++)if(mask>>j&1){k++;for(let r of C[U[j]]){if(rows.has(r))ok=false;rows.add(r)}}if(!ok||k!==best)continue;let E=C.map((_,i)=>i).filter(i=>!U.includes(i)&&C[i].every(r=>!rows.has(r)));if(E.length)maxGain=Math.max(maxGain,1);for(let i of E)for(let j of E)if(i<j&&C[i].every(r=>!C[j].includes(r)))maxGain=2}ck(aug.gain===maxGain&&(!aug.X||aug.X.length===best+maxGain),"whole phase augmentation oracle");T.extensionChecks=(T.extensionChecks??0)+1;T.extensionHits=(T.extensionHits??0)+Number(maxGain>0);T.phaseChecks=(T.phaseChecks??0)+4;T.strict+=Number(best>Math.max(L.length,R.length));T.sources++;T.joins+=2
 }return T
}

// Demand and supply propagate in opposite directions on the union
// of original support banks. Exact search only within this carrier;
// shared original columns never duplicated. Refusal scoped to union.
function bankCover(S,parents,cap=100000,externalPay=()=>{},opt={}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},nodes=0,branches=0,forced=0;
 const {n,C}=S, result=(status,extra={})=>({status,work,nodes,branches,forced,...extra});
 try{
  let count=new Int32Array(C.length),ids=[],post=Array.from({length:n},()=>[]);pay(C.length+n);
  for(let X of parents)for(let i of X){pay();if(!count[i])ids.push(i);count[i]++}
  for(let i of ids)for(let r of C[i]){pay();post[r].push(i)}
  let live=new Uint8Array(n).fill(1),active=new Uint8Array(C.length),deg=Int32Array.from(post,p=>p.length),trail=[],chosen=[],remaining=n,buckets=Array.from({length:Math.max(0,...post.map(p=>p.length))+1},()=>new Set());for(let r=0;r<n;r++){pay();buckets[deg[r]].add(r)}
  for(let i of ids){pay();active[i]=1}
  for(let r=0;r<n;r++){pay();if(!deg[r])return result("REFUSED",{reason:"unpaid support"})}
  function choose(i){pay();if(!active[i])return false;chosen.push(i);
   for(let r of C[i]){pay();ck(live[r],"selected row");buckets[deg[r]].delete(r);live[r]=0;remaining--;trail.push(-r-1)}
   for(let r of C[i])for(let j of post[r]){pay();if(!active[j])continue;active[j]=0;trail.push(j);for(let q of C[j]){pay();if(live[q])buckets[deg[q]].delete(q);deg[q]--;if(live[q])buckets[deg[q]].add(q)}}
   return true
  }
  function undo(t,c){while(trail.length>t){let j=trail.pop();pay();if(j<0){let r=-j-1;live[r]=1;remaining++;buckets[deg[r]].add(r)}else{active[j]=1;for(let q of C[j]){pay();if(live[q])buckets[deg[q]].delete(q);deg[q]++;if(live[q])buckets[deg[q]].add(q)}}}chosen.length=c}
  function dfs(){nodes++;pay();let t=trail.length,c=chosen.length;
   let row=-1;
   for(;;){
    if(!remaining)return chosen.slice();
    row=-1;let d=0;for(;d<buckets.length;d++){pay();if(buckets[d].size){row=buckets[d].values().next().value;break}}ck(row>=0,"degree bucket");
    if(!d){undo(t,c);return null}
    if(d!==1)break;
    let i=post[row].find(j=>{pay();return active[j]});ck(i!==undefined,"unit support");forced++;choose(i)
   }
   let options=post[row].filter(i=>{pay();return active[i]});options.sort((a,b)=>{pay();return count[b]-count[a]||a-b});
   let mid=trail.length,cm=chosen.length;
   for(let i of options){branches++;choose(i);let z=dfs();if(z)return z;undo(mid,cm)}
   undo(t,c);return null
  }
  let z=dfs();if(z){replay(S,z,pay);ck(z.length*3===n,"bank original full");return result("WITNESS",{chosen:z,support:ids.length})}return result("REFUSED",{support:ids.length})
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function bankCampaign(){
 let seed=369713,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,witness:0,refused:0,caps:0};
 for(let t=0;t<600;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=source(n,C);
  let P=Array.from({length:1+rnd(5)},()=>{let U=new Set(),X=[];for(let i=0;i<m;i++)if(rnd(2)&&C[i].every(r=>!U.has(r))){X.push(i);for(let r of C[i])U.add(r)}return X}),U=[...new Set(P.flat())],hit=false;
  for(let a=0;a<2**U.length;a++){T.subsets++;let v=new Set(),ok=true;for(let j=0;j<U.length;j++)if(a>>j&1)for(let r of C[U[j]]){if(v.has(r))ok=false;v.add(r)}if(ok&&v.size===n)hit=true}
  let z=bankCover(S,P,1e6);ck((z.status==="WITNESS")===hit&&z.status!=="UNKNOWN","bank exact");T.witness+=Number(hit);T.refused+=Number(!hit);T.sources++;
  if(z.work>0){ck(bankCover(S,P,z.work-1).status==="UNKNOWN","bank cap");T.caps++}
 }return T
}


// Dual to the existing positive exterior assumption core. Assume
// omitted original columns false; propagate both ways through original
// exact-one rows. Explanation K means every full source witness uses
// at least one original column in K. No source witness => possibly K=0.
function omittedCore(S,support,pay=()=>{},opt={}){
 let {n,C,post}=S,m=C.length,W=1+Math.ceil(m/32),v=new Int8Array(m).fill(-1),why=Array(m).fill(0n),deg=Int32Array.from(post,p=>p.length),selected=new Int32Array(n).fill(-1),lost=Array(n).fill(0n),queue=[],at=0,conflict=null;pay(m+n);
 function force(i,b,h){pay(W);if(v[i]>=0){if(v[i]!==b)conflict=why[i]|h;return}v[i]=b;why[i]=h;
  for(let r of C[i]){pay(W);if(b){if(selected[r]>=0){conflict=why[selected[r]]|h;return}selected[r]=i}else{deg[r]--;lost[r]|=h}queue.push(r)}
 }
 for(let i=0;i<m;i++){pay();if(!support.has(i))force(i,0,1n<<BigInt(i))}
 for(let i of opt.pins??[]){pay();ck(support.has(i),'original pinned support');force(i,1,0n);if(conflict!==null)return {status:'CORE',mask:conflict}}
 for(let r=0;r<n;r++){pay();queue.push(r)}
 while(at<queue.length){let r=queue[at++];pay();if(selected[r]>=0){let i=selected[r];for(let j of post[r]){pay();if(j!==i)force(j,0,why[i]);if(conflict!==null)return {status:"CORE",mask:conflict}}}
  else if(deg[r]===0)return {status:"CORE",mask:lost[r]};
  else if(deg[r]===1){let j=post[r].find(i=>{pay();return v[i]!==0});ck(j!==undefined,"dual unit");force(j,1,lost[r]);if(conflict!==null)return {status:"CORE",mask:conflict}}
 }
 let chosen=[];for(let i=0;i<m;i++){pay();if(v[i]===1)chosen.push(i)}
 if(chosen.length*3===n){replay(S,chosen,pay);return {status:"WITNESS",chosen}}
 if(opt.branch){let row=-1,best=Infinity;for(let r=0;r<n;r++){pay();if(selected[r]<0&&deg[r]<best){best=deg[r];row=r}}ck(row>=0&&best>=2,"open original requirement");let choices=post[row].filter(i=>{pay();return v[i]!==0});ck(choices.length===best,"live branch cover");return {status:"OPEN",row,choices,lost:lost[row]}}
 return {status:"OPEN"}
}
function omittedBranchCore(S,support,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),nodes=0,leaves=0,joins=0,peak=0,pins=[],W=1+Math.ceil(S.C.length/32),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},out=(status,e={})=>({status,work,nodes,leaves,joins,peak,...e});
 try{
  function go(){pay(W);nodes++;peak=Math.max(peak,pins.length);if(nodes>(opt.nodes??65536))throw stop;
   let z=omittedCore(S,support,pay,{pins,branch:true});if(z.status==="WITNESS")return z;
   if(z.status==="CORE"){leaves++;return z}
   // The lost mask proves that, absent those omitted original columns,
   // any full continuation must select one of the live row alternatives.
   let mask=z.lost;for(let i of z.choices){pay(W);pins.push(i);let v=go();pins.pop();if(v.status==="WITNESS")return v;mask|=v.mask;joins++}
   return {status:"CORE",mask}
  }
  let z=go();if(z.status==="WITNESS")return out("WITNESS",{chosen:z.chosen});for(let i of support){pay(W);ck(!(z.mask>>BigInt(i)&1n),"omitted proof source disjoint")}return out("CORE",{mask:z.mask});
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}
function branchCoreCampaign(){
 let seed=369908,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,cores:0,empty:0,witnesses:0,joins:0,branchProofs:0,caps:0};
 for(let t=0;t<500;t++){let n=3*(1+rnd(4)),m=1+rnd(13),C=Array.from({length:m},()=>{let a=new Set();while(a.size<3)a.add(rnd(n));return [...a]}),S=source(n,C),support=new Set(C.map((_,i)=>i).filter(()=>rnd(3)!==0)),z=omittedBranchCore(S,support,1e7),H=[],bank=false;
  for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true,inside=true;for(let j=0;j<m;j++)if(a>>j&1){if(!support.has(j))inside=false;for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}}if(ok&&rows.size===n){H.push(BigInt(a));if(inside)bank=true}}
  ck(z.status!=="UNKNOWN"&&(z.status==="WITNESS")===bank,"branch omitted bank exact");if(z.status==="CORE"){ck(H.every(x=>Boolean(x&z.mask)),"branch original omitted implication");T.cores++;T.empty+=Number(z.mask===0n);T.branchProofs+=Number(z.joins>0)}else{ck(z.chosen.every(i=>support.has(i)),"original bank witness");T.witnesses++}
  ck(omittedBranchCore(S,support,z.work-1).status==="UNKNOWN","branch omitted cap");T.caps++;T.joins+=z.joins;T.sources++
 }
 return T;
}
function coreBankContinuation(S,parents,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},support=new Set(),history=[],rounds=0;
 let out=(status,e={})=>({status,work,rounds,bank:[...support],history,...e});
 try{for(let a of parents){replay(S,a,pay);for(let i of a){pay();support.add(i)}}
  while(rounds<(opt.rounds??64)){rounds++;let z=omittedBranchCore(S,support,Math.min(opt.probeCap??cap,cap-work),{nodes:opt.nodes??65536},pay);let h={status:z.status,work:z.work,nodes:z.nodes,joins:z.joins,bank:support.size};history.push(h);
   if(z.status==="WITNESS"){replay(S,z.chosen,pay);return out("WITNESS",{chosen:z.chosen})}
   if(z.status==="UNKNOWN")return out("UNKNOWN");if(!z.mask){h.core=[];return out("EMPTY")}
   let ids=[];for(let b=z.mask;b;){pay();let k=b&-b;b^=k;let i=k.toString(2).length-1;ck(!support.has(i),"new original core column");ids.push(i)}
   h.core=ids;let old=support.size;for(let i of ids.slice(0,opt.coreWidth??ids.length)){pay();support.add(i)}h.added=support.size-old;
   if(!h.added)return out("UNKNOWN");
  }return out("UNKNOWN");
 }catch(e){if(e===stop)return out("UNKNOWN");throw e}
}
function omittedCampaign(){
 let seed=369813,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,subsets:0,cores:0,empty:0,witnesses:0,open:0};
 for(let t=0;t<600;t++){let n=3*(1+rnd(3)),m=1+rnd(12),C=Array.from({length:m},()=>{let s=new Set();while(s.size<3)s.add(rnd(n));return [...s]}),S=source(n,C),support=new Set(C.map((_,i)=>i).filter(()=>rnd(2))),z=omittedCore(S,support),H=[];
  for(let a=0;a<2**m;a++){T.subsets++;let rows=new Set(),ok=true;for(let j=0;j<m;j++)if(a>>j&1)for(let r of C[j]){if(rows.has(r))ok=false;rows.add(r)}if(ok&&rows.size===n)H.push(BigInt(a))}
  if(z.status==="CORE"){ck(![...support].some(i=>Boolean(z.mask>>BigInt(i)&1n))&&H.every(x=>Boolean(x&z.mask)),"dual original core");T.cores++;T.empty+=Number(z.mask===0n)}
  else if(z.status==="WITNESS"){ck(z.chosen.every(i=>support.has(i))&&H.includes(z.chosen.reduce((a,i)=>a|1n<<BigInt(i),0n)),"dual original witness");T.witnesses++}else T.open++;
  T.sources++
 }return T
}

// Population of internally valid partial sections. A mutation is a
// proposal, not an admitted global witness. Every merge has an exact
// two-sided matching certificate, and every full exit is replayed.
function acquire(n,C,cap=2000000,opt={},externalPay=()=>{}){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;externalPay(v);work+=v},seed=opt.seed??369,rnd=n=>{pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let best=[],merges=0,strict=0,steps=0,initial=null,pool=[],seen=new Set(),lastBest=0,bankCalls=0,bankRefused=0,bankUnknown=0,phasePulls=0,phaseExtensions=0,phaseGain=0,pantsCalls=0,pantsHits=0,pantsLossy=0,pantsWork=0,affineCalls=0,affineHits=0,affineWork=0,affineLifts=0,affineComplete=0,affineMissing=0,directedCalls=0,directedHits=0,directedWork=0,directedNodes=0,directedPeak=0,directedZero=0,meetHistory=[],affineBankCalls=0,affineBankHits=0,affineBankRefused=0,affineBankWork=0,affineBankFree=0,compactCalls=0,compactHits=0,compactWork=0,compactExtra=0,compactRefused=0,cubeCalls=0,cubeHits=0,cubeWork=0,cubeNodes=0,cubePhase=0,cubeAffineRank=0,cubeAffineFree=0,cubeAffineRefused=0,cubeRankAdded=0,meetCalls=0,meetPairExits=0,meetPhases=0,archive=new Set(),allSupport=new Set(),corePulls=0,coreColumns=0,pairMoves=0;
 const result=(status,extra={})=>({status,work,best:best.length,...(opt.returnPaths?{partial:best.slice(),poolPaths:pool.map(x=>x.slice())}:{}),initial,merges,strict,steps,pool:pool.length,phasePulls,phaseExtensions,phaseGain,pantsCalls,pantsHits,pantsLossy,pantsWork,affineCalls,affineHits,affineWork,affineLifts,affineComplete,affineMissing,directedCalls,directedHits,directedWork,directedNodes,directedPeak,directedZero,meetReceipts:meetHistory.length,...(meetHistory.length?{meetHistory}:{}),affineBankCalls,affineBankHits,affineBankRefused,affineBankWork,affineBankFree,compactCalls,compactHits,compactWork,compactExtra,compactRefused,cubeCalls,cubeHits,cubeWork,cubeNodes,cubePhase,cubeAffineRank,cubeAffineFree,cubeAffineRefused,cubeRankAdded,meetCalls,meetPairExits,meetPhases,archive:archive.size,allSupport:allSupport.size,corePulls,coreColumns,pairMoves,bankCalls,bankRefused,bankUnknown,...extra});
 try{
  ck(n%3===0,"uniform source");let S=source(n,C,pay),{post}=S,k=n/3,owner=new Int32Array(n).fill(-1),selected=[],pos=new Int32Array(C.length).fill(-1),holes=[],hp=new Int32Array(n).fill(-1);
  function hole(r,b){let j=hp[r];if(b&&j<0){hp[r]=holes.length;holes.push(r)}else if(!b&&j>=0){let q=holes.pop();if(j<holes.length){holes[j]=q;hp[q]=j}hp[r]=-1}}
  function add(i){pay();ck(pos[i]<0,"add");pos[i]=selected.length;selected.push(i);for(let r of C[i]){pay();ck(owner[r]<0,"add overlap");owner[r]=i;hole(r,false)}}
  function remove(i){pay();let j=pos[i];ck(j>=0,"remove");let q=selected.pop();if(j<selected.length){selected[j]=q;pos[q]=j}pos[i]=-1;for(let r of C[i]){pay();owner[r]=-1;hole(r,true)}}
  function reset(X){pay(n+C.length);owner.fill(-1);pos.fill(-1);hp.fill(-1);selected=[];holes=[];for(let r=0;r<n;r++)hole(r,true);for(let i of X)add(i)}
  function blockers(i){let s=new Set();for(let r of C[i]){pay();if(owner[r]>=0)s.add(owner[r])}return s}
  function fill(rows){let q=rows.slice(),at=0;while(at<q.length){let r=q[at++];pay();if(owner[r]>=0)continue;let eligible=[];for(let i of post[r]){pay();if(!blockers(i).size)eligible.push(i)}if(eligible.length)add(eligible[rnd(eligible.length)])}}
  function retain(X){if(opt.retainAll)for(let i of X){pay();allSupport.add(i)}if(X.length>best.length){best=X.slice();pay(X.length);lastBest=steps}let key=X.slice().sort((a,b)=>{pay();return a-b}).join(",");pay(X.length);if(seen.has(key))return;seen.add(key);pool.push(X.slice());if(pool.length>(opt.pool??12)){let j=0;for(let i=1;i<pool.length;i++){pay();if(pool[i].length<pool[j].length)j=i}pool.splice(j,1)}if(seen.size>512)seen=new Set(pool.map(x=>x.slice().sort((a,b)=>a-b).join(",")))}
  reset([]);let order=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}fill(order);initial=selected.length;retain(selected);
  let weights=new Int32Array(n).fill(1),tabu=new Int32Array(C.length);
  while(best.length<k){
   steps++;
   if(!holes.length){retain(selected);break}
   let r=holes[rnd(holes.length)],options=[],score=-Infinity;
   for(let i of post[r]){
    pay();let B=blockers(i),s=0;for(let q of C[i]){pay();if(owner[q]<0)s+=weights[q]}
    for(let j of B)for(let q of C[j]){pay();if(!C[i].includes(q))s-=weights[q]}
    s-=3*(B.size-1);if(tabu[i]>steps)s-=5;
    if(s>score){score=s;options=[{i,B}]}else if(s===score)options.push({i,B})
   }
   if(!options.length)break;
   let move=options[rnd(options.length)],dirty=[],next=[move.i],B=move.B;
   if(opt.pair&&steps%(opt.pairPeriod??8)===0){
    let candidate=new Set(),bestScore=score,bestPair=null;
    // Every proposed second column either pays an outstanding hole
    // or touches one of the first column's actual blockers.
    for(let q of holes)for(let j of post[q]){pay();candidate.add(j)}
    for(let h of B)for(let q of C[h])for(let j of post[q]){pay();candidate.add(j)}
    for(let j of candidate){pay();if(pos[j]>=0||j===move.i||C[j].some(q=>C[move.i].includes(q)))continue;
     let K=new Set(B);for(let h of blockers(j)){pay();K.add(h)}
     if(K.size>3)continue;let cover=new Set(C[move.i].concat(C[j])),s=0;
     for(let q of cover){pay();if(owner[q]<0)s+=weights[q]}
     for(let h of K)for(let q of C[h]){pay();if(!cover.has(q))s-=weights[q]}
     s-=3*(K.size-2);if(tabu[j]>steps)s-=5;if(tabu[move.i]>steps)s-=5;
     if(s>bestScore){bestScore=s;bestPair={j,K}}
    }
    if(bestPair){B=bestPair.K;next.push(bestPair.j);pairMoves++}
   }
   for(let j of B){remove(j);tabu[j]=steps+4+rnd(8);dirty.push(...C[j])}for(let i of next)add(i);dirty.push(...holes);fill(dirty);
   if(selected.length>best.length)retain(selected);
   if(steps%17===0){for(let r of holes){pay();weights[r]++}if(steps%170===0)for(let r=0;r<n;r++){pay();weights[r]=Math.max(1,Math.floor(weights[r]*0.8))}}
   if(steps% (opt.period??32)===0){
    let X=selected.slice();pay(X.length);
    if(pool.length){let R=pool[rnd(pool.length)],z=join(S,X,R,pay,opt.phase!==false);merges++;if(z.X.length>Math.max(X.length,R.length))strict++;
     retain(X);retain(z.X);if(z.phase){for(let i of z.phase.support){pay();archive.add(i)}let y=z.phase.materialize([],rnd);phasePulls++;if(opt.extend&&steps%(opt.extendPeriod??128)===0&&z.X.length>=k-5){let v=z.phase.extend(2);phaseExtensions++;if(v.X){phaseGain+=v.gain;y=v.X}}if(opt.pants&&steps%(opt.pantsPeriod??128)===0&&y.length<k&&y.length>=k-5){
      let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),q=W.pull(S,X,R,Math.min(opt.pantsCap??30000,cap-work),{maxExtra:2},pay);pantsCalls++;pantsWork+=q.work;if(q.status==="POINT"&&q.chosen.length>y.length){pantsHits++;pantsLossy+=q.lossy;meetHistory.push(q.receipt);y=q.chosen}}
     if(opt.affineMeet&&steps%(opt.affinePeriod??256)===0&&y.length<k&&y.length>=k-(opt.affineDistance??4)){
      let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),v=W.affinePull(S,X,R,Math.min(opt.affineCap??200000,cap-work),{maxExtra:opt.affineExtra??4},pay);affineCalls++;affineWork+=v.work;affineLifts+=v.queries;affineMissing+=v.missing;if(v.status!=="UNKNOWN")affineComplete++;
      if(v.status==="WITNESS"){affineHits++;best=v.chosen;return result("WITNESS",{chosen:best,route:"affine-meet",receipt:v.receipt})}}
     if(opt.directedMeet&&steps%(opt.directedPeriod??256)===0&&y.length<k&&y.length>=k-(opt.directedDistance??4)){
      let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),v=W.directedMeet(S,X,R,Math.min(opt.directedCap??150000,cap-work),{maxExtra:opt.directedExtra??10,deepen:opt.directedDeepen!==false},pay);directedCalls++;directedWork+=v.work;directedNodes+=v.nodes;directedPeak=Math.max(directedPeak,v.peak);directedZero+=v.zeroRefusals;if(v.status==="WITNESS"){directedHits++;best=v.chosen;return result("WITNESS",{chosen:best,route:"directed-meet",receipt:v.receipt})}}
     retain(y);reset(y)}else reset(z.X);
     // Alternate dual root orientation periodically, retaining either
     // optimum section to keep diversity rather than pinning exterior.
     if(steps%128===0&&(!(opt.extend||opt.pants)||selected.length<=z.X.length)){let y=join(S,R,X,pay);merges++;retain(y.X);reset(y.X)}
    }
    if(opt.bank!==false&&steps% (opt.bankPeriod??128)===0&&pool.length>=3){
     bankCalls++;let p=[best,...pool,selected.slice()];if(opt.phase!==false&&steps%256===0)p.push([...archive]);if(opt.retainAll&&steps%256===0)p.push([...allSupport]);
     if(opt.dualCore&&steps%256===0){
      let support=new Set(p.flat());pay(support.size);let sub=0;
      for(let j=0;j<(opt.coreRounds??2);j++){let y=omittedCore(S,support,pay);if(y.status==="WITNESS"){best=y.chosen;return result("WITNESS",{chosen:best,route:"dual-core"})}if(y.status!=="CORE"||!y.mask)break;
       corePulls++;let choices=[];for(let i=0;i<C.length;i++){pay();if(y.mask>>BigInt(i)&1n)choices.push(i)}
       choices.sort((a,b)=>{pay();let sa=C[a].reduce((s,r)=>s+Number(owner[r]<0),0),sb=C[b].reduce((s,r)=>s+Number(owner[r]<0),0);return sb-sa||a-b});
       for(let i of choices.slice(0,opt.coreWidth??4)){pay();support.add(i);archive.add(i);coreColumns++}
      }p.push([...support])
     }
     let z;
     if(opt.cubeBank){let W=require("./check_pnp_cube_face_join_20261214.js"),parents=p;
      if(opt.cubeParents){let A=best,seen=new Set(A),used=new Set(),P=[A],covered=new Set(A.flatMap(i=>C[i]));for(let j=1;j<opt.cubeParents;j++){let q=null,s=-1;for(let X of pool){if(used.has(X))continue;let v=0;for(let i of X){pay();if(!seen.has(i)){v++;for(let r of C[i]){pay();if(!covered.has(r))v+=5}}}if(v>s){q=X;s=v}}if(!q||s<=0)break;used.add(q);P.push(q);for(let i of q){pay();seen.add(i);for(let r of C[i]){pay();covered.add(r)}}}parents=P}
      let v=opt.cubeRank?W.rankBank(S,parents,Math.min(opt.cubeCap??120000,cap-work),{rounds:opt.cubeRankRounds??1,guardCap:opt.cubeGuardCap??60000},pay):opt.cubeAffine?W.affineCover(S,parents,Math.min(opt.cubeCap??120000,cap-work),{},pay):W.cover(S,parents,Math.min(opt.cubeCap??120000,cap-work),{pressure:opt.cubePressure!==false},pay);cubeCalls++;cubeWork+=v.work;cubeNodes+=v.nodes??0;cubePhase+=v.phase??0;cubeAffineRank=Math.max(cubeAffineRank,v.rank??0);cubeAffineFree=Math.max(cubeAffineFree,v.free??0);cubeAffineRefused+=Number(v.status==='REFUSED');cubeRankAdded+=v.added??0;if(v.status==="WITNESS"){let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),receipt=W.destinationReceipt(S,parents[0]??[],parents[1]??[],v.chosen,pay);cubeHits++;best=v.chosen;return result("WITNESS",{chosen:best,receipt,route:opt.cubeRank?"cube-rank":opt.cubeAffine?"cube-affine":"cube-face",...(v.phaseAddress?{phaseAddress:v.phaseAddress,basis:v.basis}:{})})}if(!opt.cubeParents)z=v;
     }
     if(opt.compactMeet){let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),A=best,R=null,score=-Infinity,as=new Set(A);
      for(let q of pool){pay(q.length);let n=q.length-q.filter(i=>as.has(i)).length,s=2*q.length+n;if(s>score){score=s;R=q}}
      R=R??selected;let U=new Set(A.concat(R)),D=new Set(),rowSupport=new Uint8Array(n);pay(n+U.size);for(let i of U)for(let r of C[i]){pay();rowSupport[r]=1}
      let used=new Set();for(let j=0;j<(opt.compactParents??2);j++){let bestQ=null,bs=-Infinity;for(let q of pool){if(used.has(q))continue;let s=0;for(let i of q){pay();if(U.has(i)||D.has(i))continue;s++;for(let r of C[i]){pay();if(!rowSupport[r])s+=5}}if(s>bs){bs=s;bestQ=q}}if(!bestQ||bs<=0)break;used.add(bestQ);for(let i of bestQ){pay();if(!U.has(i)){D.add(i);for(let r of C[i]){pay();rowSupport[r]=1}}}}
      let v=W.affineBank(S,A,R,[...D],Math.min(opt.compactCap??150000,cap-work),{maxFree:opt.compactFree??12,maxOutside:opt.compactOutside??2,propagate:opt.meetPropagate===true,cubeLift:opt.compactCube===true},pay);compactCalls++;compactWork+=v.work;compactExtra+=v.extraQueries;compactRefused+=Number(v.status==="REFUSED");if(v.status==="WITNESS"){compactHits++;best=v.chosen;return result("WITNESS",{chosen:best,route:"compact-meet",receipt:v.receipt})}
     }
     if(opt.affineBank){let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),A=best,R=null,score=-Infinity,as=new Set(A);for(let q of pool){pay(q.length);let n=q.length-q.filter(i=>as.has(i)).length,s=2*q.length+n;if(s>score){score=s;R=q}}
      let third=[...new Set(p.flat())];pay(third.length);
      let v=W.affineBank(S,A,R??selected,third,Math.min(opt.affineBankCap??30000,cap-work),{maxFree:opt.affineBankFree??14,propagate:opt.meetPropagate===true},pay);affineBankCalls++;affineBankWork+=v.work;affineBankFree=Math.max(affineBankFree,v.free);
      if(v.status==="WITNESS"){affineBankHits++;best=v.chosen;return result("WITNESS",{chosen:best,route:"affine-bank",receipt:v.receipt})}
      if(v.status==="REFUSED"){affineBankRefused++;z=v}
     }
     if(!z&&opt.meetBank){let W=require("./check_pnp_trialectic_pants_meet_20261214.js"),A=best,R=null,score=-Infinity,as=new Set(A);for(let q of pool){pay(q.length);let n=q.length-q.filter(i=>as.has(i)).length,s=2*q.length+n;if(s>score){score=s;R=q}}let third=[...new Set(p.flat())];pay(third.length);
      z=W.bankMeet(S,A,R??selected,third,Math.min(opt.bankCap??25000,cap-work),{},pay);meetCalls++;meetPairExits+=z.pairExits;meetPhases+=z.phaseBranches}
     else if(!z)z=bankCover(S,p,Math.min(opt.bankCap??25000,cap-work),pay);
     if(z.status==="WITNESS"){best=z.chosen;return result("WITNESS",{chosen:best,route:opt.meetBank?"pants-bank":"bank",...(z.receipt?{receipt:z.receipt}:{})})}
     if(z.status==="REFUSED")bankRefused++;else bankUnknown++;
    }
    if(steps-lastBest>256&&steps%128===0){let X=pool[rnd(pool.length)]??best;reset(X);for(let j=0;j<3&&selected.length;j++)remove(selected[rnd(selected.length)]);fill(holes.slice());}
   }
  }
  if(best.length===k){replay(S,best,pay);return result("WITNESS",{chosen:best})}
  return result("UNKNOWN")
 }catch(e){if(e===stop)return result("UNKNOWN");throw e}
}
function wideCampaign(opt={},cap=2000000,receiver=acquire,audit=null){
 let seed=3102084036,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},results=[];
 for(let n of [24,48,96,192])for(let d of [6,9])for(let t=0;t<4;t++){let C=[],keys=new Set,blocks=[];for(let phase=0;phase<d;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}ck(block,"regular generator");if(audit)blocks.push(block);for(let s of block){keys.add(s.join(","));C.push(s)}}for(let i=C.length-1;i>0;i--){let j=rnd(i+1);[C[i],C[j]]=[C[j],C[i]]}
 // Diagnostic callback only: generator identities never reach receiver.
 if(audit){let ids=new Map(C.map((c,i)=>[c,i]));audit(n,d,t,C.map(c=>c.slice()),blocks.map(b=>b.map(c=>ids.get(c))))}
 let z=receiver(n,C,cap,{seed:369+t,...opt});results.push({n,d,t,...z})
 }return results
}
function generatorReverseAudit(sources,edges,pairs){
 let result=[];
 wideCampaign({},0,()=>({}),(n,d,t,C,plants)=>{
  if(n!==192||d!==9||t>1)return;
  let seed=369+t,x=sources.find(x=>x.seed===seed),e=edges.find(x=>x.seed===seed),p=pairs.find(x=>x.seed===seed);
  ck(JSON.stringify(C)===JSON.stringify(x.C),"same original generated source");
  let S=source(n,C),X=e.chosen,ox=replay(S,X),U=new Set(p.L.concat(p.R)),Xset=new Set(X);
  ck(X.length===n/3-1,"actual one-column deficit");
  let rows=plants.map((Y,phase)=>{
   let oy=replay(S,Y);ck(Y.length===n/3&&oy.every(i=>i>=0),"generator endpoint replay");
   let Yset=new Set(Y),removed=X.filter(i=>!Yset.has(i)),introduced=Y.filter(i=>!Xset.has(i)),adj=new Map([...removed,...introduced].map(i=>[i,[]]));
   for(let r=0;r<n;r++){let a=ox[r],b=oy[r];if(a>=0&&a!==b){adj.get(a).push(b);adj.get(b).push(a)}}
   let seen=new Set,components=[];
   for(let i of adj.keys()){if(seen.has(i))continue;let Q=[i];seen.add(i);for(let k=0;k<Q.length;k++)for(let z of adj.get(Q[k]))if(!seen.has(z)){seen.add(z);Q.push(z)}
    let A=Q.filter(i=>Xset.has(i)),B=Q.filter(i=>Yset.has(i)),paid=[...new Set(B.flatMap(i=>C[i]))].filter(r=>ox[r]<0),gain=B.length-A.length;
    ck(gain>=0&&3*gain===paid.length,"original signed endpoint component");components.push({removed:A,introduced:B,paid,gain})
   }
   let positive=components.filter(c=>c.gain>0);ck(positive.length===1&&positive[0].gain===1&&positive[0].paid.length===3,"one positive rooted component");
   let trade=new Set(positive[0].removed),Z=X.filter(i=>!trade.has(i)).concat(positive[0].introduced),oz=replay(S,Z);
   ck(Z.length===n/3&&oz.every(i=>i>=0),"positive component alone closes original packing");
   return {phase,shared:X.length-removed.length,exterior:Y.filter(i=>!U.has(i)).length,positiveRemoved:positive[0].removed.length,positiveIntroduced:positive[0].introduced.length,neutralComponents:components.length-1,trade:positive[0],endpoint:Z,plant:Y}
  });
  rows.sort((a,b)=>a.positiveIntroduced-b.positiveIntroduced||a.exterior-b.exterior);
  result.push({seed,originSize:U.size,forward:X,holes:Array.from(ox).flatMap((v,r)=>v<0?[r]:[]),donors:rows})
 });
 return result
}

module.exports={generatorReverseAudit,omittedBranchCore,branchCoreCampaign,coreBankContinuation,source,replay,join,campaign,acquire,wideCampaign,bankCover,bankCampaign,omittedCore,omittedCampaign};
if(require.main===module)console.log(JSON.stringify({small:campaign(),bank:bankCampaign(),omitted:omittedCampaign(),branchCore:branchCoreCampaign(),wide:wideCampaign()}));
