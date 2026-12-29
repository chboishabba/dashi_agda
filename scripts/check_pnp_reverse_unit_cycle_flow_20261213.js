// Original residual-directed acquisition of arbitrarily many unit cycles.
// Donors: BIDI cycle constituents 4c83e2ef, defectExchange and LILA direct owner.
// Classical directed reachability / integral unit flow; no general SAT claim.
"use strict";
const D=require("./check_pnp_joint_matching_dual_20261212.js");
const B=require("./check_pnp_bidi_cycle_constituents_20261213.js");
const ck=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i);
// For a fixed pairwise owner-disjoint unit-transfer bank, this is complete
// for existence of a strict debt decrease among arbitrary subsets.
function reversePath(counts,bank,pay){
 const k=counts.length,rev=Array.from({length:k},()=>[]),next=new Map(),Q=[];pay(k);
 for(let i=0;i<bank.length;i++){pay();const a=bank[i];ck(a.from!==a.to,"unit");rev[a.to].push(i)}
 for(let c=0;c<k;c++){pay();if(!counts[c]){Q.push(c);next.set(c,null)}}
 let start=-1;
 for(let h=0;h<Q.length;h++){
  const c=Q[h];pay();if(counts[c]>1){start=c;break}
  for(const i of rev[c]){pay();const a=bank[i];if(next.has(a.from))continue;next.set(a.from,i);Q.push(a.from)}
 }
 if(start<0)return null;
 let path=[];for(let c=start;next.get(c)!==null;){pay();let i=next.get(c);path.push(i);c=bank[i].to}
 return path;
}
function acquire(k,T,A,p,q,initial,pay){
 const r=3-p-q,M=Array(k).fill(-1),owner=Array(k).fill(-1),counts=Array(k).fill(0),adj=Array.from({length:k},()=>[]),active=new Set(A);pay(4*k+A.length);
 for(const j of initial){pay();let t=T[j];ck(active.has(j)&&M[t[p]]<0&&owner[t[q]]<0,"initial");M[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 ck(!M.includes(-1)&&!owner.includes(-1),"pair");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 const H=()=>{pay(k);return counts.reduce((s,c)=>s+Math.max(0,c-1),0)};
 let debt=H(),initialDebt=debt,moves=0,maxConstituents=0,cycles=0,units=0,nonunit=0,first=null;
 while(debt){
  // Deterministic nonmatching owner graph. Its cycles are disjoint by
  // construction. No source-wide unit assumption is made.
  let single=Array(k).fill(-1),done=new Uint8Array(k),bank=[];pay(2*k);
  for(let a=0;a<k;a++){let n=0,j0=-1;for(const j of adj[a]){pay();if(j!==M[a]){n++;j0=j}}if(n===1)single[a]=j0}
  for(let a=0;a<k;a++){pay();if(done[a]||single[a]<0)continue;let stack=[],at=new Map(),v=a;
   while(single[v]>=0&&!done[v]&&!at.has(v)){pay();at.set(v,stack.length);stack.push(v);v=owner[T[single[v]][q]]}
   if(at.has(v)){let cyc=stack.slice(at.get(v)),path=[],delta=new Map();cycles++;
    for(const x of cyc){pay(5);let j=single[x],old=T[M[x]][r],c=T[j][r];path.push(j);delta.set(old,(delta.get(old)||0)-1);delta.set(c,(delta.get(c)||0)+1)}
    let d=[];for(const [c,n] of delta){pay();if(n)d.push([c,n])}
    if(d.length===2&&d.every(x=>Math.abs(x[1])===1)){let from=d.find(x=>x[1]<0)[0],to=d.find(x=>x[1]>0)[0];bank.push({from,to,path});units++}
    else if(d.length)nonunit++;
   }
   for(const x of stack){pay();done[x]=1}
  }
  let route=reversePath(counts,bank,pay);if(!route)break;
  let selected=route.flatMap(i=>bank[i].path),left=new Set(),old=new Set(),right=new Set();pay(selected.length+route.length);
  for(const j of selected){pay();let t=T[j];ck(active.has(j)&&!left.has(t[p]),"owner conflict");left.add(t[p]);old.add(T[M[t[p]]][q]);right.add(t[q])}
  ck(right.size===left.size&&[...right].every(x=>old.has(x)),"pair closure");pay(left.size);
  if(!first)first={counts:counts.slice(),route:route.map(i=>({from:bank[i].from,to:bank[i].to,length:bank[i].path.length}))};
  for(const j of selected){pay();counts[T[M[T[j][p]]][r]]--}
  for(const j of selected){pay();let t=T[j];M[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
  let next=H();ck(next===debt-1&&counts.every(c=>c>=0),"unit path gain");debt=next;moves++;maxConstituents=Math.max(maxConstituents,route.length);
 }
 let replay=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);
 for(const j of M)for(let i=0;i<3;i++){pay();replay[i][T[j][i]]++}
 ck(replay[p].every(c=>c===1)&&replay[q].every(c=>c===1)&&replay[r].every((c,i)=>c===counts[i]),"replay");
 return {chosen:M,debt,initialDebt,moves,maxConstituents,cycles,units,nonunit,first};
}
// n independent rotation cycles, each transferring one original colour.
// The original identity pairing is one defect from a complete cover.
function chain(n,m=5){
 ck(n>=2&&m>=2,"chain");let k=n*m,T=[],initial=[];
 for(let a=0;a<k;a++){
  let c=a===k-1?0:a,g=Math.floor(a/m),base=g*m,next=base+(a-base+1)%m;
  let z=a===base?(g===n-1?k-1:(g+1)*m):c;
  initial.push(T.length);T.push([a,a,c],[a,next,z]);
 }return {k,T,initial,A:T.map((_,i)=>i)}
}
function chainCampaign(){
 let out=[];for(const n of [3,4,8,16,32,64,128]){
  let {k,T,A,initial}=chain(n),work=0,oldWork=0,pairWork=0;
  let d=D.defectExchange(k,T,A,0,1,initial,(v=1)=>oldWork+=v);
  let b=B.compose(k,T,A,0,1,d.chosen,(v=1)=>pairWork+=v,{shortest:true});
  let z=acquire(k,T,A,0,1,d.chosen,(v=1)=>work+=v);
  ck(d.debt===1&&b.debt===1&&z.debt===0&&z.moves===1&&z.maxConstituents===n,"arbitrary chain");
  let stop=Symbol(),used=0,refused=false;try{acquire(k,T,A,0,1,d.chosen,(v=1)=>{if(used+v>work-1)throw stop;used+=v})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");
  out.push({n,k,work,oldWork,pairWork,constituents:z.maxConstituents,debt:z.debt})
 }return out;
}
function flowCampaign(){
 let seed=3692026,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let sources=0,subsets=0,productive=0,negative=0;
 // Reserve a distinct original token at the tail of each edge, so
 // arbitrary edge subsets are feasible on the original owner carrier.
 for(let t=0;t<1800;t++){
  let k=2+rnd(7),m=rnd(11),bank=[],c=Array(k).fill(0);
  for(let i=0;i<m;i++){let from=rnd(k),to=rnd(k-1);if(to>=from)to++;bank.push({from,to});c[from]++}
  for(let i=0;i<rnd(k+1);i++)c[rnd(k)]++;
  let H=a=>a.reduce((s,x)=>s+Math.max(0,x-1),0),d=H(c),exists=false;
  for(let s=0;s<2**m;s++){let a=c.slice();for(let i=0;i<m;i++)if(s>>i&1){a[bank[i].from]--;a[bank[i].to]++}ck(a.every(v=>v>=0),"reserved token");if(H(a)<d)exists=true;subsets++}
  let path=reversePath(c,bank,()=>{});ck(!!path===exists,"flow completeness");
  if(path){let a=c.slice();for(const i of path){a[bank[i].from]--;a[bank[i].to]++}ck(H(a)===d-1,"unit decrease");productive++}else negative++;sources++;
 }return {sources,subsets,productive,negative};
}
// A functional owner-successor cycle may have many parallel original
// edge alternatives. When every slot has a colour-neutral alternative,
// arbitrary per-slot colour choices can share one cycle activation.
// With one mandatory nonneutral slot, admit only its alternatives.
// Deterministic unit cycles with more forced slots remain supported.
// Exact optimum of a fixed independently selectable unit profile.
// Each group owns one reserved old token, one old colour, and alternative
// destinations. A reverse arc is a change of the SAME choice, not reuse
// of a consumed constituent. Unrepresented original tokens stay fixed.
function optimizeTransfers(counts,bank,pay){
 let k=counts.length,C=counts.slice(),groups=[],ids=new Map(),reserved=Array(k).fill(0);pay(2*k);
 for(let i=0;i<bank.length;i++){
  pay();let a=bank[i],key=a.id+":"+a.slot,g=ids.get(key);
  if(g===undefined){g=groups.length;ids.set(key,g);groups.push({from:a.from,choices:new Map([[a.from,-1]]),current:a.from});reserved[a.from]++}
  let G=groups[g];ck(G.from===a.from,"owner token origin");if(!G.choices.has(a.to))G.choices.set(a.to,i);
 }
 ck(reserved.every((v,c)=>v<=C[c]),"reserved original tokens");pay(k);
 let steps=0,maxPath=0,terminalCut=null;
 for(;;){
  let arcs=[],lookup=[];for(let g=0;g<groups.length;g++){let G=groups[g];for(const [to,i] of G.choices){pay();if(to!==G.current){arcs.push({from:G.current,to});lookup.push([g,i])}}}
  let route=reversePath(C,arcs,pay);
  if(!route){
   // Reachability cut from all excesses: no missing colour is reachable.
   // Tokens currently in the cut have ALL their alternatives in the cut.
   // Any assignment must therefore leave at least sum(c[S])-|S| excess,
   // which equals current debt since S contains all excess and no holes.
   let adj=Array.from({length:k},()=>[]),Q=[],seen=new Set();pay(k);
   for(const a of arcs){pay();adj[a.from].push(a.to)}
   for(let c=0;c<k;c++){pay();if(C[c]>1){seen.add(c);Q.push(c)}}
   for(let h=0;h<Q.length;h++)for(const to of adj[Q[h]]){pay();if(!seen.has(to)){seen.add(to);Q.push(to)}}
   let mass=0;for(const c of Q){pay();ck(C[c]>=1,"cut missing");mass+=C[c]}
   let H=C.reduce((s,c)=>s+Math.max(0,c-1),0);pay(k);ck(mass-Q.length===H,"cut equality");
   let bound=0;for(let c=0;c<k;c++){pay();if(seen.has(c))bound+=counts[c]-reserved[c]}
   for(const G of groups){pay();if(seen.has(G.current)){for(const to of G.choices.keys()){pay();ck(seen.has(to),"cut closure")}bound++}}
   ck(bound===mass,"cut replay");terminalCut={colours:Q,forcedMass:bound,lower:bound-Q.length};break;
  }
  let seen=new Set();for(const j of route){pay();let [g]=lookup[j],a=arcs[j];ck(!seen.has(g)&&groups[g].current===a.from,"token path");seen.add(g);C[a.from]--;C[a.to]++;groups[g].current=a.to}
  steps++;maxPath=Math.max(maxPath,route.length);ck(C.every(c=>c>=0),"token conservation");pay(k);
 }
 let selected=[];for(const G of groups){pay();let i=G.choices.get(G.current);if(i>=0)selected.push(i)}
 return {selected,counts:C,steps,maxPath,terminalCut};
}
function liftedAcquire(k,T,A,p,q,initial,pay,opt={}){
 const r=3-p-q,M=Array(k).fill(-1),owner=Array(k).fill(-1),counts=Array(k).fill(0),adj=Array.from({length:k},()=>[]),active=new Set(A);pay(4*k+A.length);
 for(const j of initial){pay();let t=T[j];ck(active.has(j)&&M[t[p]]<0&&owner[t[q]]<0,"initial");M[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 ck(!M.includes(-1)&&!owner.includes(-1),"pair");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 const H=()=>{pay(k);return counts.reduce((s,c)=>s+Math.max(0,c-1),0)};
 let debt=H(),initialDebt=debt,moves=0,peakArcs=0,maxConstituents=0,maxCycles=0,forcedRefusals=0,branchRefusals=0,augmentations=0,lastCut=null;
 while(debt){
  let succ=Array(k).fill(-1),alts=Array.from({length:k},()=>[]),done=new Uint8Array(k),bank=[],regions=[];pay(3*k);
  for(let a=0;a<k;a++){
   let s=-1,bad=false;for(const j of adj[a]){pay();if(j===M[a])continue;let v=owner[T[j][q]];if(s<0)s=v;else if(s!==v)bad=true;alts[a].push(j)}
   if(!bad)succ[a]=s;else branchRefusals++;
  }
  for(let a=0;a<k;a++){pay();if(done[a]||succ[a]<0)continue;let stack=[],at=new Map(),v=a;
   while(succ[v]>=0&&!done[v]&&!at.has(v)){pay();at.set(v,stack.length);stack.push(v);v=succ[v]}
   if(at.has(v)){
    let cyc=stack.slice(at.get(v)),neutral=new Map(),forced=[],id=regions.length;pay(cyc.length);
    for(const x of cyc){let old=T[M[x]][r],z=-1;for(const j of alts[x]){pay();if(T[j][r]===old&&z<0)z=j}if(z<0)forced.push(x);else neutral.set(x,z)}
    let region={cyc,neutral,det:null};regions.push(region);
    if(forced.length<=1){
     for(const x of forced.length?forced:cyc){let from=T[M[x]][r];for(const j of alts[x]){pay();let to=T[j][r];if(to!==from)bank.push({from,to,id,slot:x,j})}}
    }else if(cyc.every(x=>alts[x].length===1)){
     let d=new Map(),path=cyc.map(x=>alts[x][0]);for(const j of path){pay(4);let t=T[j],old=T[M[t[p]]][r];d.set(old,(d.get(old)||0)-1);d.set(t[r],(d.get(t[r])||0)+1)}
     let z=[...d].filter(x=>x[1]);pay(d.size);if(z.length===2&&z.every(x=>Math.abs(x[1])===1)){region.det=path;bank.push({from:z.find(x=>x[1]<0)[0],to:z.find(x=>x[1]>0)[0],id,slot:-1,j:-1})}else forcedRefusals++;
    }else forcedRefusals++;
   }
   for(const x of stack){pay();done[x]=1}
  }
  peakArcs=Math.max(peakArcs,bank.length);
  let profile=opt.single?null:optimizeTransfers(counts,bank,pay),route=profile?profile.selected:reversePath(counts,bank,pay);if(profile){augmentations+=profile.steps;lastCut=profile.terminalCut;if(!profile.steps)break}if(!route||!route.length)break;
  let choices=new Map();for(const i of route){pay();let a=bank[i];if(!choices.has(a.id))choices.set(a.id,new Map());let C=choices.get(a.id);ck(!C.has(a.slot),"same-tail route");C.set(a.slot,a.j)}
  let selected=[];for(const [id,C] of choices){let region=regions[id];if(region.det){ck(C.size===1,"deterministic choice");selected.push(...region.det);pay(region.det.length);continue}
   for(const x of region.cyc){pay();let j=C.get(x)??region.neutral.get(x);ck(j!==undefined,"neutral completion");selected.push(j)}
  }
  let left=new Set(),old=new Set(),right=new Set();for(const j of selected){pay();let t=T[j];ck(active.has(j)&&!left.has(t[p]),"owner conflict");left.add(t[p]);old.add(T[M[t[p]]][q]);right.add(t[q])}
  ck(right.size===left.size&&[...right].every(x=>old.has(x)),"pair closure");pay(left.size);
  for(const j of selected){pay();counts[T[M[T[j][p]]][r]]--}
  for(const j of selected){pay();let t=T[j];M[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
  let next=H();ck(next===debt-(profile?.steps??1)&&counts.every(c=>c>=0),"lifted unit gain");if(profile)ck(counts.every((c,i)=>c===profile.counts[i]),"profile replay");debt=next;moves++;maxConstituents=Math.max(maxConstituents,route.length);maxCycles=Math.max(maxCycles,choices.size);
 }
 let replay=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);for(const j of M)for(let a=0;a<3;a++){pay();replay[a][T[j][a]]++}
 ck(replay[p].every(x=>x===1)&&replay[q].every(x=>x===1)&&replay[r].every((x,i)=>x===counts[i]),"replay");
 return {chosen:M,debt,initialDebt,moves,maxConstituents,maxCycles,peakArcs,forcedRefusals,branchRefusals,augmentations,lastCut};
}
function liftedFamily(n){
 // ONE original rotation cycle, every slot has a neutral completion.
 // The desired colour path can run through arbitrarily many of its slots.
 let T=[],initial=[];for(let a=0;a<n;a++){
  let c=a===n-1?0:a,next=(a+1)%n;initial.push(T.length);T.push([a,a,c],[a,next,c]);
  if(a<n-1)T.push([a,next,a+1]);
 }return {k:n,T,initial,A:T.map((_,i)=>i)}
}
function liftedCampaign(){
 let rows=[];for(let n of [3,8,16,32,64,128,256,512]){
  let a=liftedFamily(n),work=0,z=liftedAcquire(n,a.T,a.A,0,1,a.initial,(v=1)=>work+=v);
  ck(z.debt===0&&z.moves===1&&z.maxConstituents===n-1&&z.maxCycles===1,"one shared cycle");
  rows.push({n,work,arcs:z.peakArcs,transfers:z.maxConstituents,cycles:z.maxCycles});
 }
 // Exact oracle: enumerate all original pair matchings of random
 // neutral-liftable functional successor cycle sources (small only).
 let seed=1548369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,assignments:0,productive:0,full:0,capChecks:0};
 for(let t=0;t<500;t++){
  let k=2+rnd(5),T=[],initial=[],c=Array.from({length:k},()=>rnd(k));
  for(let a=0;a<k;a++){let next=(a+1)%k;initial.push(T.length);T.push([a,a,c[a]],[a,next,c[a]]);for(let z=0;z<k;z++)if(z!==c[a]&&rnd(4)===0)T.push([a,next,z])}
  let A=T.map((_,i)=>i),old=Array(k).fill(0);for(const z of c)old[z]++;let debt=old.reduce((s,x)=>s+Math.max(0,x-1),0),best=debt;
  function go(a,mask,counts){if(a===k){S.assignments++;best=Math.min(best,counts.reduce((s,x)=>s+Math.max(0,x-1),0));return}for(const j of A){let x=T[j];if(x[0]!==a||mask&bit(x[1]))continue;counts[x[2]]++;go(a+1,mask|bit(x[1]),counts);counts[x[2]]--}}
  go(0,0n,Array(k).fill(0));
  let work=0,z=liftedAcquire(k,T,A,0,1,initial,(n=1)=>work+=n);
  ck(z.debt===best,"optimal complete neutral-liftable profile");
  if(z.debt<debt)S.productive++;if(!z.debt)S.full++;
  let stop=Symbol(),used=0,refused=false;try{liftedAcquire(k,T,A,0,1,initial,(n=1)=>{if(used+n>work-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.capChecks++;S.sources++;
 }return {rows,S};
}
function profileCampaign(){
 let seed=369815,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,assignments:0,strict:0,full:0,cuts:0,capChecks:0};
 for(let t=0;t<900;t++){
  let k=2+rnd(6),m=rnd(7),bank=[],groups=[],c=Array(k).fill(0),fixed=Array(k).fill(0);
  for(let g=0;g<m;g++){let from=rnd(k),to=[from];c[from]++;for(let i=0;i<k;i++)if(i!==from&&rnd(3)===0){to.push(i);bank.push({from,to:i,id:g,slot:0})}groups.push({from,to})}
  for(let i=0;i<rnd(k+1);i++){let z=rnd(k);c[z]++;fixed[z]++}
  const H=a=>a.reduce((s,x)=>s+Math.max(0,x-1),0);let best=H(c),a=fixed.slice();
  function go(g){if(g===groups.length){best=Math.min(best,H(a));S.assignments++;return}for(const x of groups[g].to){a[x]++;go(g+1);a[x]--}}
  go(0);let work=0,z=optimizeTransfers(c,bank,(n=1)=>work+=n);ck(H(z.counts)===best&&z.steps===H(c)-best,"profile optimum");
  let seen=new Set(z.terminalCut.colours),forced=0;for(let i=0;i<k;i++)if(seen.has(i))forced+=fixed[i];
  for(const G of groups)if(G.to.every(i=>seen.has(i)))forced++;
  ck(forced===z.terminalCut.forcedMass&&Math.max(0,forced-seen.size)===best,"independent cut replay");S.cuts++;
  let used=0,stop=Symbol(),refused=false;try{optimizeTransfers(c,bank,(n=1)=>{if(used+n>work-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"profile cap");S.capChecks++;
  S.strict+=best<H(c);S.full+=best===0;S.sources++;
 }
 const bank=[{id:0,slot:0,from:0,to:1},{id:0,slot:0,from:0,to:2},{id:1,slot:0,from:0,to:1}],r=optimizeTransfers([3,0,0],bank,()=>{});
 ck(r.steps===2&&r.maxPath===2&&r.counts.every(x=>x===1)&&r.selected.includes(1)&&r.selected.includes(2),"reversal");
 // A mandatory two-transfer deterministic cycle is outside unit lift.
 let k=4,T=[],initial=[];for(let i=0;i<k;i++){initial.push(T.length);T.push([i,i,[0,0,1,1][i]],[i,(i+1)%k,[0,2,1,3][i]])}
 let A=T.map((_,i)=>i),bad=liftedAcquire(k,T,A,0,1,initial,()=>{});
 ck(bad.debt===2&&bad.forcedRefusals===1&&new Set(T.filter((_,i)=>i%2).map(t=>t[2])).size===4,"coupled nonunit refusal");
 return {S,reversal:{steps:r.steps,maxPath:r.maxPath,selected:r.selected},adverse:{debt:bad.debt,forcedRefusals:bad.forcedRefusals,knownAlternativeDebt:0}};
}
function originalCampaign(lifted=false){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,projections:0,stalls:0,inhabited:0,recovered:0,partial:0,work:0,caps:0,pairedRecovered:0,newOnly:0,oldOnly:0};
 for(let t=0;t<1300;t++){let k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[],m=t<1000?4:5;
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(m)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),sat=false;function rec(a,B,C){if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);S.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;S.projections++;
   let d=D.defectExchange(k,T,A,p,q,z.chosen,()=>{});if(!d.debt)continue;S.stalls++;S.inhabited+=sat;
   let work=0,v=(lifted?liftedAcquire:acquire)(k,T,A,p,q,d.chosen,(n=1)=>work+=n),b=B.compose(k,T,A,p,q,d.chosen,()=>{},{shortest:true});ck(v.debt<=d.debt&&(!v.debt?sat:true),"original");
   S.recovered+=!v.debt;S.partial+=v.debt>0&&v.debt<d.debt;S.work+=work;S.pairedRecovered+=!b.debt;S.newOnly+=!v.debt&&!!b.debt;S.oldOnly+=!!v.debt&&!b.debt;
   let stop=Symbol(),used=0,refused=false;try{(lifted?liftedAcquire:acquire)(k,T,A,p,q,d.chosen,(n=1)=>{if(used+n>work-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.caps++;
  }
 }return S;
}
function rootCampaign(O,L){
 let dense=[];for(const a of O.fixtureSources()){
  let row={k:a.k,t:a.t};for(const unitFlow of [false,true]){
   let z=O.originalWitness(a.n,a.F,80000000,L,{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64,defect:true,bidi:true,unitFlow},maxRows:0,period:1,probes:1,retain:0});
   ck(z.status==="WITNESS"&&z.nodes===1&&a.F.every(c=>c.some(l=>z.witness[Math.abs(l)-1]===Number(l>0))),"dense original replay");row[unitFlow?"flow":"baseline"]=z.work;
  }dense.push(row)
 }return dense
}
module.exports={reversePath,optimizeTransfers,acquire,chain,chainCampaign,flowCampaign,originalCampaign,liftedAcquire,liftedFamily,liftedCampaign,profileCampaign,rootCampaign};
if(require.main===module)console.log(JSON.stringify({chain:chainCampaign(),flow:flowCampaign(),original:originalCampaign(),lifted:liftedCampaign(),profile:profileCampaign(),liftedOriginal:originalCampaign(true),root:rootCampaign(require("./check_pnp_owner_partition_repair_20261210.js"),require("./check_pnp_ndim_boundary_fabric_20261210.js"))},null,2));
