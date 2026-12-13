"use strict";
// §159: bounded positive-only min-conflicts on a certified row partition.
// Classical stochastic local search; fixed deterministic seed, no negative authority.
const ck=(b,m)=>{if(!b)throw Error(m)};
function repair(P,cap,seed=1590369,options={}){
 let work=0,moves=0,restarts=0,best=Infinity,probes=0,reopens=0,reopenWork=0;
 const pay=(n=1)=>{if(n>cap-work)throw "budget";work+=n},rnd=n=>{pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const stop=(status,x={})=>({status,work,moves,restarts,best:Number.isFinite(best)?best:null,probes,reopens,reopenWork,...x});
 try{
  ck(P.status==="ADMITTED","source");const V=P.cols.length,R=P.rows.length,ix=new Map(P.ids.map((v,i)=>[v,i])),post=P.rows.map(r=>{pay(1+r.length);return r.map(v=>ix.get(v))}),sup=Array.from({length:V},()=>[]);
  for(let r=0;r<R;r++)for(const v of post[r]){pay();ck(v!==undefined,"incidence");sup[v].push(r)}
  const owners=[],owner=Array(V).fill(-1);
  for(let r=0;r<R;r++){pay(1+post[r].length);if(post[r].length&&post[r].every(v=>owner[v]<0)){let i=owners.length;owners.push(post[r]);for(const v of post[r]){pay();owner[v]=i}}}
  if(owner.some(i=>i<0))return stop("REFUSED",{reason:"no certified owner partition"});
  for(let v=0;v<V;v++){pay((1+sup[v].length)*(1+Math.ceil(R/32)));ck(sup[v].reduce((a,r)=>a|(1n<<BigInt(r)),0n)===P.cols[v],"original mask")}
  const n=owners.length,all=(1n<<BigInt(R))-1n,W=1+Math.ceil((R+V)/32);
  // Freeze only mutually compatible selected columns. Release owners
  // around defects, then reopen the exact original residual, no relaxed
  // acceptance. Local exhaustion has no global negative authority.
  function reopen(chosen,count,depth,allowance){
   let local=0;const spend=(x=1)=>{if(local+x>allowance)throw "local";pay(x);local+=x};
   try{
    let release=new Set();
    for(let r=0;r<R;r++){spend();if(count[r]>1)for(const v of post[r]){spend();if(chosen[owner[v]]===v)release.add(owner[v])}
     if(count[r]===0)for(const v of post[r]){spend();release.add(owner[v])}}
    for(let d=0;d<depth;d++){let extra=new Set(release);
     for(const i of release)for(const v of owners[i])for(const r of sup[v]){spend();for(const u of post[r]){spend();if(chosen[owner[u]]===u)extra.add(owner[u])}}
     release=extra
    }
    let fixed=0n,selected=0n;
    for(let i=0;i<n;i++){spend(W);if(!release.has(i)){let v=chosen[i];ck(!(fixed&P.cols[v]),"frozen overlap");fixed|=P.cols[v];selected|=1n<<BigInt(v)}}
    let left=all^fixed,eligible=post.map(a=>{spend(1+a.length*W);return a.filter(v=>release.has(owner[v])&&!(P.cols[v]&fixed))});
    function dfs(mask,x){
     if(!mask)return x;let best=null;
     for(let r=0;r<R;r++){spend(W);if(!(mask&(1n<<BigInt(r))))continue;
      let vs=[];for(const v of eligible[r]){spend(W);if((P.cols[v]&mask)===P.cols[v])vs.push(v)}
      if(!vs.length)return null;if(best===null||vs.length<best.length)best=vs;if(best.length===1)break
     }
     // First try already selected columns, then original ordinal.
     best.sort((u,v)=>{spend();return Number(chosen[owner[v]]===v)-Number(chosen[owner[u]]===u)||u-v});
     for(const v of best){spend(W);let z=dfs(mask^P.cols[v],x|(1n<<BigInt(v)));if(z!==null)return z}return null
    }
    return dfs(left,selected)
   }catch(e){if(e==="local")return null;throw e}finally{reopenWork+=local}
  }
  for(;;){
   restarts++;const chosen=owners.map(a=>a[rnd(a.length)]),count=new Int32Array(R);pay(R+n);
   for(const v of chosen)for(const r of sup[v]){pay();count[r]++}
   let energy=0;for(const c of count){pay();energy+=(c-1)**2}
   for(let t=0;t<Math.max(256,64*n);t++){
    best=Math.min(best,energy);
    if(energy===0){
     let mask=0n,seen=0n;for(const v of chosen){pay(1+Math.ceil((R+V)/32));ck(!(seen&P.cols[v]),"overlap");seen|=P.cols[v];mask|=1n<<BigInt(v)}
     ck(seen===(1n<<BigInt(R))-1n,"original cover");return stop("WITNESS",{witness:String(mask),owners:n})
    }
    if(options.reopen&&energy<=8&&t%64===0){
     reopens++;const z=reopen(chosen,count,Number(reopens%4===0),Math.min(150000,Math.floor((cap-work)/4)));
     if(z!==null){let seen=0n;for(let v=0;v<V;v++){pay(W);if(z>>BigInt(v)&1n){ck(!(seen&P.cols[v]),"reopened overlap");seen|=P.cols[v]}}ck(seen===all,"reopened complete");return stop("WITNESS",{witness:String(z),owners:n,reopened:true})}
    }
    const bad=[];for(let r=0;r<R;r++){pay();if(count[r]!==1)bad.push(r)}
    const r=bad[rnd(bad.length)],candidates=[];
    if(count[r]===0){for(const v of post[r]){pay();candidates.push(v)}}
    else for(const old of post[r]){pay();if(chosen[owner[old]]===old)for(const v of owners[owner[old]]){pay(1+sup[v].length);if(v!==old&&!sup[v].includes(r))candidates.push(v)}}
    if(!candidates.length)break;
    let v=-1,delta=Infinity,ties=0;
    if(rnd(100)<18)v=candidates[rnd(candidates.length)];
    else for(const x of candidates){
     const old=chosen[owner[x]];let d=0;probes++;
     for(const j of sup[old]){pay(1+sup[x].length);if(!sup[x].includes(j))d+=3-2*count[j]}
     for(const j of sup[x]){pay(1+sup[old].length);if(!sup[old].includes(j))d+=2*count[j]-1}
     if(d<delta){v=x;delta=d;ties=1}else if(d===delta&&rnd(++ties)===0)v=x
    }
    const old=chosen[owner[v]];for(const j of sup[old]){pay();energy+=3-2*count[j];count[j]--}
    for(const j of sup[v]){pay();energy+=2*count[j]-1;count[j]++}
    chosen[owner[v]]=v;moves++;
   }
  }
 }catch(e){if(e==="budget")return stop("UNKNOWN");throw e}
}
// Exact sparse residual reopen (Algorithm X). Only an independently
// checked positive original witness is returned; bounded exhaustion is
// not published as a portable negative receipt. Mutable degrees are
// restored on every failed branch, original IDs are never renumbered.
function makeDual(sup,R,V,pay,options,weighted){
 const k=R/3,scopes=[],stats={dualAdmitted:false,dualCalls:0,dualWitness:0,dualCuts:0,dualHall:0,dualRetained:0,dualPrunes:0,dualSkipped:0,dualReads:0,dualWork:0,dualFloorPrunes:0,dualUpdates:0,dualRootCalls:0,dualRootWitness:0,exchangeCalls:0,exchangeMoves:0,exchangeWitness:0,exchangeWork:0,exchangeNeutralMoves:0,exchangeNeutralProbes:0,defectCalls:0,defectMoves:0,defectRecolourMoves:0,defectLongMoves:0,defectMaxLength:0,defectWork:0,hallCalls:0,hallCuts:0,hallBarriers:0,hallCrossings:0,pairFallbacks:0,pairBarriers:0};
 const spend=(n=1)=>{pay(n);stats.dualWork+=n};
 if(!Number.isInteger(k)||k<1)return {scopes,stats,inspect:()=>null,allows:()=>true,apply:()=>{},undo:()=>{},root:()=>null};
 const coords=[];for(const a of sup){spend(1+a.length);if(a.length!==3||a.some((r,i)=>Math.floor(r/k)!==i))return {scopes,stats,inspect:()=>null,allows:()=>true,apply:()=>{},undo:()=>{},root:()=>null};coords.push(a.map((r,i)=>r-i*k))}
 stats.dualAdmitted=true;
 function allows(chosen,part=[]){
  for(const c of scopes){let used=0;spend();if(options.audit){let check=0;for(let i=c.start;i<chosen.length;i++){spend();check+=c.slack.get(chosen[i])??0}if(c.gap-check!==c.left)throw Error("slack ledger rollback")}
   for(const v of part){spend();stats.dualReads++;used+=c.slack.get(v)??0}if(used>c.left){stats.dualPrunes++;return false}}
  return true;
 }
 function apply(v){for(const c of scopes){spend();c.left-=c.slack.get(v)??0;stats.dualUpdates++}}
 function undo(v){for(const c of scopes){spend();c.left+=c.slack.get(v)??0;stats.dualUpdates++}}
 function floor(active,live,deg){
  for(const c of scopes){let bounds=[0,0,0];spend();
   for(const [r,vs] of c.rows){spend();if(!live[r])continue;let n=0,m=Infinity;
    for(const v of vs){spend();if(active[v]){n++;m=Math.min(m,c.slack.get(v))}}
    if(n===deg[r]&&n>0)bounds[Math.floor(r/k)]+=m;
   }
   if(Math.max(...bounds)>c.left){stats.dualFloorPrunes++;return false}
  }return true
 }
 function hall(k,T,p,q){
  const adj=Array.from({length:k},()=>[]);spend(k);
  for(const t of T){spend();adj[t[p]].push(t[q])}
  const mr=Array(k).fill(-1),ml=mr.slice();spend(2*k);
  for(let root=0;root<k;root++){let L=new Set([root]),Q=[root],N=new Set(),prev=new Map(),end=-1;spend();
   for(let i=0;i<Q.length&&end<0;i++)for(const b of adj[Q[i]]){spend();if(N.has(b))continue;N.add(b);prev.set(b,Q[i]);if(mr[b]<0){end=b;break}if(!L.has(mr[b])){L.add(mr[b]);Q.push(mr[b])}}
   if(end<0){for(const a of L)for(const b of adj[a]){spend();if(!N.has(b))throw Error("Hall replay")}if(L.size<=N.size)throw Error("Hall deficiency");return true}
   while(end>=0){spend();let a=prev.get(end),old=ml[a];mr[end]=a;ml[a]=end;end=old}
  }return false
 }
 function root(){
  const A=coords.map((_,i)=>i);spend(V);
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   let w=Array(k).fill(0);spend(k);stats.dualRootCalls++;
   let z=weighted(k,coords,A,p,q,w,spend);
   if(z&&z.counts.every(x=>x===1)){stats.dualRootWitness++;return z.chosen}
   if(z&&options.rootExchange){let left=options.rootExchange.cap;const stop=Symbol();try{stats.exchangeCalls++;const engine=require('./check_pnp_joint_matching_dual_20261212.js'),charge=(n=1)=>{if(n>left)throw stop;spend(n);left-=n;stats.exchangeWork+=n};let a;
    if(options.rootExchange.defect){
     // Reserve at most half the local allowance for the additional
     // producer. On refusal or stall restart the old policy from the
     // identical original pair matching, not the altered local state.
     let dl=Math.floor(left/2),cut=Symbol();stats.defectCalls++;
     try{a=(options.rootExchange.pairHall?engine.combinedHall:options.rootExchange.hall?engine.hallCrossingExchange:engine.defectExchange)(k,coords,A,p,q,z.chosen,(n=1)=>{if(n>dl)throw cut;charge(n);dl-=n;stats.defectWork+=n});
      stats.hallCalls+=a.calls??0;stats.hallCuts+=a.cutCount??0;stats.hallBarriers+=Number(a.cutStatus==='BARRIER');stats.hallCrossings+=a.crossingProbes??0;stats.pairFallbacks+=Number(!!a.pairFallback);stats.pairBarriers+=Number(a.pairFallback&&a.cutStatus==='BARRIER');
      stats.defectMoves+=a.moves;stats.defectRecolourMoves+=a.recolourMoves;stats.defectLongMoves+=a.longMoves;stats.defectMaxLength=Math.max(stats.defectMaxLength,a.maxLength)
     }catch(e){if(e!==cut)throw e}
    }
    if((!a||a.debt)&&options.rootExchange.unitFlow){
     let allowance=Math.floor(left/2);const cut=Symbol();try{
      const b=require('./check_pnp_reverse_unit_cycle_flow_20261213.js').liftedAcquire(k,coords,A,p,q,a?.chosen??z.chosen,(n=1)=>{if(n>allowance)throw cut;charge(n);allowance-=n});
      if(!b.debt){stats.exchangeMoves+=b.moves;stats.exchangeWitness++;stats.dualRootWitness++;return b.chosen}
     }catch(e){if(e!==cut)throw e}
    }
    if((!a||a.debt)&&options.rootExchange.bidi){
     const cut=Symbol();let allowance=Math.floor(left/2);try{
      const b=require('./check_pnp_bidi_cycle_constituents_20261213.js').compose(k,coords,A,p,q,a?.chosen??z.chosen,(n=1)=>{if(n>allowance)throw cut;charge(n);allowance-=n},{shortest:true});
      if(!b.debt){stats.exchangeMoves+=b.moves;stats.exchangeWitness++;stats.dualRootWitness++;return b.chosen}
     }catch(e){if(e!==cut)throw e}
    }
    if(!a||a.debt)a=engine.exchange(k,coords,A,p,q,z.chosen,charge,options.rootExchange.length,options.rootExchange.plateau??0);stats.exchangeMoves+=a.moves;stats.exchangeNeutralMoves+=a.neutralMoves??0;stats.exchangeNeutralProbes+=a.neutralProbes??0;if(!a.debt){stats.exchangeWitness++;stats.dualRootWitness++;return a.chosen}}catch(e){if(e!==stop)throw e}}
  }
  // Optional fallback AFTER the previous complete root exchange policy.
  // Retain original triples, charge every attempted projection/fibre.
  if(options.rootExchange?.activation){
   let allowance=options.rootExchange.cap,stop=Symbol();
   try{
    const z=require('./check_pnp_collective_activation_boundary_20261213.js').branchingSolve(k,coords,A,(n=1)=>{if(n>allowance)throw stop;spend(n);allowance-=n},typeof options.rootExchange.activation==='object'?options.rootExchange.activation:{});
    if(z.status==="WITNESS"){stats.dualRootWitness++;return z.chosen}
   }catch(e){if(e!==stop)throw e}
  }
  return null
 }
 function inspect(active,live,chosen,remain,nodes,deg){
  if(!allows(chosen)||options.floor&&!floor(active,live,deg))return {dead:true};
  if(remain>options.maxRows||remain<3||nodes%options.period!==1%options.period)return null;
  const maps=Array.from({length:3},()=>new Map());spend(R);
  for(let r=0;r<R;r++)if(live[r]){const p=Math.floor(r/k);maps[p].set(r%k,maps[p].size)}
  const n=maps[0].size;if(maps.some(m=>m.size!==n))throw Error("residual parts");
  const T=[],ids=[];for(let j=0;j<V;j++){spend();if(active[j]){let t=coords[j].map((c,i)=>maps[i].get(c));if(t.some(x=>x===undefined))throw Error("active projection");T.push(t);ids.push(j);spend(3)}}
  const A=T.map((_,i)=>i);spend(A.length);
  for(let p=0;p<2;p++)for(let q=p+1;q<3;q++){
   let w=Array(n).fill(0);spend(n);
   for(let it=0;it<options.probes;it++){
    stats.dualCalls++;let z=weighted(n,T,A,p,q,w,spend);
    if(!z){if(!hall(n,T,p,q))throw Error("matching failure not verified");stats.dualHall++;return {dead:true}}
    let target=w.reduce((a,b)=>a+b,0);spend(n);if(z.value>target){stats.dualCuts++;return {dead:true}}
    if(z.counts.every(x=>x===1)){
     const sums=Array.from({length:3},()=>Array(n).fill(0));spend(3*n);
     for(const j of z.chosen)for(let a=0;a<3;a++){spend();sums[a][T[j][a]]++}
     if(sums.some(a=>a.some(c=>c!==1)))throw Error("residual witness replay");stats.dualWitness++;return {suffix:z.chosen.map(j=>ids[j])}
    }
    let gap=target-z.value,slack=new Map();for(const [j,s] of z.slack){spend();if(s>0)slack.set(ids[j],s)}
    // Nonzero residual slack budgets retained even if not tight, with
    // a small explicit cap; dropping a valid certificate is safe.
    if(options.retain&&slack.size&&scopes.length<options.retain){let rows=new Map();if(options.floor)for(const v of slack.keys())for(const r of sup[v]){spend();if(!rows.has(r))rows.set(r,[]);rows.get(r).push(v)}scopes.push({start:chosen.length,gap,left:gap,slack,rows});stats.dualRetained++}
    w=w.map((x,i)=>{spend();return x+z.counts[i]-1})
   }
  }return null
 }
 return {scopes,stats,inspect,allows,apply,undo,root}
}
function phaseQuotient(P,active,live,deg,post,sup,pay){
 const V=active.length,R=live.length,colour=new Int8Array(V).fill(-1),groups=[],colGroup=new Int32Array(V).fill(-1),W=1+Math.ceil((R+V)/32);pay(2*V);
 for(let v=0;v<V;v++){pay();if(!active[v]||colour[v]>=0)continue;
  const g=groups.length,parts=[[],[]],Q=[v];colour[v]=0;colGroup[v]=g;
  for(let i=0;i<Q.length;i++){let x=Q[i],c=colour[x];pay();parts[c].push(x);
   for(const r of sup[x]){pay();if(!live[r]||deg[r]!==2)continue;
    for(const y of post[r]){pay();if(!active[y]||y===x)continue;
     if(colour[y]>=0){if(colour[y]===c)return {dead:true}}
     else{colour[y]=1-c;colGroup[y]=g;Q.push(y)}
    }
   }
  }
  groups.push({parts,paired:Q.length>1});
 }
 let commonOwner=new Int32Array(R).fill(-1),virtual=[],paired=0,commonRows=0,removed=0;pay(R);
 for(let g=0;g<groups.length;g++){
  const G=groups[g],choices=[];if(G.paired)paired++;
  for(const part of G.paired?G.parts:[G.parts[0]]){
   let mask=0n,ok=true,rows=[];
   for(const v of part){pay(W);if(mask&P.cols[v]){ok=false;break}mask|=P.cols[v];for(const r of sup[v]){pay();rows.push(r)}}
   if(ok)choices.push({g,part,mask,rows})
  }
  if(!choices.length&&G.paired)return {dead:true};
  if(G.paired){
   let common=choices[0].mask;for(const c of choices){pay(W);common&=c.mask}
   for(const r of choices[0].rows){pay(W);if(common>>BigInt(r)&1n){if(commonOwner[r]>=0&&commonOwner[r]!==g)return {dead:true};commonOwner[r]=g;commonRows++}}
   G.common=common;
  }
  virtual.push(...choices)
 }
 if(!paired)return {skip:true};
 // Drop any virtual option touching a row inevitably paid by another
 // paired component. Keep one private selector per paired group, even
 // if one phase remains or all its original rows are common.
 virtual=virtual.filter(c=>{for(const r of c.rows){pay();if(commonOwner[r]>=0&&commonOwner[r]!==c.g){removed++;return false}}return true});
 const ids=virtual.map((_,i)=>i+1),rows=[],sourceRow=new Map(),sel=new Map();pay(ids.length);
 for(let r=0;r<R;r++){pay();if(live[r]&&commonOwner[r]<0){sourceRow.set(r,rows.length);rows.push([])}}
 for(let g=0;g<groups.length;g++){pay();if(groups[g].paired){sel.set(g,rows.length);rows.push([])}}
 const cols=virtual.map(()=>0n),CW=1+Math.ceil((rows.length+cols.length)/32);
 for(let i=0;i<virtual.length;i++){const c=virtual[i];for(const r of c.rows){pay();if(sourceRow.has(r)){let j=sourceRow.get(r);pay(CW);rows[j].push(i+1);cols[i]|=1n<<BigInt(j)}}
  if(sel.has(c.g)){let j=sel.get(c.g);pay(CW);rows[j].push(i+1);cols[i]|=1n<<BigInt(j)}
 }
 if(rows.some(r=>!r.length))return {dead:true};
 return {P:{status:"ADMITTED",ids,rows,cols},lift:virtual.map(c=>c.part),paired,commonRows,removed};
}
function splitPort(P,pay){
 const R=P.rows.length,V=P.cols.length,byId=new Map(P.ids.map((v,i)=>[v,i])),sup=Array.from({length:V},()=>[]),seenR=new Uint8Array(R),seenV=new Uint8Array(V),parts=[];pay(2*R+3*V);
 for(let r=0;r<R;r++)for(const id of P.rows[r]){pay();sup[byId.get(id)].push(r)}
 for(let r=0;r<R;r++){pay();if(seenR[r])continue;
  let Q=[r],vars=[];seenR[r]=1;
  for(let i=0;i<Q.length;i++)for(const id of P.rows[Q[i]]){pay();let v=byId.get(id);if(seenV[v])continue;seenV[v]=1;vars.push(v);
   for(const j of sup[v]){pay();if(!seenR[j]){seenR[j]=1;Q.push(j)}}
  }
  Q.sort((a,b)=>{pay();return a-b});vars.sort((a,b)=>{pay();return a-b});
  const ix=new Map(Q.map((r,i)=>[r,i])),W=1+Math.ceil((Q.length+vars.length)/32);pay(Q.length+vars.length);
  const cols=vars.map(v=>sup[v].reduce((b,r)=>{pay(W);return b|1n<<BigInt(ix.get(r))},0n));
  parts.push({P:{status:"ADMITTED",rows:Q.map(r=>P.rows[r]),ids:vars.map(v=>P.ids[v]),cols},vars})
 }
 parts.sort((a,b)=>{pay();return a.P.cols.length-b.P.cols.length||a.P.rows.length-b.P.rows.length});
 return parts
}
function separatorPort(P,cap,width,engine,normalize=false,liftRows=false){
 let work=0,stats={separatorWidth:0,separatorRows:0,separatorPivots:0,normalizedRows:0,normalizedFree:0,normalizedPins:0,preflightWidth:0,liftedRows:0,liftedAux:0},q=0;
 const pay=(n=1)=>{if(!Number.isSafeInteger(n)||n<0)throw Error("separator charge");if(n>cap-work)throw "local port cap";work+=n};
 const stop=(status,extra={})=>({status,work,q,stats,...extra});
 try{
  const V=P.cols.length,R=P.rows.length,ix=new Map(P.ids.map((v,i)=>[v,i+1])),H=P.rows.map(row=>{pay(1+row.length);return row.map(v=>ix.get(v))}),adj=Array.from({length:V+1},()=>[]);pay(V+1);
  for(const row of H){pay();if(row.length===0)return stop("EMPTY",{reason:"empty row"});if(row.length===2){const [a,b]=row;adj[a].push(b);adj[b].push(a);pay(2)}}
  const forms=Array(V+1),free=[];pay(V+1);
  for(let v=1;v<=V;v++){pay();if(forms[v])continue;const g=++q,Q=[v];free.push(g);forms[v]={a:[g],b:0};
   for(let i=0;i<Q.length;i++){let u=Q[i];for(const t of adj[u]){pay();if(forms[t]){if(forms[t].a[0]!==g||forms[t].b===forms[u].b)return stop("EMPTY",{reason:"odd phase"})}else{forms[t]={a:[g],b:1-forms[u].b};Q.push(t)}}}
  }
  let z;
  if(normalize){
   // Reuse the fixed-chart exact integer row-domain law (§165).
   // Each signed coordinate contributes its actual count in each phase.
   const terms=[],rev=Array.from({length:q+1},()=>[]),dom=new Uint8Array(q+1).fill(3);pay(2*(q+1));
   for(const row of H){const m=new Map();for(const v of row){pay();let f=forms[v],g=f.a[0];if(!m.has(g))m.set(g,[0,0]);m.get(g)[1-f.b]++}
    let a=[];for(const [g,c] of m){pay();a.push([g,c[0],c[1]]);rev[g].push(terms.length)}terms.push(a)
   }
   const queue=terms.map((_,i)=>i),queued=new Uint8Array(terms.length).fill(1);pay(2*terms.length);
   function narrow(g,d){if(!d)return false;if(d===dom[g])return true;dom[g]=d;stats.normalizedPins++;for(const r of rev[g]){pay();if(!queued[r]){queued[r]=1;queue.push(r)}}return true}
   for(let i=0;i<queue.length;i++){const r=queue[i];pay();queued[r]=0;let lo=0,hi=0;
    for(const [g,a,b] of terms[r]){pay();let d=dom[g]&((a<=1?1:0)|(b<=1?2:0));if(!narrow(g,d))return stop("EMPTY",{reason:"signed row phase"});lo+=d===1?a:d===2?b:Math.min(a,b);hi+=d===1?a:d===2?b:Math.max(a,b)}
    if(lo>1||hi<1)return stop("EMPTY",{reason:"signed row bound"});
    for(const [g,a,b] of terms[r]){pay();if(dom[g]!==3)continue;let l=lo-Math.min(a,b),h=hi-Math.max(a,b),d=(l+a<=1&&h+a>=1?1:0)|(l+b<=1&&h+b>=1?2:0);if(!narrow(g,d))return stop("EMPTY",{reason:"signed row support"})}
   }
   const ren=new Int32Array(q+1),F=[null],U=[],rows=[];pay(q+1);
   for(let g=1;g<=q;g++){pay();if(dom[g]===3){let j=U.length+1;ren[g]=j;U.push(j);F.push({a:[j],b:0})}}
   for(const t of terms){let fixed=0,row=[];for(const [g,a,b] of t){pay();let d=dom[g];if(d!==3){fixed+=d===1?a:b;continue}if(a===b)fixed+=a;else{if(a+b!==1)throw Error("normal phase counts");row.push(b?ren[g]:-ren[g])}}
    if(fixed===1){if(row.length)throw Error("normal paid row not closed");continue}
    if(fixed!==0||!row.length)throw Error("normal source closure");rows.push(row)
   }
   stats.normalizedRows=rows.length;stats.normalizedFree=U.length;
   // A wide row is a Boolean payment bank with exactly one final payment.
   // b_(i-1)+literal_i=b_i, b_0=0, b_m=1.  Every accepted
   // original assignment has a unique extension to all carry bits.
   if(liftRows){
    const out=[];for(const row of rows){pay(1+row.length);if(row.length<=3){out.push(row);continue}
     stats.liftedRows++;let prev=0;
     for(let i=0;i<row.length;i++){pay();let last=i===row.length-1;
      if(last){out.push([prev,row[i]]);continue}
      let next=U.length+1;U.push(next);F.push({a:[next],b:0});stats.liftedAux++;
      out.push(prev?[prev,row[i],-next]:[row[i],-next]);prev=next;
     }
    }rows.length=0;rows.push(...out);pay(out.length)
   }
   // Exact normalized scopes have one signed literal per free coordinate.
   // Discover a bounded order before constructing exponential tables.
   const adj=Array.from({length:U.length+1},()=>new Set()),alive=new Set(U);pay(U.length+1);
   for(const row of rows){pay(1+row.length);if(row.length>width+1){stats.preflightWidth=row.length-1;return stop("UNKNOWN",{reason:"normalized input width"})}
    for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++){pay();let u=Math.abs(row[i]),v=Math.abs(row[j]);adj[u].add(v);adj[v].add(u)}
   }
   while(alive.size){let v=0;for(const u of alive){pay();if(!v||adj[u].size<adj[v].size||adj[u].size===adj[v].size&&u<v)v=u}
    const ns=[...adj[v]];pay(ns.length);stats.preflightWidth=Math.max(stats.preflightWidth,ns.length);if(ns.length>width)return stop("UNKNOWN",{reason:"normalized induced width"});
    for(const u of ns){pay();adj[u].delete(v);for(const t of ns){pay();if(t!==u)adj[u].add(t)}}alive.delete(v)
   }
   const result=engine(null,U.length,rows,F,U,{pay},stats,width,false,true);
   if(!result.y)return stop(["separator local obstruction","separator obstruction"].includes(result.reason)?"EMPTY":"UNKNOWN",{reason:result.reason});
   let y=new Uint8Array(V+1);pay(V+1);for(let v=1;v<=V;v++){pay();let f=forms[v],g=f.a[0],b=dom[g]===3?result.y[ren[g]]:Number(dom[g]===2);y[v]=b^f.b}z={y};
  }else{
   // Cheap exact-scope admission before allocating any truth table.
   for(const row of H){let S=new Set();for(const v of row){pay();S.add(forms[v].a[0])}if(S.size>width+1)return stop("UNKNOWN",{reason:"separator input width"})}
   z=engine(null,V,H,forms,free,{pay},stats,width,false,true);
   if(!z.y)return stop(["separator local obstruction","separator obstruction"].includes(z.reason)?"EMPTY":"UNKNOWN",{reason:z.reason});
  }
  let witness=0n,W=1+Math.ceil((R+V)/32);
  for(let v=1;v<=V;v++){pay(W);if(z.y[v])witness|=1n<<BigInt(v-1)}
  for(const row of H){let n=0;for(const v of row){pay();n+=z.y[v]}if(n!==1)throw Error("separator original projected row")}
  return stop("WITNESS",{witness:String(witness)})
 }catch(e){if(e==="local port cap")return stop("UNKNOWN",{reason:e});throw e}
}
function sparseReopen(P,cap,seed=1590369,audit=false,mode=0,jointLimit=24,dualOptions=null,chartOptions=null){
 let dual=null,globalWitness=null;const chart={cancelQueries:0,cancelReads:0,cancelEqual:0,cancelZero:0,cancelConflict:0,cancelForced:0,cancelWork:0,quotientHits:0,quotientStores:0,quotientEvicts:0,quotientPeak:0,equalPhase:0,quotientWork:0,pressureWork:0,pressurePrunes:0,pressureOrders:0,partialCalls:0,partialDrops:0,partialCommonRows:0,partialRounds:0,partialWork:0,partialAudit:0,portCalls:0,portDead:0,portWitness:0,portComponents:0,portCommon:0,portRemoved:0,portWork:0,portFactors:0,portFactorCalls:0,portSubNodes:0,portSubBranches:0,portRefused:0,portSearchMax:0,portGateSkips:0,portSepCalls:0,portSepWidth:0,portSepRows:0,portSepPivots:0,portSepRefused:0,portSepFree:0,portSepPins:0,portSepPreflight:0,portSepNormalFree:0,portSepLiftedRows:0,portSepLiftedAux:0};
 let work=0,nodes=0,branches=0,dead=0,hits=0,stored=0,peak=0,zero=0,backjumps=0,skipped=0,phaseCalls=0,phaseCols=0,phaseOdd=0,phaseOverlap=0,phaseForced=0,phaseMax=0,jointCalls=0,jointDrops=0,jointForced=0,jointDead=0,jointRounds=0,dirtyRows=0,unitForced=0,unitDead=0,batchCommits=0,edgeAdds=0,edgeReads=0,edgeUndo=0,indexedMin=0,indexFallback=0;const pay=(n=1)=>{if(n>cap-work)throw "budget";if(chartOptions?.externalPay)chartOptions.externalPay(n);work+=n};
 const stop=(status,x={})=>({status,work,nodes,branches,dead,hits,stored,peak,zero,backjumps,skipped,phaseCalls,phaseCols,phaseOdd,phaseOverlap,phaseForced,phaseMax,jointCalls,jointDrops,jointForced,jointDead,jointRounds,dirtyRows,unitForced,unitDead,batchCommits,edgeAdds,edgeReads,edgeUndo,indexedMin,indexFallback,...(dual?dual.stats:{}),...(chartOptions?chart:{}),...x});
 try{
  const V=P.cols.length,R=P.rows.length,ix=new Map(P.ids.map((v,i)=>[v,i])),post=P.rows.map(r=>{pay(1+r.length);return r.map(v=>ix.get(v))}),sup=Array.from({length:V},()=>[]);
  for(let r=0;r<R;r++)for(const v of post[r]){pay();ck(v!==undefined,"incidence");sup[v].push(r)}
  const W=1+Math.ceil((R+V)/32);
  if(dualOptions){ck(mode===10,'dual requires mode10');dual=makeDual(sup,R,V,pay,dualOptions,require('./check_pnp_joint_matching_dual_20261212.js').weighted)}
  for(let v=0;v<V;v++){pay(W*(1+sup[v].length));ck(sup[v].reduce((a,r)=>a|(1n<<BigInt(r)),0n)===P.cols[v],"original mask")}
  if(chartOptions)ck(mode===10,'chart requires mode10');
  const active=new Uint8Array(V).fill(1),live=new Uint8Array(R).fill(1),deg=Int32Array.from(post,a=>a.length),chosen=[],excluded=chartOptions?.partial?new Uint8Array(V):null;
  const rand=()=>{pay();seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>8};
  const order=Array.from({length:V},rand),rowOrder=Array.from({length:R},rand);
  let remain=R,covered=0n,selected=0n;
  // Persistent conditional degree-two relations. A relation remains
  // valid for all descendants, even when its row is subsequently covered.
  // For active-component traversal, filter by actual live row/degree.
  const links=mode>=8?Array.from({length:V},()=>[]):null,edgeTrail=[],initialUnits=[];
  function installEdge(j){
   let vs=[];for(const v of post[j]){pay();if(active[v])vs.push(v)}
   ck(vs.length===2,"signed edge posting");const [v,u]=vs;pay(3);links[v].push([j,u]);links[u].push([j,v]);edgeTrail.push([j,v,u]);edgeAdds++;
  }
  if(mode>=8){pay(V+R);for(let j=0;j<R;j++){if(deg[j]===2)installEdge(j);if(mode===10&&deg[j]<=1){pay();initialUnits.push(j)}}}
  function undoEdges(mark){while(edgeTrail.length>mark){let [j,v,u]=edgeTrail.pop();pay(3);let a=links[v].pop(),b=links[u].pop();ck(a[0]===j&&a[1]===u&&b[0]===j&&b[1]===v,"signed trail LIFO");edgeUndo++}}
  const all=(1n<<BigInt(R))-1n,memo=new Set(),limit=32768,archive=new Map(),byVar=Array.from({length:V},()=>new Set()),occupied=new Int32Array(R).fill(-1),depth=new Int32Array(V).fill(-1);
  // Exact residual memo and source-owned conflict cores are separate arms.
  function fail(core=0n){dead++;
   if((mode===2||mode===3)&&audit){
    ck((core&selected)===core,"core belongs to prefix");ck(V<=12,"core audit scale");
    for(let x=core;x<(1n<<BigInt(V));x=(x+1n)|core){
     pay(W);let c=0n,ok=true;
     for(let v=0;v<V;v++)if(x>>BigInt(v)&1n){pay(W);if(c&P.cols[v]){ok=false;break}c|=P.cols[v]}
     ck(!ok||c!==all,"core excludes original complete cover");
    }
   }
   if(mode===3&&core&&!archive.has(core)){
    let vs=[];for(let t=core;t;){pay(W);let b=t&-t;t^=b;vs.push(b.toString(2).length-1);if(vs.length>8)break}
    if(vs.length<=8){if(archive.size===512){const key=archive.keys().next().value;for(const v of archive.get(key)){pay();byVar[v].delete(key)}archive.delete(key)}
      archive.set(core,vs);for(const v of vs){pay();byVar[v].add(core)}stored++;peak=Math.max(peak,archive.size)}
   }
  if(mode===1){pay(W);if(!memo.has(covered)){if(memo.size===limit){memo.delete(memo.values().next().value);pay(W)}memo.add(covered);stored++;peak=Math.max(peak,memo.size)}}return core}
  // For every inactive original alternative incident to this live row,
  // retain a selected conflicting column. Prefer the earliest owner.
  function blockers(r){let core=0n;for(const u of post[r]){pay();if(active[u])continue;let b=-1;for(const j of sup[u]){pay();let v=occupied[j];if(v>=0&&(b<0||depth[v]<depth[b]))b=v}ck(b>=0,"inactive blocker");pay(W);core|=1n<<BigInt(b)}return core}
  const qpay=n=>{pay(n);chart.quotientWork+=n};
  function visit(){
   const mark=dual?dual.scopes.length:0;
   try{
    if(chartOptions?.memo){qpay(W);if(memo.has(covered)){chart.quotientHits++;return 0n}}
    const result=visitBody();
    if(chartOptions?.memo&&result!==null){qpay(W);if(!memo.has(covered)){if(memo.size===chartOptions.memo){qpay(W);memo.delete(memo.values().next().value);chart.quotientEvicts++}memo.add(covered);chart.quotientStores++;chart.quotientPeak=Math.max(chart.quotientPeak,memo.size)}}
    return result
   }finally{if(dual)dual.scopes.length=mark}
  }
  function visitBody(){
   pay();nodes++;
   if(audit){
    let mask=0n;for(const v of chosen){pay(W);ck(!(mask&P.cols[v]),"audit disjoint");mask|=P.cols[v]}
    let c=0;for(let r=0;r<R;r++){pay(W);ck(!!live[r]===!(mask&(1n<<BigInt(r))),"audit live");c+=live[r];let d=0;for(const v of post[r]){pay();d+=active[v]}ck(d===deg[r],"audit degree")}
    ck(c===remain,"audit remaining");if(chartOptions?.memo){qpay(W);ck(covered===mask,'quotient coverage')}
    for(let v=0;v<V;v++){pay(W);ck(!!active[v]===(!(mask&P.cols[v])&&!(excluded&&excluded[v])),"audit eligibility")}
   }
   if(!remain){if(dual&&!dual.allows(chosen))throw Error('valid cover exceeds verified budget');return null}
   if(dual&&dualOptions.rootAfter){pay();if(nodes===dualOptions.rootAfter){const w=dual.root();if(w){globalWitness=w;return null}}}
   if(dual){const z=dual.inspect(active,live,chosen,remain,nodes,deg);if(z?.dead)return fail();if(z?.suffix){chosen.push(...z.suffix);return null}}
   if(chartOptions?.port&&remain<=chartOptions.port.maxRows&&nodes%chartOptions.port.period===1%chartOptions.port.period){
    const spend=(n=1)=>{pay(n);chart.portWork+=n};chart.portCalls++;
    const z=phaseQuotient(P,active,live,deg,post,sup,spend);
    if(z.dead){chart.portDead++;return fail()}
    if(!z.skip){chart.portComponents+=z.paired;chart.portCommon+=z.commonRows;chart.portRemoved+=z.removed;
     const allowance=Math.min(cap-work,chartOptions.port.cap);
     let q;
     if(chartOptions.port.separatorWidth!==undefined){
      const engine=require('./check_pnp_rooted_hypergraph_trade_20261208.js').separatorFabric;chart.portSepCalls++;
      const a=separatorPort(z.P,allowance,chartOptions.port.separatorWidth,engine,!!chartOptions.port.normalize,!!chartOptions.port.liftRows);ck(a.work<=allowance,'separator child cap');spend(a.work);chart.portSearchMax=Math.max(chart.portSearchMax,a.work);chart.portSepWidth=Math.max(chart.portSepWidth,a.stats.separatorWidth);chart.portSepRows+=a.stats.separatorRows;chart.portSepPivots+=a.stats.separatorPivots;chart.portSepFree+=a.q;chart.portSepPins+=a.stats.normalizedPins;chart.portSepNormalFree+=a.stats.normalizedFree;chart.portSepPreflight=Math.max(chart.portSepPreflight,a.stats.preflightWidth);chart.portSepLiftedRows+=a.stats.liftedRows;chart.portSepLiftedAux+=a.stats.liftedAux;
      if(a.status==='EMPTY'){chart.portDead++;return fail()}if(a.status==='UNKNOWN')chart.portSepRefused++;q=a;
     }else if(chartOptions.port.split){
      let left=allowance,word=0n,ok=true;const subpay=(n=1)=>{ck(Number.isSafeInteger(n)&&n>=0&&Number.isSafeInteger(left),'port allowance integer');if(n>left)throw 'port local budget';spend(n);left-=n};
      try{const factors=splitPort(z.P,subpay);chart.portFactors+=factors.length;
      if(chartOptions.port.requireSplit&&factors.length<2){chart.portGateSkips++;ok=false}
      for(const part of ok?factors:[]){
       if(left<=0){ok=false;break}
       chart.portFactorCalls++;let a=sparseReopen(part.P,left,seed,false,10,24,null,{equalPhase:true});ck(a.work<=left,'port child cap');subpay(a.work);chart.portSubNodes+=a.nodes;chart.portSubBranches+=a.branches;
       if(a.status!=='WITNESS'){q=a;ok=false;break}
       for(let i=0;i<part.vars.length;i++){subpay(W);if(BigInt(a.witness)>>BigInt(i)&1n)word|=1n<<BigInt(part.vars[i])}
      }
      if(ok)q={status:'WITNESS',witness:String(word)};else if(!q)q={status:'UNKNOWN'}
      }catch(e){if(e!=='port local budget')throw e;chart.portRefused++;q={status:'UNKNOWN'}}finally{ck(Number.isSafeInteger(left)&&left>=0,'port remaining allowance');chart.portSearchMax=Math.max(chart.portSearchMax,allowance-left)}
     }else{q=sparseReopen(z.P,allowance,seed,false,10,24,null,{equalPhase:true});ck(q.work<=allowance,'port child cap');spend(q.work);chart.portSearchMax=Math.max(chart.portSearchMax,q.work);chart.portSubNodes+=q.nodes;chart.portSubBranches+=q.branches}
     if(q.status==='WITNESS'){let mask=0n,suffix=[];for(let i=0;i<z.lift.length;i++){spend(W);if(BigInt(q.witness)>>BigInt(i)&1n)for(const v of z.lift[i]){spend(W);ck(active[v]&&!(mask&P.cols[v]),'port lift');mask|=P.cols[v];suffix.push(v)}}
      let target=0n;for(let r=0;r<R;r++){spend(W);if(live[r])target|=1n<<BigInt(r)}ck(mask===target,'port original suffix');chosen.push(...suffix);chart.portWitness++;return null
     }
     if(q.reason==='exhausted without published proof'){chart.portDead++;return fail()}
    }
   }
   if(mode===3&&chosen.length){for(const c of byVar[chosen.at(-1)]){pay(W);if((c&selected)===c){hits++;return c}}}
   if(mode===1){pay(W);if(memo.has(covered)){hits++;return 0n}}
   let r=-1,d=Infinity;
   // At a stable child every newly unit/zero row was handled by the
   // dirty queue; only initial units can remain. Live degree-two edges
   // are complete in the trail. A degree>2 residual uses the old scan.
   if(mode===10){
    for(const j of initialUnits){pay();if(live[j]&&(deg[j]<d||deg[j]===d&&rowOrder[j]<rowOrder[r])){r=j;d=deg[j]}}
    if(d>1)for(const [j] of edgeTrail){pay();if(live[j]&&deg[j]===2&&(d>2||rowOrder[j]<rowOrder[r])){r=j;d=2}}
    if(r>=0){indexedMin++;if(audit){for(let j=0;j<R;j++){pay();if(live[j])ck(deg[j]>d||deg[j]===d&&rowOrder[j]>=rowOrder[r],"indexed minimum exact")}}if(!d){zero++;return fail()}}
    else indexFallback++;
   }
   if(r<0)for(let j=0;j<R;j++){pay();if(live[j]&&(deg[j]<d||deg[j]===d&&rowOrder[j]<rowOrder[r])){r=j;d=deg[j];if(!d){zero++;return fail((mode===2||mode===3)?blockers(j):0n)}}}
   ck(r>=0,"live");const choices=[];for(const v of post[r]){pay();if(active[v])choices.push(v)}
   ck(choices.length===d,"degree");choices.sort((a,b)=>{pay();return order[a]-order[b]});
   // §163: transactional dirty-row propagation, no complete chart
   // rebuild. Retire original postings once and visit only newly-unit
   // rows. Degree-two bundles use the existing signed parity law.
   if(mode===7||mode>=8){
    function cancel(v,add,forbid){
     // Compare two actual live rows after cancelling their common
     // original active alternatives. All discoveries are scoped to
     // this visit; no label arithmetic or guessed source partition.
     const spend=(n=1)=>{pay(n);chart.cancelWork+=n;chart.cancelReads+=n};
     for(const a of sup[v]){spend();if(!live[a]||deg[a]<2||deg[a]>chartOptions.width)continue;
      const A=new Set();for(const t of post[a]){spend();if(active[t]&&t!==v)A.add(t)}
      ck(A.size===deg[a]-1,'cancellation degree');
      // The rarest shared posting is an exact complete candidate list.
      let anchor=-1;for(const t of A){spend();if(anchor<0||sup[t].length<sup[anchor].length)anchor=t}
      for(const b of sup[anchor]){spend();if(b===a||!live[b]||deg[b]<A.size||deg[b]>A.size+1)continue;chart.cancelQueries++;
       let common=0,extra=-1,bad=false;
       for(const t of post[b]){spend();if(!active[t])continue;if(A.has(t))common++;else if(extra<0)extra=t;else{bad=true;break}}
       if(bad||common!==A.size||extra===v)continue;
       if(extra<0){chart.cancelZero++;forbid();}else{chart.cancelEqual++;add(extra);}
      }
     }
    }
    function phase(start){
     const forbidden=[false,false];let inconsistent=false;
     const colour=new Map([[start,0]]),queue=[start],parts=[[],[]];phaseCalls++;
     for(let i=0;i<queue.length;i++){let v=queue[i],c=colour.get(v);parts[c].push(v);pay();
      if(mode>=8){
       for(const [j,u] of links[v]){pay();edgeReads++;if(!live[j]||deg[j]!==2||!active[u])continue;
        if(colour.has(u)){if(colour.get(u)===c){phaseOdd++;return []}}
        else{colour.set(u,1-c);queue.push(u)}
       }
      }else for(const j of sup[v]){pay();if(!live[j]||deg[j]!==2)continue;
       for(const u of post[j]){pay();if(!active[u]||u===v)continue;
        if(colour.has(u)){if(colour.get(u)===c){phaseOdd++;return []}}
        else{colour.set(u,1-c);queue.push(u)}
       }
      }
      if(chartOptions?.width&&remain<=chartOptions.maxRows)cancel(v,u=>{if(colour.has(u)){if(colour.get(u)!==c)inconsistent=true}else{colour.set(u,c);queue.push(u)}},()=>{forbidden[c]=true});
      if(inconsistent){chart.cancelConflict++;return []}
     }
     phaseCols+=queue.length;phaseMax=Math.max(phaseMax,queue.length);
     if(queue.length===2&&!forbidden.some(Boolean))return choices.map(v=>[v]);
     const good=[];
     for(const [p,part] of parts.entries()){if(forbidden[p]){chart.cancelForced++;continue}let seen=0n,ok=true;for(const v of part){pay(W);if(seen&P.cols[v]){ok=false;break}seen|=P.cols[v]}if(ok)good.push(part);else phaseOverlap++}
     if(good.length===1)phaseForced++;return good;
    }
    let alternatives=d===2?phase(choices[0]):choices.map(v=>[v]);
    if(chartOptions?.equalPhase&&alternatives.length>1){const keys=new Set();alternatives=alternatives.filter(part=>{let mask=0n;for(const v of part){qpay(W);mask|=P.cols[v]}qpay(W);if(keys.has(mask)){chart.equalPhase++;return false}keys.add(mask);return true})}
    if(chartOptions?.pressure&&alternatives.length>1){
     // Exact immediate support loss from the complete phase footprint.
     // No new residual is committed by this lookahead.
     const spend=(n=1)=>{pay(n);chart.pressureWork+=n};
     const ranked=[];
     for(const part of alternatives){
      const paidRows=new Set(),removedCols=new Set(),lost=new Map();let bad=false;
      for(const v of part)for(const j of sup[v]){spend();if(paidRows.has(j)){bad=true;break}paidRows.add(j)}
      if(!bad){
       for(const j of paidRows)for(const v of post[j]){spend();if(active[v])removedCols.add(v)}
       for(const v of removedCols)for(const j of sup[v]){spend();if(live[j]&&!paidRows.has(j))lost.set(j,(lost.get(j)??0)+1)}
      }
      let pressure=0,units=0;for(const [j,n] of lost){spend();const d=deg[j]-n;if(d===0){bad=true;break}if(d===1)units++;pressure+=Math.floor(1024*n/(d*deg[j]))}
      if(bad){chart.pressurePrunes++;continue}
      const mode=chartOptions.pressure,score=mode==="min"?pressure:mode==="max"?-pressure:mode==="units"?-units:mode==="normalized"?Math.floor(1024*pressure/(1+paidRows.size)):mode==="size"?-paidRows.size:0;
      ranked.push({part,score})
     }
     ranked.sort((a,b)=>{spend();return a.score-b.score});alternatives=ranked.map(x=>x.part);chart.pressureOrders++;
    }
    let preDrops=[];
    if(chartOptions?.partial&&alternatives.length>1&&d===2&&remain<=(chartOptions.partialMaxRows??Infinity)){
     const spend=(n=1)=>{pay(n);chart.partialWork+=n};chart.partialCalls++;
     let common=null,commonRows=null;
     for(const part of alternatives){
      const selected=new Set(part),rows=new Set(),blocked=new Set();spend(part.length);
      for(const v of part)for(const r of sup[v]){spend();rows.add(r)}
      for(const r of rows)for(const v of post[r]){spend();if(active[v]&&!selected.has(v))blocked.add(v)}
      if(common===null){common=blocked;commonRows=rows}else{
       for(const v of common){spend();if(!blocked.has(v))common.delete(v)}
       for(const r of commonRows){spend();if(!rows.has(r))commonRows.delete(r)}
      }
     }
     chart.partialCommonRows+=commonRows.size;
     preDrops=[...common];spend(preDrops.length);
     if(preDrops.length){
      // Every full completion must extend one of the admitted phase
      // bundles. A column blocked in every bundle is globally false
      // at this scope, even if different rows cause its exclusions.
      if(audit&&V<=12){
       let target=0n;for(let r=0;r<R;r++){spend(W);if(live[r])target|=1n<<BigInt(r)}
       for(let x=0;x<2**V;x++){let mask=0n,ok=true;spend();for(let v=0;v<V;v++)if(x>>v&1){spend(W);if(!active[v]||(mask&P.cols[v])){ok=false;break}mask|=P.cols[v]}
        if(ok&&mask===target){for(const v of preDrops){spend();ck(!(x>>v&1),'partial removes valid completion')}chart.partialAudit++}
       }
      }
      chart.partialRounds++;chart.partialDrops+=preDrops.length;alternatives=[[]];
     }
    }
    for(const part of alternatives){
     if(dual&&!dual.allows(chosen,part)){dual.stats.dualSkipped++;continue}
     pay();branches++;batchCommits++;const removed=[],paid=[],dirty=[],signedDirty=[];let added=0,conflict=false,mark=edgeTrail.length;
     const before=audit?{live:[...live],active:[...active],deg:[...deg],chosen:chosen.slice(),remain}:null;
     if(audit)pay(R*2+V+chosen.length);
     // Independent residual audit (small controls only).
     function checkBatch(){
      let mask=0n;for(const v of chosen){pay(W);ck(!(mask&P.cols[v]),"batch disjoint");mask|=P.cols[v]}
      let n=0;for(let j=0;j<R;j++){pay(W);ck(!!live[j]===!(mask&(1n<<BigInt(j))),"batch live");n+=live[j];let k=0;for(const u of post[j]){pay();k+=active[u]}ck(k===deg[j],"batch degree")}
      for(let v=0;v<V;v++){pay(W);ck(!!active[v]===(!(mask&P.cols[v])&&!(excluded&&excluded[v])),"batch eligibility")}ck(n===remain,"batch remain")
     }
     function select(v){
      if(!active[v])return false;
      for(const j of sup[v]){pay();ck(live[j],"dirty select live");live[j]=0;remain--;paid.push(j)}
      for(const j of sup[v])for(const u of post[j]){pay();if(active[u]){
       active[u]=0;removed.push(u);
       for(const k of sup[u]){pay();deg[k]--;if(live[k]&&deg[k]<=1){pay();dirty.push(k)}else if(mode>=8&&live[k]&&deg[k]===2){if(mode===8)installEdge(k);else{pay();signedDirty.push(k)}}}
      }}
      chosen.push(v);if(chartOptions?.memo){qpay(W);covered|=P.cols[v]}if(dual)dual.apply(v);added++;return true
     }
     for(const u of preDrops){
      pay();ck(active[u]&&!excluded[u],'partial active');excluded[u]=1;active[u]=0;removed.push(u);
      for(const k of sup[u]){pay();deg[k]--;if(live[k]&&deg[k]<=1){pay();dirty.push(k)}else if(live[k]&&deg[k]===2){pay();signedDirty.push(k)}}
     }
     for(const v of part){if(!select(v)){conflict=true;break}}
     // A newly zero/one row is queued at the actual decrement. No
     // other row can have lost support. Stale covered rows are ignored.
     for(let i=0;!conflict&&i<dirty.length;i++){
      let j=dirty[i];pay();dirtyRows++;if(!live[j])continue;
      if(deg[j]===0){unitDead++;conflict=true;break}
      if(deg[j]!==1)continue;
      let v=-1;for(const u of post[j]){pay();if(active[u]){v=u;break}}
      ck(v>=0,"dirty unit");unitForced++;ck(select(v),"unit select");
     }
     if(mode>=9&&!conflict)for(const j of signedDirty){pay();if(live[j]&&deg[j]===2)installEdge(j)}
     if(audit){checkBatch();if(mode>=8&&!conflict){for(let j=0;j<R;j++){pay();if(live[j]&&deg[j]===2){let vs=post[j].filter(v=>active[v]);pay(post[j].length);ck(links[vs[0]].some(([r,u])=>r===j&&u===vs[1]),'signed active edge complete')}}}if(!conflict){for(let j=0;j<R;j++){pay();if(live[j]&&before.deg[j]>1)ck(deg[j]>1,"dirty queue closure")}}
      else ck([...live].some((b,j)=>b&&deg[j]===0),"batch failure zero row");
     }
     if(!conflict&&visit()===null)return null;
     while(added--){const v=chosen.pop();if(chartOptions?.memo){qpay(W);covered^=P.cols[v]}if(dual)dual.undo(v)}if(mode>=8)undoEdges(mark);
     for(const u of removed){pay();active[u]=1;for(const k of sup[u]){pay();deg[k]++}}
     for(const j of paid){pay();live[j]=1;remain++}
     for(const u of preDrops){pay();excluded[u]=0}
     if(audit){checkBatch();ck(before.remain===remain&&before.chosen.join()===chosen.join()&&before.live.join()===live.join()&&before.active.join()===active.join()&&before.deg.join()===deg.join(),"exact transaction rollback");pay(R*2+V+chosen.length)}
    }
    return fail()
   }
   // §161: exact signed degree-two component. Each edge is an
   // original live row with exactly two eligible original columns.
   // A full cover must choose exactly one of the two whole phases.
   // §162: complete signed chart plus exact integer row-domain filtering.
   // Each component has two phases; isolated columns are two-state groups.
   // A row contribution is a nonnegative integer, not a field marginal.
   if((mode===5||mode===6&&remain<=jointLimit)&&d===2){
    jointCalls++;
    const models=[];
    if(audit){ck(V<=12,"joint audit scale");let target=0n;for(let j=0;j<R;j++){pay(W);if(live[j])target|=1n<<BigInt(j)}
     for(let x=0n;x<1n<<BigInt(V);x++){pay(W);let mask=0n,ok=true;for(let v=0;v<V;v++)if(x>>BigInt(v)&1n){pay(W);if(!active[v]||(mask&P.cols[v])){ok=false;break}mask|=P.cols[v]}if(ok&&mask===target)models.push(x)}
    }
    function jointFail(){if(audit)ck(!models.length,"joint contradiction excludes all completions");jointDead++;return fail()}
    const owner=new Int32Array(V).fill(-1),colour=new Uint8Array(V),groups=[];
    pay(V+R);
    for(let v=0;v<V;v++){pay();if(!active[v]||owner[v]>=0)continue;
     let g=groups.length,parts=[[],[]],queue=[v];owner[v]=g;
     for(let i=0;i<queue.length;i++){let u=queue[i],c=colour[u];parts[c].push(u);pay();
      for(const j of sup[u]){pay();if(!live[j]||deg[j]!==2)continue;
       for(const t of post[j]){pay();if(!active[t]||t===u)continue;
        if(owner[t]>=0){ck(owner[t]===g,"component");if(colour[t]===c){return jointFail()}}
        else{owner[t]=g;colour[t]=1-c;queue.push(t)}
       }
      }
     }groups.push(parts)
    }
    let dom=new Uint8Array(groups.length).fill(3),terms=Array.from({length:R},()=>[]);
    // Store BOTH contributions of each group, including zero and 2+.
    for(let j=0;j<R;j++){pay();if(!live[j])continue;let t=new Map();
     for(const v of post[j]){pay();if(!active[v])continue;let g=owner[v];ck(g>=0,"group");if(!t.has(g))t.set(g,[0,0]);t.get(g)[colour[v]]++}
     terms[j]=[...t].map(([g,c])=>[g,c[0],c[1]])
    }
    // Each row is an exact nonnegative sum =1. Its min and max suffice
    // for 1 when every surviving single contribution is 0 or 1; reject
    // contribution >1 first. Repeat monotone domain filtering.
    let change=true;
    while(change){change=false;jointRounds++;
     for(let j=0;j<R;j++){pay();if(!live[j])continue;
      let lo=0,hi=0;
      for(const [g,a,b] of terms[j]){pay();let before=dom[g],d0=before&1&&a<=1,d1=before&2&&b<=1,after=(d0?1:0)|(d1?2:0);
       if(!after){return jointFail()}
       if(after!==before){dom[g]=after;change=true;jointDrops++}
       lo+=after===1?a:after===2?b:Math.min(a,b);hi+=after===1?a:after===2?b:Math.max(a,b)
      }
      if(lo>1||hi<1){return jointFail()}
      for(const [g,a,b] of terms[j]){pay();let before=dom[g];if(before!==3)continue;
       let l=lo-Math.min(a,b),h=hi-Math.max(a,b);
       let after=(l+a<=1&&h+a>=1?1:0)|(l+b<=1&&h+b>=1?2:0);
       if(!after){return jointFail()}
       if(after!==before){dom[g]=after;change=true;jointDrops++}
       // lo/hi may be stale after narrowing earlier groups: they remain
       // outer bounds and hence safe; next sweep pays the sharper test.
      }
     }
    }
    if(audit)for(const x of models)for(let g=0;g<groups.length;g++){let good=false;for(let c=0;c<2;c++){pay(W);if(!(dom[g]&(1<<c)))continue;let ok=true;for(let p=0;p<2;p++)for(const v of groups[g][p]){pay(W);if(!!(x>>BigInt(v)&1n)!==(p===c))ok=false}if(ok)good=true}ck(good,"joint propagation preserves complete model")}
    const forced=[];for(let g=0;g<groups.length;g++){pay();if(dom[g]!==3)forced.push(...groups[g][dom[g]===1?0:1])}
    if(forced.length){
     jointForced+=forced.length;pay();branches++;const removed=[],paid=[];
     for(const v of forced){ck(active[v],"joint forced compatibility");for(const j of sup[v]){pay();ck(live[j],"joint live");live[j]=0;remain--;paid.push(j)}
      for(const j of sup[v])for(const u of post[j]){pay();if(active[u]){active[u]=0;removed.push(u);for(const k of sup[u]){pay();deg[k]--}}}chosen.push(v)}
     if(visit()===null)return null;
     for(const v of forced)chosen.pop();
     for(const u of removed){pay();active[u]=1;for(const k of sup[u]){pay();deg[k]++}}
     for(const j of paid){pay();live[j]=1;remain++}
     return fail()
    }
   }
   if((mode===4||mode===5||mode===6)&&d===2){
    phaseCalls++;const colour=new Map([[choices[0],0]]),queue=[choices[0]],parts=[[],[]];
    for(let i=0;i<queue.length;i++){let v=queue[i],c=colour.get(v);parts[c].push(v);pay();
     for(const j of sup[v]){pay();if(!live[j]||deg[j]!==2)continue;
      for(const u of post[j]){pay();if(u===v||!active[u])continue;
       if(colour.has(u)){if(colour.get(u)===c){phaseOdd++;return fail()}}
       else{colour.set(u,1-c);queue.push(u)}
      }
     }
    }
    phaseCols+=queue.length;phaseMax=Math.max(phaseMax,queue.length);
    if(queue.length>2){
     const admissible=[];
     for(const part of parts){let seen=0n,ok=true;for(const v of part){pay(W);if(seen&P.cols[v]){ok=false;break}seen|=P.cols[v]}if(ok)admissible.push(part);else phaseOverlap++}
     if(admissible.length===1)phaseForced++;
     for(const part of admissible){
      pay();branches++;const removed=[],paid=[];
      for(const v of part){ck(active[v],"phase compatible");for(const j of sup[v]){pay();ck(live[j],"phase live");live[j]=0;remain--;paid.push(j)}
       for(const j of sup[v])for(const u of post[j]){pay();if(active[u]){active[u]=0;removed.push(u);for(const k of sup[u]){pay();deg[k]--}}}
       chosen.push(v)
      }
      if(visit()===null)return null;
      for(const v of part)chosen.pop();
      for(const u of removed){pay();active[u]=1;for(const k of sup[u]){pay();deg[k]++}}
      for(const j of paid){pay();live[j]=1;remain++}
     }
     return fail()
    }
   }
   let core=0n,attempted=0;
   for(const v of choices){
    attempted++;pay();branches++;let removed=[];
    for(const j of sup[v]){pay();ck(live[j],"cover live");live[j]=0;remain--;if((mode===2||mode===3)){pay();occupied[j]=v}}
    for(const j of sup[v])for(const u of post[j]){pay();if(active[u]){active[u]=0;removed.push(u);for(const k of sup[u]){pay();deg[k]--}}}
    if(mode===1){pay(W);covered|=P.cols[v]}
    if((mode===2||mode===3)){pay();depth[v]=chosen.length;if(mode===3||audit){pay(W);selected|=1n<<BigInt(v)}}
    chosen.push(v);let result=visit();if(result===null)return null;chosen.pop();
    if(mode===1){pay(W);covered^=P.cols[v]}
    if((mode===2||mode===3)){pay();depth[v]=-1;if(mode===3||audit){pay(W);selected^=1n<<BigInt(v)}}
    for(const u of removed){pay();active[u]=1;for(const k of sup[u]){pay();deg[k]++}}
    for(const j of sup[v]){pay();live[j]=1;remain++;if((mode===2||mode===3)){pay();occupied[j]=-1}}
    if((mode===2||mode===3)){pay(W);let b=1n<<BigInt(v);if(!(result&b)){backjumps++;skipped+=choices.length-attempted;return fail(result)}core|=result^b}
   }return fail((mode===2||mode===3)?core|blockers(r):0n)
  }
  if(visit()!==null)return stop("UNKNOWN",{reason:"exhausted without published proof"});
  let mask=0n,seen=0n;for(const v of globalWitness??chosen){pay(W);ck(!(seen&P.cols[v]),"original overlap");seen|=P.cols[v];mask|=1n<<BigInt(v)}ck(seen===(1n<<BigInt(R))-1n,"original cover");
  return stop("WITNESS",{witness:String(mask)})
 }catch(e){if(e==="budget")return stop("UNKNOWN");throw e}
}
function differential(L){
 let seed=1592,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let o={cases:0,positive:0,negative:0,assignments:0,nodes:0,caps:0,refused:0};
 for(let t=0;t<350;t++){
  let R=1+rnd(7),V=1+rnd(10),cols=Array.from({length:V},()=>BigInt(1+rnd((1<<R)-1))),rows=Array.from({length:R},(_,r)=>Array.from({length:V},(_,v)=>v+1).filter(v=>cols[v-1]&(1n<<BigInt(r))));
  if(rows.some(r=>!r.length))continue;
  let P={status:"ADMITTED",rows,cols,ids:cols.map((_,v)=>v+1)},want=false,all=(1n<<BigInt(R))-1n;
  for(let x=0n;x<1n<<BigInt(V);x++){let s=0n,ok=true;for(let v=0;v<V;v++)if(x&(1n<<BigInt(v))){if(s&cols[v])ok=false;s|=cols[v]}if(ok&&s===all)want=true;o.assignments++}
  let z=sparseReopen(P,1000000,1590369,true);ck((z.status==="WITNESS")===want,"exhaustive source truth");
  if(want){ck(sparseReopen(P,z.work-1,1590369,true).status==="UNKNOWN","short cap");ck(sparseReopen(P,z.work,1590369,true).witness===z.witness,"exact cap");o.caps++;o.positive++}else{ck(z.reason==="exhausted without published proof","complete diagnostic only");o.negative++}
  ck(sparseReopen(P,0).status==="UNKNOWN","zero cap");o.refused++;o.nodes+=z.nodes;o.cases++
 }return o
}
function coreCampaign(){
 let seed=1602,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let o={cases:0,positive:0,negative:0,assignments:0,coreNodes:0,cacheNodes:0,checks:0,cacheHits:0,capPairs:0};
 for(let t=0;t<350;t++){
  let R=1+rnd(7),V=1+rnd(10),cols=Array.from({length:V},()=>BigInt(1+rnd((1<<R)-1))),rows=Array.from({length:R},(_,r)=>Array.from({length:V},(_,v)=>v+1).filter(v=>cols[v-1]&(1n<<BigInt(r))));if(rows.some(r=>!r.length))continue;
  let P={status:"ADMITTED",rows,cols,ids:cols.map((_,v)=>v+1)},want=false,all=(1n<<BigInt(R))-1n;
  for(let x=0n;x<1n<<BigInt(V);x++){let s=0n,ok=true;for(let v=0;v<V;v++)if(x&(1n<<BigInt(v))){if(s&cols[v]){ok=false;break}s|=cols[v]}if(ok&&s===all)want=true;o.assignments++}
  for(const mode of [1,2,3]){
   let z=sparseReopen(P,20000000,1590369,true,mode);ck((z.status==="WITNESS")===want&&(want||z.reason==="exhausted without published proof"),"original exhaustive truth");
   if(want){ck(sparseReopen(P,z.work-1,1590369,true,mode).status==="UNKNOWN","short cap");ck(sparseReopen(P,z.work,1590369,true,mode).witness===z.witness,"exact cap");o.capPairs++}
   if(mode===2)o.coreNodes+=z.nodes;if(mode===3){o.cacheNodes+=z.nodes;o.cacheHits+=z.hits}o.checks++
  }
  o.cases++;o[want?"positive":"negative"]++
 }return o
}
function phaseCampaign(){
 let seed=1612,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let o={cases:0,positive:0,negative:0,assignments:0,caps:0,phaseCalls:0,phaseOdd:0,phaseOverlap:0,phaseForced:0,cycles:[]};
 function test(R,cols){
  let V=cols.length,rows=Array.from({length:R},(_,r)=>Array.from({length:V},(_,v)=>v+1).filter(v=>cols[v-1]&(1n<<BigInt(r))));if(rows.some(r=>!r.length))return;
  let P={status:"ADMITTED",rows,cols,ids:cols.map((_,v)=>v+1)},want=false,all=(1n<<BigInt(R))-1n;
  for(let x=0n;x<1n<<BigInt(V);x++){let s=0n,ok=true;for(let v=0;v<V;v++)if(x&(1n<<BigInt(v))){if(s&cols[v]){ok=false;break}s|=cols[v]}if(ok&&s===all)want=true;o.assignments++}
  let a=sparseReopen(P,20000000,1590369,true,0),z=sparseReopen(P,20000000,1590369,true,4);
  ck((a.status==="WITNESS")===want&&(z.status==="WITNESS")===want,"original phase truth");
  if(!want)ck(a.reason==="exhausted without published proof"&&z.reason===a.reason,"no incomplete negative");
  if(want){ck(sparseReopen(P,z.work-1,1590369,true,4).status==="UNKNOWN","short cap");ck(sparseReopen(P,z.work,1590369,true,4).witness===z.witness,"exact cap");o.caps++}
  o.cases++;o[want?"positive":"negative"]++;for(const k of ["phaseCalls","phaseOdd","phaseOverlap","phaseForced"])o[k]+=z[k]
 }
 for(let t=0;t<450;t++){let R=1+rnd(8),V=1+rnd(11),cols=Array.from({length:V},()=>BigInt(1+rnd((1<<R)-1)));test(R,cols)}
 for(let n=3;n<=10;n++){let cols=Array.from({length:n},(_,v)=>(1n<<BigInt(v))|(1n<<BigInt((v+n-1)%n)));test(n,cols);let P={status:"ADMITTED",rows:cols.map((_,r)=>[r+1,(r+1)%n+1]),cols,ids:cols.map((_,v)=>v+1)};let a=sparseReopen(P,1000000),z=sparseReopen(P,1000000,1590369,false,4);o.cycles.push({n,base:a.nodes,phase:z.nodes,status:z.status})}
 // Four-cycle plus a crossing degree-two row gives an odd obstruction.
 test(5,[25n,3n,22n,12n]);
 // The degree-three crossing row is NOT a signed graph edge.
 // Its same-phase double incidence eliminates the a,c orientation.
 const cross=[25n,3n,22n,12n,48n,32n];test(6,cross);
 const cp={status:"ADMITTED",cols:cross,ids:[1,2,3,4,5,6],rows:[[1,2],[2,3],[3,4],[1,4],[1,3,5],[5,6]]};
 let hits=0;for(let seed of [1,2,3,4,5,6,7,8,9,10,1590369]){let z=sparseReopen(cp,1000000,seed,true,4);ck(z.status==="WITNESS"&&BigInt(z.witness)===26n,"crossing orientation lift");hits+=z.phaseOverlap}
 ck(hits>0,"explicit crossing orientation rejection");o.crossingOverlap=hits;
 return o
}
function jointCampaign(){
 let seed=1622,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},o={cases:0,positive:0,negative:0,assignments:0,caps:0,probes:0,drops:0,forced:0,dead:0,rounds:0};
 function test(R,cols){let V=cols.length,rows=Array.from({length:R},(_,r)=>Array.from({length:V},(_,v)=>v+1).filter(v=>cols[v-1]&(1n<<BigInt(r))));if(rows.some(r=>!r.length))return;
 let P={status:"ADMITTED",rows,cols,ids:cols.map((_,v)=>v+1)},want=false,all=(1n<<BigInt(R))-1n;
 for(let x=0n;x<1n<<BigInt(V);x++){let s=0n,ok=true;for(let v=0;v<V;v++)if(x>>BigInt(v)&1n){if(s&cols[v]){ok=false;break}s|=cols[v]}if(ok&&s===all)want=true;o.assignments++}
 let z=sparseReopen(P,30000000,1590369,true,5);ck((z.status==="WITNESS")===want&& (want||z.reason==="exhausted without published proof"),"joint original truth");
 if(want){ck(sparseReopen(P,z.work-1,1590369,true,5).status==="UNKNOWN","short");ck(sparseReopen(P,z.work,1590369,true,5).witness===z.witness,"exact");o.caps++}
 o.cases++;o[want?"positive":"negative"]++;o.probes+=z.jointCalls;o.drops+=z.jointDrops;o.forced+=z.jointForced;o.dead+=z.jointDead;o.rounds+=z.jointRounds;
 return P}
 for(let t=0;t<300;t++){let R=1+rnd(8),V=1+rnd(11);test(R,Array.from({length:V},()=>BigInt(1+rnd((1<<R)-1))))}
 function fromRows(rows,V){let cols=Array(V).fill(0n);rows.forEach((a,r)=>a.forEach(v=>cols[v]|=1n<<BigInt(r)));return test(rows.length,cols)}
 let P=fromRows([[0,1],[1,2],[2,3],[3,0],[4,5],[6,7],[8,9],[0,2,4],[4,6,8]],10);
 let a=sparseReopen(P,1000000,1590369,false,4),b=sparseReopen(P,1000000,1590369,false,5);
 ck(a.status==="WITNESS"&&b.status==="WITNESS"&&BigInt(b.witness)===666n,"joint cascade");
 o.cascade={base:a,joint:b};return o
}
function dirtyCampaign(){
 let seed=1632,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},o={cases:0,positive:0,negative:0,assignments:0,caps:0,nodes:0,batches:0,dirty:0,units:0,contradictions:0};
 function test(R,cols){let V=cols.length,rows=Array.from({length:R},(_,r)=>Array.from({length:V},(_,v)=>v+1).filter(v=>cols[v-1]&(1n<<BigInt(r))));if(rows.some(r=>!r.length))return;
 let P={status:"ADMITTED",rows,cols,ids:cols.map((_,v)=>v+1)},want=false,all=(1n<<BigInt(R))-1n;
 for(let x=0n;x<1n<<BigInt(V);x++){let s=0n,ok=true;for(let v=0;v<V;v++)if(x>>BigInt(v)&1n){if(s&cols[v]){ok=false;break}s|=cols[v]}if(ok&&s===all)want=true;o.assignments++}
 let a=sparseReopen(P,30000000,1590369,true,4),z=sparseReopen(P,30000000,1590369,true,7);ck((a.status==="WITNESS")===want&&(z.status==="WITNESS")===want&&(want||z.reason==="exhausted without published proof"),"dirty original truth");
 if(want){ck(sparseReopen(P,z.work-1,1590369,true,7).status==="UNKNOWN","short");ck(sparseReopen(P,z.work,1590369,true,7).witness===z.witness,"exact");o.caps++}
 o.cases++;o[want?"positive":"negative"]++;o.nodes+=z.nodes;o.batches+=z.batchCommits;o.dirty+=z.dirtyRows;o.units+=z.unitForced;o.contradictions+=z.unitDead
 }
 for(let t=0;t<500;t++){let R=1+rnd(9),V=1+rnd(11);test(R,Array.from({length:V},()=>BigInt(1+rnd((1<<R)-1))))}
 for(let n=3;n<=10;n++)test(n,Array.from({length:n},(_,v)=>(1n<<BigInt(v))|(1n<<BigInt((v+n-1)%n))));
 test(6,[25n,3n,22n,12n,48n,32n]);return o
}
function signedTrailCampaign(){
 let seed=1642,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},o={cases:0,positive:0,negative:0,assignments:0,caps:0,checks:0,eagerAdds:0,deferredAdds:0,eagerUndo:0,deferredUndo:0,indexedMin:0,indexFallback:0};
 function test(R,cols){let V=cols.length,rows=Array.from({length:R},(_,r)=>Array.from({length:V},(_,v)=>v+1).filter(v=>cols[v-1]&(1n<<BigInt(r))));if(rows.some(r=>!r.length))return;
 let P={status:"ADMITTED",rows,cols,ids:cols.map((_,v)=>v+1)},want=false,all=(1n<<BigInt(R))-1n;
 for(let x=0n;x<1n<<BigInt(V);x++){let s=0n,ok=true;for(let v=0;v<V;v++)if(x>>BigInt(v)&1n){if(s&cols[v]){ok=false;break}s|=cols[v]}if(ok&&s===all)want=true;o.assignments++}
 for(let mode of [7,8,9,10]){let z=sparseReopen(P,30000000,1590369,true,mode);ck((z.status==="WITNESS")===want&&(want||z.reason==="exhausted without published proof"),"signed trail original truth");
 if(want){ck(sparseReopen(P,z.work-1,1590369,true,mode).status==="UNKNOWN","short");ck(sparseReopen(P,z.work,1590369,true,mode).witness===z.witness,"exact");o.caps++}
 if(mode===8){o.eagerAdds+=z.edgeAdds;o.eagerUndo+=z.edgeUndo}if(mode===9){o.deferredAdds+=z.edgeAdds;o.deferredUndo+=z.edgeUndo}if(mode===10){o.indexedMin+=z.indexedMin;o.indexFallback+=z.indexFallback}o.checks++}
 o.cases++;o[want?"positive":"negative"]++;
 }
 for(let t=0;t<400;t++){let R=1+rnd(9),V=1+rnd(11);test(R,Array.from({length:V},()=>BigInt(1+rnd((1<<R)-1))))}
 for(let n=3;n<=10;n++)test(n,Array.from({length:n},(_,v)=>(1n<<BigInt(v))|(1n<<BigInt((v+n-1)%n))));
 test(6,[25n,3n,22n,12n,48n,32n]);return o
}
function fixtureSources(){
 // Same algorithm/seed and all six ordered source fixtures as the
 // original cutModularCampaign dense generator. No planted mask retained.
 let seed=1342026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const cases=[];for(let k of [40,48,64])for(let t=0;t<2;t++){
  let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};
  for(let i=0;i<k;i++)add([i,k+i,2*k+i]);while(T.length<6*k)add([rnd(k),k+rnd(k),2*k+rnd(k)]);
  for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
  const C=Array.from({length:3*k},()=>[]);for(let j=0;j<T.length;j++)for(let v of T[j])C[v].push(j+1);
  let F=[[1]];for(let R of C){let c=[-1,...R.map(l=>l+1)];F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  cases.push({k,t,n:T.length+1,F})
 }return cases
}
function normalize(n,F,cap=Infinity){
 let H=F.map(c=>c.slice()),fixed=new Map(),work=0;const pay=k=>{if(k>cap-work)throw 'budget';work+=k};
 for(;;){let units=H.filter(c=>{pay(1+c.length);return c.length===1});
  if(!units.length)return {H,fixed,work};
  for(const [l] of units){let v=Math.abs(l),b=l>0;ck(!fixed.has(v)||fixed.get(v)===b,"conflict");fixed.set(v,b)}
  H=H.flatMap(c=>{pay(1+c.length);if(c.some(l=>fixed.has(Math.abs(l))&&fixed.get(Math.abs(l))===(l>0)))return [];let a=c.filter(l=>!fixed.has(Math.abs(l)));ck(a.length,"unit contradiction");return [a]})
 }
}
function originalWitness(n,F,cap,L,dualOptions=null){
 if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(cap)||cap<0)throw Error("original bounds");
 let work=0,stats={};
 const pay=(k=1)=>{if(!Number.isSafeInteger(k)||k<0)throw Error("original charge");if(k>cap-work)throw "budget";work+=k};
 const stop=(status,extra={})=>({status,work,...stats,...extra});
 try{
  pay(1+n);for(const c of F){if(!Array.isArray(c))throw Error("original clause");pay(1+c.length);if(c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>n))throw Error("original literal")}
  // Keep exact input/replay bills separate from original solver work.
  const replay=1+n+F.reduce((a,c)=>a+1+c.length,0);
  let norm;
  try{norm=normalize(n,F,cap-work)}catch(e){if(e==="budget")throw e;if(e instanceof Error&&["conflict","unit contradiction"].includes(e.message)){work=cap;return stop("UNKNOWN",{reason:"unit contradiction not published"})}throw e}
  pay(norm.work);stats.normalization=norm.work;
  const x=Array(n).fill(0);for(const [i,b] of norm.fixed)x[i-1]=Number(b);
  if(norm.H.length){
   const P=L.pullExactOne(n,norm.H,cap-work);pay(P.work);stats.ingress=P.work;
   if(P.status!=="ADMITTED")return stop("UNKNOWN",{reason:P.reason??"unsupported exact-one ingress"});
   if(replay>cap-work)throw "budget";
   const z=sparseReopen(P,cap-work-replay,1590369,false,10,24,dualOptions);pay(z.work);
   stats.search=z.work;stats.nodes=z.nodes;stats.rootWitness=z.dualRootWitness??0;stats.exchangeCalls=z.exchangeCalls??0;stats.exchangeMoves=z.exchangeMoves??0;stats.exchangeWitness=z.exchangeWitness??0;stats.exchangeWork=z.exchangeWork??0;stats.exchangeNeutralMoves=z.exchangeNeutralMoves??0;stats.exchangeNeutralProbes=z.exchangeNeutralProbes??0;stats.defectCalls=z.defectCalls??0;stats.defectMoves=z.defectMoves??0;stats.defectRecolourMoves=z.defectRecolourMoves??0;stats.defectLongMoves=z.defectLongMoves??0;stats.defectMaxLength=z.defectMaxLength??0;stats.defectWork=z.defectWork??0;stats.hallCalls=z.hallCalls??0;stats.hallCuts=z.hallCuts??0;stats.hallBarriers=z.hallBarriers??0;stats.hallCrossings=z.hallCrossings??0;stats.pairFallbacks=z.pairFallbacks??0;stats.pairBarriers=z.pairBarriers??0;
   if(z.status!=="WITNESS")return stop("UNKNOWN",{reason:z.reason??"no published original witness"});
   const w=BigInt(z.witness);for(let i=0;i<P.ids.length;i++)x[P.ids[i]-1]=Number(w>>BigInt(i)&1n);
  }
  pay(replay);stats.replay=replay;
  if(!F.every(c=>c.some(l=>x[Math.abs(l)-1]===Number(l>0))))throw Error("original replay failed");
  return stop("WITNESS",{witness:x});
 }catch(e){if(e==="budget"){work=cap;return stop("UNKNOWN",{reason:"budget"})}throw e}
}
function campaign(K,L,options={}){
 const out=[];for(const a of fixtureSources()){
  const {H,fixed,work}=normalize(a.n,a.F),P=L.pullExactOne(a.n,H,10000000);
  if(P.status!=="ADMITTED"){out.push({k:a.k,t:a.t,status:P.status,reason:P.reason});continue}
  const r=options.sparse?sparseReopen(P,80000000):repair(P,30000000,1590369,options);if(r.status==="WITNESS"){let x=0n;for(const [v,b] of fixed)if(b)x|=1n<<BigInt(v-1);for(let i=0;i<P.ids.length;i++)if(BigInt(r.witness)>>BigInt(i)&1n)x|=1n<<BigInt(P.ids[i]-1);ck(K.valid(a.F,x),"full original CNF")}
  out.push({k:a.k,t:a.t,n:a.n,clauses:a.F.length,normalization:work,ingress:P.work,...r,witness:undefined})
 }return out
}
function originalCredit(n,F,cap,L,saved=null){
 if(!Number.isSafeInteger(n)||n<0||!Number.isSafeInteger(cap)||cap<0)throw RangeError("original credit bounds");
 let work=0;const pay=(x=1)=>{if(!Number.isSafeInteger(x)||x<0)throw Error("original credit charge");if(x>cap-work)throw "budget";work+=x};
 try{
  pay(1+n);
  const source=F.map(c=>{pay(1+c.length);if(!Array.isArray(c)||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>n))throw Error("original credit literal");return c.slice()});
  if(saved){
   if(saved.version!==1||saved.n!==n||!Array.isArray(saved.F)||saved.F.length!==source.length)throw Error("original credit source identity");
   for(let i=0;i<source.length;i++){let c=source[i],d=saved.F[i];pay(1+c.length);if(!Array.isArray(d)||c.length!==d.length||c.some((v,j)=>v!==d[j]))throw Error("original credit source identity")}
  }
  let N;
  try{N=normalize(n,source,cap-work)}catch(e){if(e instanceof Error&&["conflict","unit contradiction"].includes(e.message))return {status:"UNKNOWN",work:cap,reason:"unit contradiction not published"};throw e}
  pay(N.work);if(!N.H.length)return {status:"UNKNOWN",work,reason:"no retained exact-one owner"};
  const P=L.pullExactOne(n,N.H,cap-work);pay(P.work);if(P.status!=="ADMITTED")return {status:"UNKNOWN",work,reason:P.reason??"unsupported exact-one ingress"};
  const ids=P.ids.slice(),slot=new Map(ids.map((v,i)=>[v,i]));pay(1+ids.length);
  if(saved){if(!Array.isArray(saved.ids)||saved.ids.length!==ids.length)throw Error("original credit owner identity");for(let i=0;i<ids.length;i++){pay();if(ids[i]!==saved.ids[i])throw Error("original credit owner identity")}}
  const arc=L.liveFold(P.rows.length,P.cols,cap-work,{history:true,order:"retire",maxStates:4096});pay(arc.work);
  if(arc.status!=="WITNESS")return {status:"UNKNOWN",work,reason:arc.status==="EMPTY"?"scoped empty archive not published":arc.reason??"archive cap"};
  const verify=(got,charge)=>{
   charge(1+n);const x=Array(n).fill(0);
   for(const [i,b] of N.fixed){charge();x[i-1]=Number(b)}
   for(const j of got.chosen){charge();x[ids[j]-1]=1}
   for(const c of source){charge(1+c.length);if(!c.some(l=>x[Math.abs(l)-1]===Number(l>0)))throw Error("original credit CNF replay")}
   return x
  };
  const bank=L.historyCredit(P.rows.length,P.cols,arc.history,cap-work,saved?.bank??null,verify);pay(bank.work);
  if(bank.status!=="VERIFIED")return {status:"UNKNOWN",work,reason:"credit bank admission"};
  function update(delta,allowance,commit){
   if(!Number.isSafeInteger(allowance)||allowance<0||!Array.isArray(delta))throw RangeError("original credit query");
   let used=0,local=[];
   for(const e of delta){if(used+2>allowance)return {status:"UNKNOWN",work:used,committed:false};used+=2;const j=slot.get(e.column);
    if(j===undefined)return {status:"UNKNOWN",work:used,committed:false,reason:"not a retained original owner"};local.push({...e,column:j})}
   const got=bank[commit?"observe":"candidate"](local,allowance-used);return {...got,work:got.work+used}
  }
  return {status:"VERIFIED",work,ids:ids.slice(),rows:bank.rows,arcs:bank.arcs,
   observe(delta,allowance){return update(delta,allowance,true)},
   candidate(delta,allowance){return update(delta,allowance,false)},
   checkpoint(){return {version:1,n,F:source.map(c=>c.slice()),ids:ids.slice(),bank:bank.checkpoint()}}
  }
 }catch(e){if(e==="budget")return {status:"UNKNOWN",work,reason:"budget"};throw e}
}
module.exports={originalCredit,originalWitness,repair,sparseReopen,phaseQuotient,splitPort,separatorPort,differential,coreCampaign,phaseCampaign,jointCampaign,dirtyCampaign,signedTrailCampaign,fixtureSources,normalize,campaign};
if(require.main===module&&process.argv.includes('--original-witness')){
 const q=JSON.parse(require('fs').readFileSync(0,'utf8'));
 console.log(JSON.stringify(originalWitness(q.n,q.F,q.cap,require('./check_pnp_ndim_boundary_fabric_20261210.js'),q.hallExchange?{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64,defect:true,hall:true},maxRows:0,period:1,probes:1,retain:0}:q.collectiveExchange?{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64,defect:true},maxRows:0,period:1,probes:1,retain:0}:q.delayedRoot?{rootAfter:128,maxRows:0,period:1,probes:1,retain:0}:null)));
}else if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_ndim_boundary_fabric_20261210.js"),{reopen:process.argv.includes('--reopen'),sparse:process.argv.includes('--sparse')}),null,2));
