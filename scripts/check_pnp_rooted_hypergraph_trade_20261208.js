'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Original signed exact-one row extraction and rooted exchange; bounded monotone flip search, no polynomial success claim.
function hyperTrade(K,n,Q,cap,opts={}){
 const B=new K.Work(cap),stats={rows:0,maxDegree:0,nodes:0,probes:0,forced:0,rollbacks:0,moves:0,changed:0,maxTrade:0,checks:0,best:null},done=(status,more={})=>({status,work:cap-B.left,stats,...more}),ck=(b,m)=>{if(!b)throw Error(m)};
 try{
 const F=Q.F.slice(),fixed=new Int8Array(n+1).fill(-1);
 B.pay(n+1+F.length);
 if(opts.interval){let {x,A,S}=opts.interval,all=(1n<<BigInt(n))-1n;ck([x,A,S].every(v=>typeof v==="bigint"&&v>=0n&&v<=all)&&(A&S)===A,"interval");for(let v=1;v<=n;v++){B.pay(n+1);let b=1n<<BigInt(v-1);if((A&b)||!(S&b))F.push([(x^A)&b?v:-v])}}
 let H=[];for(let c of F){B.pay(1+c.length*c.length);ck(c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n),"literal");let a=[...new Set(c)];if(!a.some(l=>a.includes(-l)))H.push(a)}
 for(;;){let changed=false,G=[];for(let c of H){B.pay(1+c.length);let a=[],pass=false;for(let l of c){let f=fixed[Math.abs(l)];if(f<0)a.push(l);else if(f===Number(l>0))pass=true}if(pass)continue;if(!a.length)return done("UNKNOWN",{reason:"unit conflict"});if(a.length===1){let l=a[0],v=Math.abs(l);if(fixed[v]<0){fixed[v]=Number(l>0);changed=true}else if(fixed[v]!==Number(l>0))return done("UNKNOWN",{reason:"unit conflict"})}G.push(a)}H=G;if(!changed)break}
 // §154: positive-only compact exact-one ingress. Preserve original
 // signed source and fixed/free fibres; refuse to existing solver on
 // any unowned clause, missing support, or budget/state exhaustion.
 if(opts.cover&&opts.coverCompactIngress&&!opts.coverSnapshot&&!opts.coverAudit&&!opts.coverSnapshotAudit){
  const cap=opts.coverCompactIngress;if(!Number.isSafeInteger(cap)||cap<1)throw Error("compact ingress cap");
  const L=require('./check_pnp_ndim_boundary_fabric_20261210.js'),start=B.left;
  const P=L.pullExactOne(n,H,Math.min(cap,Math.floor(B.left/4)));B.pay(P.work);
  stats.coverCompactIngress={status:P.status,work:P.work,pairs:P.pairs,reason:P.reason};
  if(P.status==="ADMITTED"){
   const allowance=Math.min(opts.coverLiveFrontier??cap,Math.floor(B.left*3/4));
   let z=null;
   if(opts.coverSparseReopen&&opts.coverFirst&&!opts.coverLiveHistory){
    const cap=opts.coverSparseReopen;if(!Number.isSafeInteger(cap)||cap<1)throw Error("sparse reopen cap");
    const R=require('./check_pnp_owner_partition_repair_20261210.js');
    const q=R.sparseReopen(P,Math.min(cap,allowance));B.pay(q.work);stats.coverSparseReopen=q;
    if(q.status==="WITNESS")z=q;
   }
   if(!z){z=L.liveFold(P.rows.length,P.cols,Math.min(allowance,Math.floor(B.left*3/4)),{order:opts.coverLiveRetire?"retire":opts.coverLiveGreedy?"greedy":"natural",history:!!opts.coverLiveHistory,first:!!opts.coverFirst,demand:!!opts.coverLiveDemand,maxStates:opts.coverLiveStates??4096});
   B.pay(z.work);stats.coverLiveFrontier=z;}
   if(z.status==="WITNESS"){
    const W=1+Math.ceil(n/32),selected=BigInt(z.witness),active=new Set(P.ids);let x=0n,free=[],fixedBits=[];
    for(let i=0;i<P.ids.length;i++){B.pay(W);if(selected>>BigInt(i)&1n)x|=1n<<BigInt(P.ids[i]-1)}
    for(let v=1;v<=n;v++){B.pay(W);if(fixed[v]>=0){fixedBits.push([v,fixed[v]]);if(fixed[v])x|=1n<<BigInt(v-1)}else if(!active.has(v))free.push(v)}
    B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(K.valid(F,x),"compact original witness");
    B.pay(W+free.length);stats.coverCount=opts.coverFirst?null:String(BigInt(z.count)<<BigInt(free.length));
    stats.coverCompactIngress.total=start-B.left;
    if(z.history){B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));stats.coverLiveHistoryScope={version:1,originalVariables:n,columns:P.ids,rows:P.rows,fixed:fixedBits,free,originalClauses:F.map(c=>c.slice())}}
    return done("WITNESS",{witness:String(x)})
   }
  }
 }
 const key=c=>c.slice().sort((a,b)=>a-b).join(","),D=new Map();for(let c of H){B.pay(1+c.length*c.length);D.set(key(c),c)}
 let scopes=[],cert=new Set(),inc=Array.from({length:n+1},()=>[]),phase=new Int8Array(n+1).fill(-1);
 for(let [k,c] of D){B.pay(1+c.length*c.length);if(c.length<2||(!opts.quotient&&c.length>8))continue;let yes=true,keys=[k];for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){B.pay();let p=key([-c[i],-c[j]]);if(!D.has(p))yes=false;keys.push(p)}if(!yes)continue;let j=scopes.length;scopes.push(c);for(let p of keys){B.pay();cert.add(p)}for(let l of c){B.pay();let v=Math.abs(l);inc[v].push([j,Math.sign(l)]);if(phase[v]<0)phase[v]=Number(l>0)}}
 stats.rows=scopes.length;if(!scopes.length&&!opts.quotient)return done("UNKNOWN",{reason:"no scopes"});for(let a of inc){B.pay();stats.maxDegree=Math.max(stats.maxDegree,a.length)}
 let cross=H.filter(c=>{B.pay(1+c.length*c.length);return !cert.has(key(c))}),occ=Array.from({length:n+1},()=>[]);
 for(let j=0;j<cross.length;j++)for(let l of cross[j]){B.pay();occ[Math.abs(l)].push([j,Math.sign(l)])}
 if(opts.cover){const z=coverObstruction(K,n,H,scopes,fixed,B,stats,opts);if(!z.y)return done("UNKNOWN",{reason:z.reason});let x=0n;for(let v=1;v<=n;v++){B.pay(n+1);if(z.y[v])x|=1n<<BigInt(v-1)}B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(K.valid(F,x),"cover original witness");if(stats.coverLiveHistoryScope){B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));stats.coverLiveHistoryScope.originalClauses=F.map(c=>c.slice())}return done("WITNESS",{witness:String(x)})}
 if((opts.coverWeld||opts.coverMonitor)&&opts.quotient){
  const clauses=[],masks=[],seen=new Set(),cap=Math.min(10000000,Math.floor(B.left/8)),P=new K.Work(cap),st={};
  let stop=null;
  try{let z=coverObstruction(K,n,H,scopes,fixed,P,st,{coverCore:true,coverFirst:true,coverTie:true,coverMinCore:true,coverCoreWidth:6,coverMemo:128,coverReplay:true,coverPublish:(mask,W)=>{
    let c=[];for(let t=mask;t;){W.pay(1+Math.ceil(n/32));let z=t&-t;t^=z;c.push(-z.toString(2).length)}W.pay(1+c.length);let key=c.join(",");if(!seen.has(key)){seen.add(key);clauses.push(c);masks.push(mask)}
   }});stop=z.y?"positive prepass":z.reason}
  catch(e){if(!(e instanceof K.Refusal))throw e;stop="bounded prepass"}
  B.pay(cap-P.left);stats.coverWeld={work:cap-P.left,stop,clauses:clauses.length,proofRoots:st.coverProofRoots??0,proofNodes:st.coverProofNodes??0,firstClauses:clauses.slice(0,4)};
  // These verified clauses are consequences of the restricted source.
  // They participate in the residual conjunction before any state merge.
  if(opts.coverMonitor){
   const index=K.supportCoreIndex(n,masks,B,"rare");let support=0n;for(let j=0;j<masks.length;j++){B.pay(1+Math.ceil(n/32));support|=masks[j];index.insert(j)}
   opts={...opts,monitor:{find:x=>index.find(x),cores:masks,support,stats:index.stats}};
  }else for(let c of clauses){B.pay(1+c.length);cross.push(c)}
 }
 if(opts.quotient){const z=quotientFabric(n,scopes,cross,fixed,B,stats,opts);if(!z.y)return done("UNKNOWN",{reason:z.reason});let x=0n;for(let v=1;v<=n;v++){B.pay(n+1);if(z.y[v])x|=1n<<BigInt(v-1)}B.pay(1+n+F.reduce((a,c)=>a+1+c.length*(n+1),0));ck(K.valid(F,x),"quotient original witness");return done("WITNESS",{witness:String(x)})}
 if(opts.chart){const z=binaryFabricChart(K,n,H,scopes,fixed,inc,B,stats,opts,occ);if(!z.y)return done("UNKNOWN",{reason:z.reason});let x=0n;for(let v=1;v<=n;v++){B.pay(n+1);if(z.y[v])x|=1n<<BigInt(v-1)}B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(K.valid(F,x),"chart original witness");return done("WITNESS",{witness:String(x)})}
 let state=130369;for(let c of F)for(let l of c){B.pay();state=(Math.imul(state^l,1664525)+1013904223)>>>0}
 const rnd=k=>{B.pay();state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*k)};
 const y=new Int8Array(n+1),locked=new Uint8Array(n+1),counts=new Int32Array(scopes.length),bad=new Set(),trail=[];
 const truth=l=>y[Math.abs(l)]===Number(l>0);
 let joint=false,jcount=new Int32Array(cross.length),jbad=new Set(),indexed=false;
 const buckets=Array.from({length:n+1},()=>new Set()),choicesById=new Map();
 function refresh(id){
  B.pay();let old=choicesById.get(id);if(old){buckets[old.length].delete(id);choicesById.delete(id)}
  let isRow=id<scopes.length,j=isRow?id:id-scopes.length;
  if(isRow?counts[j]===1:jcount[j]!==0)return;
  let c=isRow?scopes[j]:cross[j];B.pay(1+c.length);
  // For an overfull row, two currently true literals suffice. Prefer
  // locked ones: two locked true literals certify this branch impossible.
  if(isRow&&counts[j]>1){let t=c.filter(truth),a=t.filter(l=>locked[Math.abs(l)]),b=t.filter(l=>!locked[Math.abs(l)]);c=a.concat(b).slice(0,2)}
  let a=c.filter(l=>!locked[Math.abs(l)]).map(Math.abs);
  choicesById.set(id,a);buckets[a.length].add(id)
 }
 function jointInit(){B.pay(1+cross.length);jbad.clear();for(let j=0;j<cross.length;j++){B.pay(1+cross[j].length);jcount[j]=cross[j].filter(truth).length;if(!jcount[j])jbad.add(j)}if(indexed){B.pay(n+1);for(let b of buckets)b.clear();choicesById.clear();for(let j=0;j<scopes.length+cross.length;j++)refresh(j)}}
 function flip(v){B.pay();let d=y[v]?-1:1;y[v]^=1;for(let [j,s] of inc[v]){B.pay();counts[j]+=d*s;if(counts[j]===1)bad.delete(j);else bad.add(j);if(indexed)refresh(j)}if(joint)for(let [j,s] of occ[v]){B.pay();jcount[j]+=d*s;if(jcount[j])jbad.delete(j);else jbad.add(j);if(indexed)refresh(scopes.length+j)}}
 function push(v){ck(!locked[v],"fresh flip");locked[v]=1;trail.push(v);flip(v)}
 function undo(mark){while(trail.length>mark){let v=trail.pop();locked[v]=0;flip(v);stats.rollbacks++}}
 function begin(){B.pay(n+1);locked.fill(0);trail.length=0;for(let v=1;v<=n;v++)if(fixed[v]>=0)locked[v]=1}
 function init(r){B.pay(n+1+scopes.length);bad.clear();for(let v=1;v<=n;v++)y[v]=fixed[v]>=0?fixed[v]:phase[v]>=0?(r?rnd(2):1-phase[v]):(r?rnd(2):0);
 for(let j=0;j<scopes.length;j++){let c=scopes[j];B.pay(1+c.length);counts[j]=c.filter(truth).length;if(counts[j]!==1)bad.add(j)}begin()}
 // Monotone support search: each new flip is locked; exact alternatives
 // cover every feasible descendant. Bound is on nodes, not claimed complete.
 let allowance=0;
 function repair(){
  let mark=trail.length;
  for(;;){B.pay();if(!bad.size&&(!joint||!jbad.size))return true;if(allowance--<=0){undo(mark);return false}stats.nodes++;
   // Select first broken row, avoiding a global scan per propagation.
   let a=null;
   if(!joint){let j=bad.values().next().value,c=scopes[j];B.pay(1+c.length);a=(counts[j]===0?c:c.filter(truth).slice(0,2)).filter(l=>!locked[Math.abs(l)]).map(Math.abs)}
   else if(indexed){for(let k=0;k<=n;k++){B.pay();if(buckets[k].size){a=choicesById.get(buckets[k].values().next().value);break}}ck(a!==null,"indexed joint conflict")}
   else{
    // Choose a narrow live obstruction across both carriers. Any
    // candidate endpoint extending the locked flip prefix must hit it.
    const consider=c=>{B.pay(1+c.length);let b=c.filter(l=>!locked[Math.abs(l)]).map(Math.abs);if(a===null||b.length<a.length)a=b};
    for(let j of bad){B.pay();let c=scopes[j];consider(counts[j]===0?c:c.filter(truth).slice(0,2));if(a.length===0)break}
    if(a===null||a.length>0)for(let j of jbad){B.pay();consider(cross[j]);if(a.length===0)break}
    ck(a!==null,"joint conflict");
   }
   if(!a.length){undo(mark);return false}
   if(a.length===1){push(a[0]);stats.forced++;continue}
   // Prefer additions in source order in initialization; no supplied plant.
   let start=trail.length;for(let v of a){push(v);if(repair())return true;undo(start);if(allowance<=0)break}undo(mark);return false
  }
 }
 function audit(){for(let j=0;j<scopes.length;j++){B.pay(1+scopes[j].length);ck(scopes[j].filter(truth).length===1,"conservation")}stats.checks++}
 function endpoint(){let x=0n;for(let v=1;v<=n;v++){B.pay(n+1);if(y[v])x|=1n<<BigInt(v-1)}B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(K.valid(F,x),"original witness");return done("WITNESS",{witness:String(x)})}
 for(let r=0;r<4;r++){joint=!!opts.joint;indexed=joint&&!!opts.indexed;init(r);if(joint)jointInit();allowance=opts.nodeCap??(8*(n+scopes.length+1));if(!repair())continue;if(opts.audit)audit();if(joint){ck(!jbad.size,"joint endpoint");stats.maxTrade=trail.length;return endpoint()}begin();
 let cc=new Int32Array(cross.length),broken=new Set();for(let j=0;j<cross.length;j++){B.pay(1+cross[j].length);cc[j]=cross[j].filter(truth).length;if(!cc[j])broken.add(j)}
 for(let t=0;t<=8*(n+cross.length+1);t++){B.pay();stats.best=Math.min(stats.best??broken.size,broken.size);if(!broken.size)return endpoint();let j=broken.values().next().value,c=cross[j],choices=[],min=Infinity;
  for(let l of c){B.pay();let v=Math.abs(l);if(locked[v])continue;stats.probes++;push(v);allowance=opts.nodeCap??(8*(n+scopes.length+1));if(repair()){
   let delta=new Map();for(let w of trail){B.pay();let d=y[w]?1:-1;for(let [q,s] of occ[w]){B.pay();delta.set(q,(delta.get(q)??0)+d*s)}}
   let score=0;for(let [q,d] of delta){B.pay();score+=Number(cc[q]+d===0)-Number(cc[q]===0)}B.pay(trail.length);choices.push({vars:trail.slice(),delta,score});min=Math.min(min,score)
  }undo(0)}
  if(!choices.length)break;B.pay(choices.length);let best=choices.filter(a=>a.score===min),p=min>=0&&rnd(10)<4?choices[rnd(choices.length)]:best[rnd(best.length)],before=broken.size;
  for(let v of p.vars)flip(v);ck(!bad.size,"exchange exact");for(let [j,d] of p.delta){B.pay();cc[j]+=d;if(cc[j])broken.delete(j);else broken.add(j)}ck(broken.size-before===p.score,"delta");stats.moves++;stats.changed+=p.vars.length;stats.maxTrade=Math.max(stats.maxTrade,p.vars.length);
  if(opts.audit){audit();for(let q=0;q<cross.length;q++){B.pay(1+cross[q].length);ck(cc[q]===cross[q].filter(truth).length,"cross audit")}}
 }
 }return done("UNKNOWN",{reason:"bounded search"})
 }catch(e){if(e instanceof K.Refusal||e instanceof RangeError)return done("UNKNOWN",{reason:"budget or stack"});throw e}
}

function fixture(k,seed,mode="random"){
 let rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},shuffle=a=>{for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a},ids=shuffle(Array.from({length:3*k},(_,i)=>i+2)),p=ids.map(v=>rnd(2)?-v:v),P=i=>p[3*i],Q=i=>p[3*i+1],S=i=>p[3*i+2],n=3*k+1,F=[[1]],scopes=[],plant=1n;
 for(let i=0;i<k;i++)for(let l of [P(i),Q(i),S(i)])if((l>0)===(l===S(i)))plant|=1n<<BigInt(Math.abs(l)-1);
 if(mode==="cycle"){for(let i=0;i<k;i++)scopes.push([P(i),Q(i),S(i)],[P(i),Q(i),S((i+k-1)%k)],[P(i),Q(i),S((i+k-2)%k)])}
 else{for(let layer=0;layer<3;layer++){let a=shuffle(Array.from({length:k},(_,i)=>i)),b=shuffle(Array.from({length:k},(_,i)=>i)),c=shuffle(Array.from({length:k},(_,i)=>i));for(let i=0;i<k;i++)scopes.push([P(a[i]),Q(b[i]),S(c[i])])}}
 for(let c of scopes){F.push([-1,...c]);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-1,-c[i],-c[j]])}
 if(mode==="cycle")F.push([-1,S(0),S(Math.floor(k/3)),S(Math.floor(2*k/3))]);else for(let j=0;j<4*k;j++){let c=[];while(c.length<3){let v=2+rnd(n-1);if(!c.some(l=>Math.abs(l)===v))c.push(rnd(2)?v:-v)}if(c.some(l=>Boolean(plant&(1n<<BigInt(Math.abs(l)-1)))===(l>0)))F.push([-1,...c])}
 return {n,F,plant}
}

function campaign(K,A,S,E){
 let rows=[],small=0,points=0,smallWitness=0,ck=(b,m)=>{if(!b)throw Error(m)};
 for(let mode of ["cycle","random"])for(let k of [3,4])for(let t=0;t<8;t++){let {n,F,plant}=fixture(k,130369+k*100+t,mode),Q=K.productiveSource(n,F,0n,new K.Work(10000000)),z=hyperTrade(K,n,Q,1000000,{audit:true});ck(Q.defect===1&&K.valid(F,plant),"source");let count=0;for(let y=0n;y<1n<<BigInt(n);y++){points++;if(K.valid(F,y))count++}ck(count>0,"inhabited");if(z.status==="WITNESS"){ck(K.valid(F,BigInt(z.witness)),"small");smallWitness++}small++}
 for(let mode of ["cycle","random"])for(let k of [16,32,64,96,128])for(let t=0;t<3;t++){let {n,F,plant}=fixture(k,130369+k*100+t,mode),Q=K.productiveSource(n,F,0n,new K.Work(100000000)),z=hyperTrade(K,n,Q,1000000,{audit:true}),a=A.fibreWalk(K,n,Q,1000000),s=S.signedOneAcquire(n,Q.F,{work:1000000}),e=E.exchange(K,n,Q,1000000),w=K.unitGeometrySolve(n,Q.F,1000000,"watched");ck(Q.defect===1&&K.valid(F,plant),"plant");for(let u of [z,a,e,w])if(u.status==="WITNESS")ck(K.valid(F,BigInt(u.witness)),"original");if(s.status==="WITNESS")ck(F.every(c=>c.some(l=>s.model[Math.abs(l)-1]===Number(l>0))),"modular");rows.push({mode,k,t,n,F,plant:String(plant),trade:z,fibre:{status:a.status,work:a.work},matching:{status:e.status,work:e.work},modular:{status:s.status,work:s.work},watched:{status:w.status,work:w.work}})}
 return {small,smallWitness,points,rows}
}
function jointCampaign(K,indexed=false){
 let rows=[],small=0,smallWitness=0;
 for(let mode of ["cycle","random"])for(let k of [3,4])for(let t=0;t<8;t++){let {n,F}=fixture(k,130369+k*100+t,mode),Q=K.productiveSource(n,F,0n,new K.Work(10000000)),z=hyperTrade(K,n,Q,1000000,{joint:true,indexed,audit:true});if(z.status==="WITNESS"){if(!K.valid(F,BigInt(z.witness)))throw Error("small");smallWitness++}small++}
 for(let mode of ["cycle","random"])for(let k of [16,32,64,96,128])for(let t=0;t<3;t++){let {n,F}=fixture(k,130369+k*100+t,mode),Q=K.productiveSource(n,F,0n,new K.Work(100000000)),z=hyperTrade(K,n,Q,1000000,{joint:true,indexed,audit:true});if(z.status==="WITNESS"&&!K.valid(F,BigInt(z.witness)))throw Error("joint witness");rows.push({mode,k,t,n,result:z})}
 return {small,smallWitness,rows}
}
function intervalCampaign(K){
 let seed=130987,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},cases=0,inhabited=0,witness=0,points=0,refused=0,rows=[];
 for(let mode of ["cycle","random"])for(let k of [3,4])for(let t=0;t<12;t++){let {n,F,plant}=fixture(k,130987+k*100+t,mode),Q=K.productiveSource(n,F,0n,new K.Work(10000000)),all=(1n<<BigInt(n))-1n,A=0n,S=all;for(let v=2;v<=n;v++){let b=1n<<BigInt(v-1);if(rnd(8)===0){if(plant&b)A|=b;else S^=b}}if(t%4===0){let b=1n<<BigInt(1+rnd(n-1));if(plant&b){A&=~b;S&=~b}else A|=b}
 let exists=false;for(let y=0n;y<=all;y++){points++;if((y&A)===A&&(y&S)===y&&K.valid(F,y))exists=true}
 let z=hyperTrade(K,n,Q,1000000,{joint:true,indexed:true,audit:true,interval:{x:0n,A,S}});if(z.status==="WITNESS"){let y=BigInt(z.witness);if(!exists||!K.valid(F,y)||(y&A)!==A||(y&S)!==y)throw Error("interval");witness++}else refused++;inhabited+=Number(exists);cases++;rows.push({mode,k,t,n,A:String(A),S:String(S),exists,result:z})
 }return {cases,inhabited,witness,points,refused,rows}
}
// §131: source incidence chart + existing implicationChart; classical GF(2) elimination and 2-SAT SCC.
function binaryFabricChart(K,n,H,scopes,fixed,inc,B,stats,opts,occ){
 B.pay(1+n);const degree=inc.map(a=>a.length),piv=new Map(),forms=Array(n+1),order=[];
 const xor=(a,b)=>{for(const v of b){B.pay();if(a.has(v))a.delete(v);else a.add(v)}};
 const compare=(a,b)=>degree[a]-degree[b]||(opts.chartCross?occ[a].length-occ[b].length:0)||a-b;
 const less=(a,b)=>compare(a,b)<0;
 for(const c of scopes){B.pay(1+c.length);let a=new Set(c.map(Math.abs)),b=1^(c.filter(l=>l<0).length&1);
  while(a.size){let v=0;for(const w of a){B.pay();if(!v||less(w,v))v=w}
   if(!piv.has(v)){piv.set(v,{a,b});order.push(v);break}
   const q=piv.get(v);xor(a,q.a);b^=q.b;
  }
  if(!a.size&&b)return {reason:"parity obstruction"};
 }
 B.pay(1+n);let free=[];
 for(let v=1;v<=n;v++)if(fixed[v]>=0)forms[v]={a:new Set(),b:fixed[v]};else if(!piv.has(v)){free.push(v);forms[v]={a:new Set([free.length]),b:0}}
 order.sort((a,b)=>{B.pay();return compare(b,a)});
 for(const v of order){const q=piv.get(v),a=new Set();let b=q.b;for(const w of q.a){B.pay();if(w===v)continue;const f=forms[w];if(!f)throw Error("chart ordering");xor(a,f.a);b^=f.b}forms[v]={a,b}}
 stats.chartRank=piv.size;stats.chartFree=free.length;stats.chartWidth=0;stats.chartClauses=0;stats.chartPoints=0;
 if(opts.separator)return separatorFabric(K,n,H,forms,free,B,stats,opts.separatorWidth??6,!!opts.separatorLift);
 let G=[];
 for(const c of H){let S=new Set();for(const l of c){B.pay();for(const j of forms[Math.abs(l)].a){B.pay();S.add(j)}}
  // A wide original clause may be a chart tautology. Its falsity is a
  // simultaneous affine system, not a global truth-table search.
  stats.chartWidth=Math.max(stats.chartWidth,S.size);
  if(S.size>2){
   const E=new Map();let contradiction=false;
   for(const l of c){
    const f=forms[Math.abs(l)];B.pay(1+f.a.size);let a=new Set(f.a),b=f.b^Number(l<0);
    while(a.size){let j=Infinity;for(const v of a){B.pay();j=Math.min(j,v)}
     if(!E.has(j)){E.set(j,{a,b});break}
     const q=E.get(j);xor(a,q.a);b^=q.b
    }
    if(!a.size&&b){contradiction=true;break}
   }
   if(!contradiction){if(opts.smallChart&&free.length<=4)return smallFabricFactor(K,n,H,forms,free,B,stats);return {reason:"nonbinary chart"}}
   stats.chartTautologies=(stats.chartTautologies??0)+1;continue
  }
  const ids=[...S];for(let k=0;k<(1<<ids.length);k++){
   stats.chartPoints++;B.pay(1+ids.length);let u=new Set(ids.filter((_,i)=>k>>i&1)),ok=false;
   for(const l of c){B.pay();let f=forms[Math.abs(l)],b=f.b;for(const j of f.a){B.pay();b^=Number(u.has(j))}if(b===Number(l>0))ok=true}
   if(!ok){B.pay(1+ids.length);G.push(ids.map((j,i)=>k>>i&1?-j:j))}
  }
 }
 stats.chartClauses=G.length;
 const I=K.implicationChart(free.length,G,B);if(I.bad)return {reason:"binary obstruction"};
 if(!I.binary)throw Error("binary chart compilation");
 const y=new Int8Array(n+1);B.pay(1+n);
 for(let v=1;v<=n;v++){const f=forms[v];let b=f.b;for(const j of f.a){B.pay(1+free.length);b^=Number(Boolean(I.x&(1n<<BigInt(j-1))))}y[v]=b}
 return {y};
}

function coverObstruction(K,n,H,scopes,fixed,B,stats,opts){
 const C=scopes.filter(c=>c.every(l=>l>0)),key=c=>c.slice().sort((a,b)=>a-b).join(","),cert=new Set();
 for(let c of C){B.pay(1+c.length*c.length);cert.add(key(c));for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)cert.add(key([-c[i],-c[j]]))}
 for(let c of H){B.pay(1+c.length*c.length);if(!cert.has(key(c)))return {reason:"cover obstruction ingress"}}
 const m=C.length,w=1+Math.ceil((n+m)/32),vb=Array.from({length:n+1},(_,v)=>v?1n<<BigInt(v-1):0n),rb=Array.from({length:m},(_,i)=>1n<<BigInt(i)),vr=Array(n+1).fill(0n),rv=Array(m).fill(0n),conf=Array(n+1).fill(0n),vId=new Map(vb.map((x,i)=>[x,i])),rId=new Map(rb.map((x,i)=>[x,i]));
 B.pay(w*(n+m+1));let A=0n,R=(1n<<BigInt(m))-1n;
 for(let j=0;j<m;j++)for(let v of C[j]){B.pay(w);if(fixed[v]>=0)throw Error("cover fixed");vr[v]|=rb[j];rv[j]|=vb[v];A|=vb[v]}
 for(let v=1;v<=n;v++)for(let t=vr[v];t;){B.pay(w);let l=t&-t;t^=l;conf[v]|=rv[rId.get(l)]}
 let part=null,coords=Array(n+1);
 const hallPeriod=opts.coverHallCore??0;
 if(hallPeriod&&(!opts.coverCore||!opts.coverReplay||!opts.coverCellCompose||!opts.coverPackedAdjacency||!Number.isSafeInteger(hallPeriod)||hallPeriod<1||hallPeriod>64||opts.coverIsland||opts.coverF3Boundary))throw Error("Hall core admission");
 if((opts.coverHall||hallPeriod)&&m%3===0){
  let h=m/3,ok=true;
  for(let v=1;v<=n;v++){if(!(A&vb[v]))continue;let t=vr[v],c=[-1,-1,-1];while(t){B.pay(w);let l=t&-t;t^=l;let j=rId.get(l),p=Math.floor(j/h);if(c[p]>=0)ok=false;c[p]=j}if(c.some(j=>j<0))ok=false;coords[v]=c}
  if(ok)part=h;
 }
 // Exact projected Hall certificate: each selected triple covers one
 // row of each part. An active left subset cannot exceed its available
 // right neighbours. The certificate is reusable on ANY residual cut.
 let hallCores=[],hallSeen=new Set();
 function projected(r,a,p,q,chosen=null){
  let h=part,L=[],R=[],E=new Map(),byV=new Map();
  for(let i=0;i<h;i++){B.pay(w);let u=p*h+i,v=q*h+i;if(r&rb[u]){L.push(u);E.set(u,[])}if(r&rb[v])R.push(v)}
  if(L.length!==R.length)throw Error("balanced cover residual");
  for(let t=a;t;){B.pay(w);let z=t&-t;t^=z;let v=vId.get(z),[u,j]=[coords[v][p],coords[v][q]];if(!E.has(u)||!(r&rb[j]))throw Error("active cover edge");E.get(u).push(j);byV.set(v,[u,j])}
  let M=new Map(),seenL=new Set(),seenR=new Set();
  function aug(u){B.pay();seenL.add(u);for(let v of E.get(u)){B.pay();if(seenR.has(v))continue;seenR.add(v);if(!M.has(v)||aug(M.get(v))){M.set(v,u);return true}}return false}
  for(let u of L){seenL.clear();seenR.clear();if(!aug(u)){
   if(seenL.size<=seenR.size)throw Error("Hall size");
   // Independent replay against actual available triples.
   let left=0n,right=0n,outside=0n;
   for(let j of seenL){B.pay(w);left|=rb[j]}for(let j of seenR){B.pay(w);right|=rb[j]}
   for(let t=A;t;){B.pay(w);let z=t&-t;t^=z;let v=vId.get(z);if((left&rb[coords[v][p]])&&!(right&rb[coords[v][q]]))outside|=z}
   if((r&left)!==left||(a&outside)!==0n)throw Error("Hall replay");
   if(chosen!==null){
    let core=0n,blockers=[];
    for(let t=outside;t;){B.pay(w);let e=t&-t;t^=e;let v=vId.get(e),bad=chosen&conf[v];
     if(!bad||(chosen&e))throw Error("Hall original unavailable");
     let u=bad&core||bad,blocker=u&-u;core|=blocker;blockers.push({v,blocker})
    }
    const proof={kind:"hall",left,right,blockers};
    if(verifyCore(proof)!==core||(core&~chosen))throw Error("Hall original proof replay");
    if(opts.coverAudit&&blockers.length&&!stats.coverHallCoreTamper){
     if(verifyCore({...proof,blockers:blockers.slice(1)})!==null)throw Error("Hall omitted blocker accepted");
     if(verifyCore({...proof,right:left})!==null)throw Error("Hall overlapping sides accepted");
     stats.coverHallCoreTamper=2
    }
    stats.coverHallCoreHits++;stats.coverHallCoreRows+=seenL.size;stats.coverHallCoreBlockers+=blockers.length;
    return learn(core,proof,true)
   }
   let key=left.toString(16)+":"+outside.toString(16);
   if(!hallSeen.has(key)){B.pay(w);if(hallCores.length===2048){hallSeen.delete(hallCores.shift().key);stats.coverHallEvictions++}hallCores.push({left,outside,key});hallSeen.add(key);stats.coverHallCores++}
   return null
  }}
  if(chosen!==null)return null;
  // Alternating graph on left rows. A nonmatching edge u->v can
  // participate in a perfect matching iff both ends are in one SCC.
  const graph=new Map(),rev=new Map();for(let u of L){B.pay();graph.set(u,[]);rev.set(u,[])}
  for(let [u,vs] of E)for(let v of vs){B.pay();let w=M.get(v);graph.get(u).push(w);rev.get(w).push(u)}
  let order=[],seen=new Set();
  function dfs(u){if(seen.has(u))return;seen.add(u);B.pay();for(let v of graph.get(u)){B.pay();dfs(v)}order.push(u)}
  for(let u of L)dfs(u);
  const comp=new Map();
  function label(u,j){if(comp.has(u))return;comp.set(u,j);B.pay();for(let v of rev.get(u)){B.pay();label(v,j)}}
  for(let i=order.length-1;i>=0;i--)label(order[i],i);
  let out=a;
  for(let [v,[u,j]] of byV){B.pay(w);if(comp.get(u)!==comp.get(M.get(j))){out&=~vb[v];stats.coverHallDrops++}}
  return out
 }
 function hallFilter(r,a){
  if(part===null)return a;
  stats.coverHallTests++;
  // Reusable raw subset certificates, not whole residual equality.
  // Limit the lookup to recent records, charging every examined core.
  for(let j=hallCores.length-1;j>=Math.max(0,hallCores.length-32);j--){let c=hallCores[j];B.pay(w);if((r&c.left)===c.left&&!(a&c.outside)){stats.coverHallHits++;return null}}
  for(let p=0;p<2;p++)for(let q=p+1;q<3;q++){a=projected(r,a,p,q);if(a===null)return null}
  return a
 }
 if(hallPeriod)Object.assign(stats,{coverHallCoreAdmitted:part!==null,coverHallCoreCalls:0,coverHallCorePairs:0,coverHallCoreHits:0,coverHallCoreRows:0,coverHallCoreBlockers:0,coverHallCoreReplay:0});
 let memo=new Map(),byR=new Map(),limit=opts.coverMemo??2048;if(!Number.isSafeInteger(limit)||limit<1)throw Error('cover memo cap');
 Object.assign(stats,{coverRows:m,coverNodes:0,coverBranches:0,coverDead:0,coverExactHits:0,coverSubsetHits:0,coverCachePeak:0,coverEvictions:0,coverDepth:0,...(opts.coverHall?{coverHallPartition:part,coverHallTests:0,coverHallCores:0,coverHallDrops:0,coverHallHits:0,coverHallEvictions:0}:{})});
 const mk=(r,a)=>{B.pay(w);return r.toString(16)+":"+a.toString(16)};
 function lookup(r,a){
  let p=memo.get(mk(r,a));if(p){stats.coverExactHits++;return p}
  for(let z of byR.get(r)??[]){B.pay(w);if((a&z.a)===a){stats.coverSubsetHits++;return z}}
  return null
 }
 function publish(r,a){
  let k=mk(r,a),p={r,a,k};if(memo.has(k))return;
  let set=byR.get(r);if(!set)byR.set(r,set=new Set());
  for(let z of set){B.pay(w);if((z.a&a)===z.a){set.delete(z);memo.delete(z.k)}}
  if(memo.size>=limit){let [k,z]=memo.entries().next().value;B.pay(w);memo.delete(k);let s=byR.get(z.r);s.delete(z);if(!s.size)byR.delete(z.r);stats.coverEvictions++}
  B.pay(w);memo.set(k,p);if(!byR.has(r))byR.set(r,new Set());byR.get(r).add(p);stats.coverDead++;stats.coverCachePeak=Math.max(stats.coverCachePeak,memo.size)
 }
 function visit(r,a,depth){
  B.pay(w);stats.coverNodes++;stats.coverDepth=Math.max(stats.coverDepth,depth);
  if(!r)return {count:1n,x:0n};if(lookup(r,a))return {count:0n,x:0n};
  let best=null,degree=n+1;
  for(let t=r;t;){B.pay(w);let l=t&-t;t^=l;let c=rv[rId.get(l)]&a,d=0;
   for(let u=c;u&&d<degree;u&=u-1n){B.pay(w);d++}
   if(d<degree){best=c;degree=d;if(!d)break}
  }
  if(!degree){publish(r,a);return {count:0n,x:0n}}
  // A forced row is cheaper than a matching test. Test at branching
  // states only, then recompute the selected minimum row after drops.
  if(opts.coverHall&&part!==null&&degree>1){let z=hallFilter(r,a);if(z===null){publish(r,a);return {count:0n,x:0n}}if(z!==a)return visit(r,z,depth)}
  let count=0n,x=0n;
  for(let c=best;c;){B.pay(w);let l=c&-c;c^=l;let v=vId.get(l);stats.coverBranches++;
   const z=visit(r&~vr[v],a&~conf[v],depth+1);
   if(z.count){if(!count)x=z.x|l;count+=z.count;if(opts.coverFirst)return {count,x}}
  }
  if(!count)publish(r,a);
  return {count,x}
 }
 // Monotone selected-triple nogoods, replayed by original row exhaustion.
 const learned=[],proofs=[],freeSlots=[];
 const recycle=Boolean(opts.coverRecycle);
 if(recycle&&(!opts.coverCore||!opts.coverReplay))throw Error("recycled proof frontier requires original replay");
 const ci=opts.coverCore?K.supportCoreIndex(n,learned,B,opts.coverMinCore?"rare":true,opts.coverPublicationWindow??0,Boolean(opts.coverSparseCore),Boolean(opts.coverGroupedCore),recycle?limit:0):null;
 if(ci)Object.assign(stats,{coverCoreHits:0,coverCoreBackjumps:0,coverCorePublications:0,coverCoreMaxSize:0,coverCoreChecks:0,coverCoreIndex:ci.stats,coverCoreSkipped:0});
 if(recycle)Object.assign(stats,{coverSlotPeak:0,coverSlotReuse:0,coverSlotReleases:0});
 // Independent source-row proof replay. Child proof nodes are shared;
 // the checker computes each conclusion from original row alternatives.
 const verified=new WeakMap();
 const cellCompose=Boolean(opts.coverCellCompose);
 if(cellCompose&&!opts.coverReplay)throw Error("cell composition requires original replay");
 if(cellCompose)Object.assign(stats,{coverCellNodes:0,coverCellEdges:0});

 // Root-only obstruction receipt for the actual original carrier.
 // Independent dense F3 complement membership (no producer kernel,
 // affine chart, counts, selected witness or cached label is trusted).
 function globalZeroReplay(tree,W,R0=R,A0=A){
  const R=R0,A=A0;
  if(!A)return tree===null&&R!==0n;
  if(!R)return false;
  const pay=(n=1)=>W.pay(n);
  function parse(t){
   pay(w);
   if(Number.isSafeInteger(t)&&t>=1&&t<=n&&(A&vb[t]))return {v:t,mask:vb[t]};
   if(!Array.isArray(t)||t.length!==2)return null;
   let L=parse(t[0]),Q=parse(t[1]);
   return L&&Q&&!(L.mask&Q.mask)?{L,Q,mask:L.mask|Q.mask}:null
  }
  const root=parse(tree);if(!root||root.mask!==A)return false;
  function vector(bits){
   pay(m+1);let z=new Uint8Array(m);
   for(let t=bits;t;){pay(w);let b=t&-t;t^=b;z[rId.get(b)]=1}return z
  }
  function reduce(z,piv,add){
   for(let j=m-1;j>=0;j--){
    pay();let c=z[j];if(!c)continue;
    let row=piv[j];
    if(!row){if(!add)return false;
     if(c===2){pay(j+1);for(let k=0;k<=j;k++)z[k]=2*z[k]%3}
     piv[j]=z;return true
    }
    pay(j+1);for(let k=0;k<=j;k++)z[k]=(z[k]+(3-c)*row[k])%3
   }
   return true
  }
  function run(node){
   let T=new Set(),piv=null;
   function keep(s){
    pay(w);
    if(T.has(s))return;
    if(!piv){
     pay(m+1);piv=Array(m);
     for(let t=A&~node.mask;t;){pay(w);let e=t&-t;t^=e;reduce(vector(vr[vId.get(e)]),piv,true)}
    }
    if(reduce(vector(R^s),piv,false)){pay();T.add(s)}
   }
   if(node.v!==undefined){keep(0n);keep(vr[node.v])}
   else{
    let L=run(node.L);if(!L.size)return T;
    let Q=run(node.Q);for(let s of L)for(let t of Q){pay(w);if(!(s&t))keep(s|t)}
   }
   return T
  }
  return !run(root).has(R)
 }
 function copyGlobalTree(t,W){
  W.pay(w);return t===null?null:Number.isSafeInteger(t)?t:[copyGlobalTree(t[0],W),copyGlobalTree(t[1],W)]
 }
 // Derive the complete residual of the original selected mask, not a
 // producer-supplied target/carrier. A local island/fibre cannot assert
 // this receipt unless it is exactly that complete residual.
 function globalResidual(chosen,W){
  if(typeof chosen!=="bigint"||chosen<0n||(chosen&~A))return null;
  let r=R,a=A;
  for(let t=chosen;t;){W.pay(w);let l=t&-t;t^=l;const v=vId.get(l);
   if(!(a&l)||(vr[v]&~r))return null;r&=~vr[v];a&=~conf[v]}
  return {r,a}
 }
 function conditionedZeroReplay(proof,W){
  const res=globalResidual(proof.selected,W);
  return res&&globalZeroReplay(proof.tree,W,res.r,res.a)?proof.selected:null
 }
 function verifyCore(proof){
  B.pay(w);if(verified.has(proof))return verified.get(proof);
  if(proof.kind==="global-cover"){
   if(!globalZeroReplay(proof.tree,B))return null;
   verified.set(proof,0n);stats.coverProofNodes++;stats.coverGlobalZeroReplay=(stats.coverGlobalZeroReplay??0)+1;return 0n
  }
  if(proof.kind==="conditioned-global"){
   if(conditionedZeroReplay(proof,B)===null)return null;
   verified.set(proof,proof.selected);stats.coverProofNodes++;stats.coverConditionedZeroReplay=(stats.coverConditionedZeroReplay??0)+1;return proof.selected
  }
  if(proof.kind==="hall"){
   const {left,right,blockers}=proof;
   if(typeof left!=="bigint"||typeof right!=="bigint"||left<=0n||right<0n||((left|right)&~R)||(left&right)||!Array.isArray(blockers))return null;
   let nl=0,nr=0;
   for(let t=left;t;t&=t-1n){B.pay(w);nl++}for(let t=right;t;t&=t-1n){B.pay(w);nr++}
   if(nl<=nr)return null;
   // Recompute the actual original left incidence union. A variable
   // must occur in at most one left row; a selected variable must
   // reach at least one right row, or have an actual conflict blocker.
   let need=0n,seenL=0n;
   for(let t=left;t;){B.pay(w);let e=t&-t;t^=e;let v=rv[rId.get(e)];if(seenL&v)return null;seenL|=v}
   for(let t=seenL;t;){B.pay(w);let e=t&-t;t^=e;if(!(vr[vId.get(e)]&right))need|=e}
   let seen=0n,out=0n;
   for(let {v,blocker:u} of blockers){B.pay(w);if(!Number.isSafeInteger(v)||v<1||v>n||!(need&vb[v])||(seen&vb[v])||typeof u!=="bigint"||u<=0n||(u&(u-1n))||u===vb[v]||!(u&conf[v]))return null;seen|=vb[v];out|=u}
   if(seen!==need)return null;verified.set(proof,out);stats.coverProofNodes++;stats.coverHallCoreReplay=(stats.coverHallCoreReplay??0)+1;return out
  }
  if(proof.kind==="modular"){
   const p=proof.p;if(p!==2&&p!==3||!Array.isArray(proof.weights)||!Array.isArray(proof.blockers))return null;
   let rows=0n,rhs=0;const coef=new Uint8Array(n+1);B.pay(n+1);
   for(let [j,c] of proof.weights){B.pay(w);if(!Number.isInteger(j)||j<0||j>=m||!Number.isInteger(c)||c<1||c>=p||(rows&rb[j]))return null;
    rows|=rb[j];rhs=(rhs+c)%p;for(let v of C[j]){B.pay();coef[v]=(coef[v]+c)%p}}
   if(!rhs)return null;
   let need=0n,out=0n,seen=0n;
   for(let v=1;v<=n;v++){B.pay(w);if(coef[v])need|=vb[v]}
   for(let {v,blocker:u} of proof.blockers){B.pay(w);
    if(!Number.isInteger(v)||v<1||v>n||!coef[v]||(seen&vb[v])||typeof u!=="bigint"||u<=0n||(u&(u-1n))||u===vb[v]||!(u&conf[v]))return null;
    seen|=vb[v];out|=u
   }
   if(seen!==need)return null;verified.set(proof,out);stats.coverProofNodes++;return out
  }
  const row=proof.row;if(!Number.isInteger(row)||row<0||row>=m)return null;
  let seen=0n,out=0n;
  for(let c of proof.children){B.pay(w);if(!Number.isInteger(c.v)||c.v<1||c.v>n)return null;let l=vb[c.v];if(!(rv[row]&l)||(seen&l))return null;seen|=l;
   if(c.blocker){let u=c.blocker;if(u===l||(u&(u-1n))||!(u&conf[c.v]))return null;out|=u}
   else{if(!c.child||c.child.count||!c.child.proof)return null;let z=verifyCore(c.child.proof);if(z===null||z!==c.child.core||!(z&l))return null;out|=z&~l}
  }
  if(seen!==rv[row])return null;verified.set(proof,out);stats.coverProofNodes++;return out
 }
 if(opts.coverReplay||opts.coverLocalMod){stats.coverProofNodes=0;stats.coverProofRoots=0;stats.coverProofTamper=0}
 function ckSlot(i){if(i>limit||learned[i]!==undefined||proofs[i]!==undefined)throw Error("proof slot authority")}
 const widthGate=Boolean(opts.coverWidthGate),widthCap=opts.coverCoreWidth??12;
 if(widthGate){
  if(!cellCompose||!Number.isSafeInteger(widthCap)||widthCap<0)throw Error("width gate admission");
  // This policy intentionally omits the maximum width of *all*
  // historical proof cells. Only publication eligibility is observed.
  delete stats.coverCoreMaxSize;
  Object.assign(stats,{coverWidthChecks:0,coverWidthSkipped:0,coverWidthRejected:0,coverWidthMaxObserved:0});
 }
 function learn(core,proof,branching){
  if(widthGate&&!branching){stats.coverWidthSkipped++;return {core,proof}}
  let size=0;
  for(let u=core;u;u&=u-1n){B.pay(w);size++;if(widthGate&&size>widthCap)break}
  if(widthGate){stats.coverWidthChecks++;stats.coverWidthMaxObserved=Math.max(stats.coverWidthMaxObserved,size);if(size>widthCap){stats.coverWidthRejected++;return {core,proof}}}
  else stats.coverCoreMaxSize=Math.max(stats.coverCoreMaxSize,size);
  if((recycle||learned.length<limit)&&size<=(opts.coverCoreWidth??12)&&branching){
   B.pay(w);if(opts.coverReplay){if(verifyCore(proof)!==core)throw Error('independent core replay');stats.coverProofRoots++;if(opts.coverAudit&&!stats.coverProofTamper){const bad=proof.kind==='modular'?{...proof,weights:[...proof.weights,proof.weights[0]]}:proof.kind==='hall'?{...proof,left:0n}:proof.kind==='conditioned-global'?{...proof,selected:-1n}:proof.kind==='global-cover'?{...proof,tree:null}:{row:proof.row,children:proof.children.slice(1)};if(verifyCore(bad)!==null)throw Error('tampered core accepted');stats.coverProofTamper++}}
   if(recycle){
    // A query slot owns only an active root. Children keep direct proof
    // objects, never recyclable slot IDs. No historical proof is rewritten.
    B.pay(3);let reused=freeSlots.length>0,i=reused?freeSlots.pop():learned.length;
    ckSlot(i);
    learned[i]=core;proofs[i]=proof;
    let result;
    try{result=ci.insert(i)}catch(e){learned[i]=undefined;proofs[i]=undefined;freeSlots.push(i);throw e}
    // Index has already charged the returned retire-list and slot release.
    for(let j of result.accepted?result.retired:[i]){learned[j]=undefined;proofs[j]=undefined;freeSlots.push(j);stats.coverSlotReleases++}
    if(reused)stats.coverSlotReuse++;
    stats.coverSlotPeak=Math.max(stats.coverSlotPeak,learned.length);
   }else{learned.push(core);proofs.push(proof);ci.insert(learned.length-1)}
   stats.coverCorePublications++;if(opts.coverPublish)opts.coverPublish(core,B)
  }else if(branching&&size<=(opts.coverCoreWidth??12))stats.coverCoreSkipped++;
  return {core,proof}
 }
 // Incremental degree buckets for original row-cover geometry.
 const degrees=new Int32Array(m),buckets=Array(opts.coverMinCore?1+C.reduce((a,c)=>Math.max(a,c.length),0):n+1).fill(0n);if(opts.coverMinCore)B.pay(1+C.length);
 if(ci)for(let j=0;j<m;j++){B.pay(w);degrees[j]=C[j].length;buckets[degrees[j]]|=rb[j]}
 // Fixed 32-bit degree posting blocks. A covered row is marked -1,
 // so removal visits need not intersect a global row mask.
 const packedDegree=Boolean(opts.coverPackedDegrees&&ci),rowWords=Math.ceil(m/32),packedAdj=Boolean(opts.coverPackedAdjacency),varWords=Math.ceil(n/32);
 if(packedAdj&&!packedDegree)throw Error('packed adjacency needs packed degree ledger');
 let confList=null;
 if(packedDegree&&(opts.coverTrail||opts.coverLocalMod))throw Error("packed degree incompatible option");
 function makePacked(){
  B.pay(1+buckets.length*(rowWords+1)+m);
  const bits=new Uint32Array(buckets.length*rowWords),counts=new Int32Array(buckets.length);
  for(let j=0;j<m;j++){let d=degrees[j];bits[d*rowWords+(j>>>5)]|=1<<(j&31);counts[d]++}
  let aw=null;
  if(packedAdj){B.pay(1+varWords);aw=new Uint32Array(varWords);for(let t=A;t;){B.pay(w);let l=t&-t;t^=l;let v=vId.get(l)-1;aw[v>>>5]|=1<<(v&31)}}
  return {bits,counts,aw}
 }
 function moveRow(b,j,old,next){
  const block=j>>>5,bit=1<<(j&31);B.pay(3);
  b.bits[old*rowWords+block]&=~bit;b.counts[old]--;
  if(next>=0){B.pay(2);b.bits[next*rowWords+block]|=bit;b.counts[next]++}
 }
 function* degreeRows(b,k){
  if(!packedDegree){for(let t=b[k];t;){B.pay(w);let e=t&-t;t^=e;yield rId.get(e)}return}
  for(let i=0;i<rowWords;i++){B.pay();let z=b.bits[k*rowWords+i];while(z){B.pay();let p=z&-z;z=(z^p)>>>0;yield i*32+31-Math.clz32(p)}}
 }
 function degreeNonempty(b,k){return packedDegree?b.counts[k]>0:Boolean(b[k])}
 const initialBag=packedDegree?makePacked():buckets;
 if(packedDegree)Object.assign(stats,{coverPackedMoves:0,coverPackedCopies:0});
 // Packed residual ledger: record each changed original coordinate,
 // then restore only the sibling boundary. Forced descendants leave
 // their inverse records with the nearest branching ancestor.
 const packedTrail=Boolean(opts.coverPackedTrail),inverse=[];
 if(packedTrail){
  if(!packedAdj||!opts.coverOwnedForces||opts.coverIsland||opts.coverF3Boundary||!cellCompose)throw Error("packed trail admission");
  Object.assign(stats,{coverPackedTrailRecords:0,coverPackedTrailUndo:0,coverPackedTrailPeak:0,coverPackedTrailBoundaries:0})
 }
 function recordInverse(kind,i,old){
  B.pay(3);inverse.push(kind,i,old);stats.coverPackedTrailRecords++;stats.coverPackedTrailPeak=Math.max(stats.coverPackedTrailPeak,inverse.length/3)
 }
 function undoPacked(d,b,mark){
  stats.coverPackedTrailBoundaries++;
  while(inverse.length>mark){
   B.pay(4);let old=inverse.pop(),i=inverse.pop(),kind=inverse.pop();stats.coverPackedTrailUndo++;
   if(kind===0){let now=d[i];if(now>=0){b.bits[now*rowWords+(i>>>5)]&=~(1<<(i&31));b.counts[now]--;B.pay(2)}
    b.bits[old*rowWords+(i>>>5)]|=1<<(i&31);b.counts[old]++;d[i]=old;B.pay(3)
   }else b.aw[i]=old
  }
 }
 function updatePacked(r,a,v,deg,bag,owned){
  const mark=packedTrail&&!owned?inverse.length:null,share=owned||packedTrail;
  B.pay(w+(share?0:deg.length+bag.bits.length+bag.counts.length+(packedAdj?varWords:0)));
  if(owned)stats.coverOwnedForces++;else if(!packedTrail)stats.coverPackedCopies++;
  let d=share?deg:deg.slice(),b=share?bag:{bits:bag.bits.slice(),counts:bag.counts.slice(),aw:packedAdj?bag.aw.slice():null},rr=r&~vr[v],aa=a&~conf[v];
  for(let j of rowList[v]){B.pay();if(d[j]<0)throw Error("packed covered row");if(packedTrail)recordInverse(0,j,d[j]);moveRow(b,j,d[j],-1);d[j]=-1;stats.coverPackedMoves++}
  function removeVariable(u){for(let j of rowList[u]){B.pay();if(d[j]<0)continue;if(!d[j])throw Error("packed zero degree");if(packedTrail)recordInverse(0,j,d[j]);moveRow(b,j,d[j],d[j]-1);d[j]--;stats.coverPackedMoves++}}
  if(packedAdj){
   for(let u of confList[v]){B.pay();stats.coverAdjChecks++;let i=u-1,bit=1<<(i&31),j=i>>>5;if(!(b.aw[j]&bit))continue;B.pay();if(packedTrail)recordInverse(1,j,b.aw[j]);b.aw[j]&=~bit;stats.coverAdjRemovals++;removeVariable(u)}
   if(opts.coverAudit){for(let u=1;u<=n;u++){B.pay(w);let i=u-1;if(Boolean(b.aw[i>>>5]&(1<<(i&31)))!==Boolean(aa&vb[u]))throw Error("packed available audit")}}
  }else for(let t=a&conf[v];t;){B.pay(w);let z=t&-t;t^=z;removeVariable(vId.get(z))}

  return [rr,aa,d,b,mark===null?null:{packed:true,mark}]
 }
 function update(r,a,v,deg,bag,owned=false){
  // A forced parent has no sibling and may give its arrays to the
  // only child. Each branching ancestor still creates separate copies.
  B.pay((owned?0:m+bag.length)+w);let d=owned?deg:deg.slice(),b=owned?bag:bag.slice(),rr=r&~vr[v],aa=a&~conf[v];
  if(owned)stats.coverOwnedForces++;
  for(let t=vr[v];t;){B.pay(w);let z=t&-t;t^=z;let j=rId.get(z);b[d[j]]&=~z}
  for(let t=a&conf[v];t;){B.pay(w);let z=t&-t;t^=z;let u=vId.get(z);
   for(let p=vr[u]&rr;p;){B.pay(w);let e=p&-p;p^=e;let j=rId.get(e);b[d[j]]&=~e;if(--d[j]<0)throw Error("row degree");b[d[j]]|=e}
  }
  return [rr,aa,d,b]
 }
 // Reversible degree ledger: only rows touched by a removed triple
 // change. The trail restores the exact parent before any backjump.
 function updateTrail(r,a,v,deg,bag){
  B.pay(w);const rr=r&~vr[v],aa=a&~conf[v],removed=[],delta=new Map(),changes=[];
  for(let t=vr[v];t;){B.pay(w);let z=t&-t;t^=z;let j=rId.get(z);bag[deg[j]]&=~z;removed.push([j,z])}
  for(let t=a&conf[v];t;){B.pay(w);let z=t&-t;t^=z;let u=vId.get(z);
   for(let p=vr[u]&rr;p;){B.pay(w);let e=p&-p;p^=e;let j=rId.get(e);delta.set(j,(delta.get(j)??0)+1)}
  }
  for(let [j,k] of delta){B.pay(w);let z=rb[j],old=deg[j];bag[old]&=~z;deg[j]-=k;
   if(deg[j]<0)throw Error("trail row degree");bag[deg[j]]|=z;changes.push([j,old,z])}
  stats.coverTrailTouches+=changes.length+removed.length;
  return [rr,aa,deg,bag,{removed,changes}]
 }
 function undoTrail(deg,bag,T){
  for(let i=T.changes.length-1;i>=0;i--){B.pay(w);let [j,old,z]=T.changes[i];bag[deg[j]]&=~z;deg[j]=old;bag[old]|=z}
  for(let [j,z] of T.removed){B.pay(w);bag[deg[j]]|=z}
  stats.coverTrailUndos++;
 }
 if(opts.coverTrail)Object.assign(stats,{coverTrailTouches:0,coverTrailUndos:0});
 // On-demand low-degree obstruction on the actual cover cut. Recover
 // signed modular row combinations, then replay against the *full*
 // original rows and selected blockers of all uncancelled coordinates.
 if(opts.coverLocalMod||opts.coverF3Rank)Object.assign(stats,{coverLocalCalls:0,coverLocalTests:0,coverLocalRows:0,coverLocalHits:0,coverLocalF2:0,coverLocalF3:0,coverLocalFirst:null});
 if(opts.coverF3Rank||opts.coverF3Odd)Object.assign(stats,{coverF3RankChecks:0,coverF3RankEligible:0,coverF3RankRows:0,coverF3RankHits:0,coverF3RankOrdered:0,coverF3TritChecks:0,coverF3TritHits:0,coverF3TritChildren:0});
  function tritObstruction(a,chosen,fullRows,v,weight){
   const support=z=>z[0]|z[1],swap=z=>[z[1],z[0]],add=(x,y)=>[(x[0]&~support(y))|(~support(x)&y[0])|(x[1]&y[1]),(x[1]&~support(y))|(~support(x)&y[1])|(x[0]&y[0])];
   const scale=(z,k)=>k===2?swap(z):z;
   let j=-1;
   for(let h of rowList[v]){B.pay(w);if(fullRows&rb[h]){j=h;break}}
   if(j<0)throw Error("F3 trit row");
   let core=0n,children=[];
   for(let u of C[j]){
    B.pay(w);let l=vb[u],Cnew=chosen|l;
    if(!(a&l)){
     let bad=chosen&conf[u];if(!bad||chosen&l)throw Error("F3 trit blocked alternative");let b=bad&core||bad,blocker=b&-b;core|=blocker;children.push({v:u,blocker});continue
    }
    // u=v: subtract the original one-hot row, cancelling v;
    // u!=v: v itself is blocked by the selected original alternative.
    let proof=u===v?add(weight,[0n,rb[j]],3):weight;
    let weights=[],full=[0n,0n];
    for(let t=support(proof);t;){B.pay(w);let e=t&-t;t^=e;let h=rId.get(e),q=proof[0]&e?1:2;
     weights.push([h,q]);full=add(full,scale([rv[h],0n],q,3),3)}
    let childCore=0n,blockers=[];
    for(let t=support(full);t;){B.pay(w);let e=t&-t;t^=e;let h=vId.get(e),bad=Cnew&conf[h];
     if(!bad||(Cnew&e))throw Error("F3 trit coefficient not blocked");
     let b=bad&childCore||bad,blocker=b&-b;childCore|=blocker;blockers.push({v:h,blocker})
    }
    const p={kind:"modular",p:3,weights,blockers};
    if(verifyCore(p)!==childCore||(childCore&~Cnew))throw Error("F3 trit modular replay");
    stats.coverF3TritChildren++;
    if(!(childCore&l)){stats.coverF3TritHits++;return learn(childCore,p,true)}
    core|=childCore&~l;children.push({v:u,child:{count:0n,x:0n,core:childCore,proof:p}})
   }
   const p={row:j,children};
   if(verifyCore(p)!==core||(core&~chosen))throw Error("F3 trit row replay");
   stats.coverF3TritHits++;return learn(core,p,true)
  }
 function oddNormal(r,a,chosen,bag){
  // Active degree-two rows are actual x_u+x_v=1 equations. A
  // same-color closing edge yields a sparse odd-cycle F3 normal.
  stats.coverF3OddCalls++;
  const adj=new Map();
  for(let j of degreeRows(bag,2)){
   B.pay(w);let mask=rv[j]&a,l=mask&-mask,h=mask^l,u=vId.get(l),v=vId.get(h);
   if(!u||!v||(h&(h-1n)))throw Error("odd normal degree");
   B.pay(3);if(!adj.has(u))adj.set(u,[]);if(!adj.has(v))adj.set(v,[]);
   adj.get(u).push([v,j]);adj.get(v).push([u,j]);stats.coverF3OddEdges++;
  }
  let info=new Map();
  for(let v of adj.keys()){
   B.pay();if(info.has(v))continue;
   info.set(v,{p:0,row:-1,depth:0});let Q=[v];
   for(let i=0;i<Q.length;i++){
    let u=Q[i],x=info.get(u);
    for(let [h,j] of adj.get(u)){
     B.pay();let y=info.get(h);
     if(!y){info.set(h,{p:u,row:j,depth:x.depth+1});Q.push(h);continue}
     if((x.depth-y.depth)%2!==0)continue;
     // Unique even tree path from u to h plus closing edge j.
     let l=u,k=h,L=[],T=[];
     while(l!==k){
      B.pay();let z=info.get(l),t=info.get(k);
      if(z.depth>=t.depth){L.push(z.row);l=z.p}else{T.push(t.row);k=t.p}
     }
     let path=L.concat(T.reverse());if(!path.length||path.length%2)throw Error("odd normal path");
     let weight=[0n,rb[j]];
     for(let i=0;i<path.length;i++){B.pay(w);let e=rb[path[i]];if((weight[0]|weight[1])&e)throw Error("odd normal repeated row");weight[i%2===0?1:0]|=e}
     stats.coverF3OddHits++;stats.coverF3OddCycleRows+=path.length+1;
     return tritObstruction(a,chosen,r,u,weight)
    }
   }
  }
  return null
 }
 function localMod(a,chosen,bag,degree,fullRows=null){
  stats.coverLocalCalls++;
  const mod=(x,p)=>((x%p)+p)%p,support=a=>a[0]|a[1],swap=a=>[a[1],a[0]];
  const add=(a,b,p)=>p===2?[a[0]^b[0],0n]:[(a[0]&~support(b))|(~support(a)&b[0])|(a[1]&b[1]),(a[1]&~support(b))|(~support(a)&b[1])|(a[0]&b[0])];
  const scale=(a,k,p)=>k===0?[0n,0n]:p===3&&k===2?swap(a):a;
  // A normalized original row combination x_v=2 is consistent
  // over F3 but impossible on the Boolean carrier. Close an original
  // row containing v using the existing modular and row proof nodes.
  for(let p of fullRows!==null?[3]:opts.coverLocalMod===2?[2]:opts.coverLocalMod===3?[3]:[2,3]){
   // Binary parity cycles and narrow ternary row combinations.
   B.pay(w);let todo=fullRows!==null?fullRows:p===2?(bag[2]??0n):(bag[2]??0n)|(bag[3]??0n);
   if(!todo||!(todo&(todo-1n))||!((todo&(todo-1n))&((todo&(todo-1n))-1n)))continue;
   const basis=new Map();stats.coverLocalTests++;let inspected=0;
   let ordered=null,at=0;
   if(fullRows!==null&&opts.coverF3RankOrder){
    ordered=[];for(let d=0;d<bag.counts.length;d++){B.pay();if(!bag.counts[d])continue;
     for(let j of degreeRows(bag,d)){B.pay();ordered.push(j)}
    }stats.coverF3RankOrdered+=ordered.length
   }
   while(todo&&inspected++<(fullRows!==null?opts.coverF3Rank:32)){
    B.pay(w);let e=ordered?rb[ordered[at++]]:todo&-todo;if(!(todo&e))throw Error("F3 ordered row");todo^=e;let j=rId.get(e),z=[rv[j]&a,0n],proof=[e,0n],rhs=1;
    stats.coverLocalRows++;if(fullRows!==null)stats.coverF3RankRows++;
    while(support(z)){
     B.pay(w);let k=1n<<BigInt(support(z).toString(2).length-1),c=z[0]&k?1:2,old=basis.get(k);
     if(!old){if(c===2){z=swap(z);proof=swap(proof);rhs=mod(2*rhs,p)}basis.set(k,{z,proof,rhs});break}
     let t=mod(-c,p);z=add(z,scale(old.z,t,p),p);proof=add(proof,scale(old.proof,t,p),p);rhs=mod(rhs+t*old.rhs,p)
    }
    if(fullRows!==null&&opts.coverF3Trit&&support(z)&&!(support(z)&(support(z)-1n))){
     B.pay(w);stats.coverF3TritChecks++;let q=support(z);
     // The just-inserted pivot is normalized; use its actual proof.
     const e=basis.get(q);if(e&&e.z[0]===q&&e.z[1]===0n&&e.rhs===2)return tritObstruction(a,chosen,fullRows,vId.get(q),e.proof)
    }
    if(support(z)||!rhs)continue;
    // Recover actual raw source support, including rejected alternatives.
    let full=[0n,0n],weights=[];
    for(let t=support(proof);t;){B.pay(w);let e=t&-t;t^=e;let j=rId.get(e),c=proof[0]&e?1:2;
     weights.push([j,c]);full=add(full,scale([rv[j],0n],c,p),p)}
    if(support(full)&a)throw Error("local modular cancellation");
    let core=0n,blockers=[];
    for(let t=support(full);t;){B.pay(w);let e=t&-t;t^=e;let v=vId.get(e),bad=chosen&conf[v];
     if(!bad||chosen&e)throw Error("local modular unavailable option");let u=bad&core||bad,blocker=u&-u;
     core|=blocker;blockers.push({v,blocker})}
    let receipt={kind:"modular",p,weights,blockers};
    if(verifyCore(receipt)!==core||core&~chosen)throw Error("local modular independent replay");
    stats.coverLocalHits++;stats[p===2?"coverLocalF2":"coverLocalF3"]++;if(fullRows!==null)stats.coverF3RankHits++;
    if(!stats.coverLocalFirst)stats.coverLocalFirst={p,weights,blockers:blockers.map(({v,blocker})=>[v,vId.get(blocker)]),core:[...blockers.reduce((s,b)=>s.add(vId.get(b.blocker)),new Set())]};
    return learn(core,receipt,true)
   }
  }
  return null
 }
 // Reuse scalar original incidence coordinates for the existing exact
 // tied-row score. t[v] = sum of current degrees in the rows of v;
 // score(j) = sum_{v available in j} t[v] - degree(j)^2.
 // The cached scalar sum is local to one node, so no stale degree state.
 let rowList=null;
 if(opts.coverScalarScore||packedDegree){
  B.pay(n+1);rowList=Array.from({length:n+1},()=>[]);
  for(let j=0;j<m;j++)for(let v of C[j]){B.pay();rowList[v].push(j)}
  Object.assign(stats,{coverScalarScores:0,coverScalarHits:0});
 }
 if(packedAdj){
  B.pay(n+1);confList=Array.from({length:n+1},()=>[]);
  for(let v=1;v<=n;v++)for(let t=conf[v];t;){B.pay(w);let z=t&-t;t^=z;confList[v].push(vId.get(z))}
  Object.assign(stats,{coverAdjChecks:0,coverAdjRemovals:0,coverAdjScores:0})
 }
 function* scoreChoices(j,a,bag){
  if(packedAdj){for(let v of C[j]){B.pay();stats.coverAdjScores++;let i=v-1;if(bag.aw[i>>>5]&(1<<(i&31)))yield v}}
  else for(let u=rv[j]&a;u;){B.pay(w);let l=u&-u;u^=l;yield vId.get(l)}
 }
 if(opts.coverOwnedForces)stats.coverOwnedForces=0;
 // Detached original incidence components share only the already chosen
 // boundary. No active variable may cross the split.
 const islandCap=opts.coverIsland??0;
 if(islandCap&&(!packedAdj||!cellCompose||!Number.isSafeInteger(islandCap)||islandCap<1||islandCap>64))throw Error("island admission");
 if(islandCap)Object.assign(stats,{coverIslandScans:0,coverIslandSplits:0,coverIslandRows:0});
 function smallIsland(row,r,a,bag){
  let R=0n,A=0n,queue=[row],seen=new Set(queue);stats.coverIslandScans++;
  for(let i=0;i<queue.length;i++){
   B.pay(w);let j=queue[i];R|=rb[j];
   for(let v of scoreChoices(j,a,bag)){
    B.pay(w);if(A&vb[v])continue;A|=vb[v];
    for(let h of rowList[v]){
     B.pay();if(!(r&rb[h]))throw Error("island active edge outside rows");
     if(!seen.has(h)){seen.add(h);queue.push(h);if(queue.length>islandCap)return null}
    }
   }
  }
  if(R===r)return null;
  for(let j of queue){B.pay(w);if((rv[j]&a&~A)!==0n)throw Error("island missing option")}
  for(let t=A;t;){B.pay(w);let b=t&-t;t^=b;if(vr[vId.get(b)]&~R)throw Error("island crossing")}
  return {r:R,a:A,rows:queue.length}
 }
 function restrictPacked(r,a,deg,bag){
  B.pay(1+m+bag.bits.length+bag.counts.length+varWords);
  const d=new Int32Array(m).fill(-1),b={bits:new Uint32Array(bag.bits.length),counts:new Int32Array(bag.counts.length),aw:new Uint32Array(varWords)};
  for(let t=r;t;){B.pay(w);let bit=t&-t;t^=bit;let j=rId.get(bit),k=deg[j];if(k<0)throw Error("island degree");d[j]=k;b.bits[k*rowWords+(j>>>5)]|=1<<(j&31);b.counts[k]++}
  for(let t=a;t;){B.pay(w);let bit=t&-t;t^=bit;let i=vId.get(bit)-1;b.aw[i>>>5]|=1<<(i&31)}
  return [d,b]
 }
 // Original F3 syndrome specialization: single-row shared boundary.
 const boundaryCap=opts.coverF3Boundary??0,seamWidth=opts.coverF3SeamWidth??1;
 if(![1,2].includes(seamWidth))throw Error('F3 seam width');
 let tripleSource=false;
 const rankCap=opts.coverF3Rank??0,oddPeriod=opts.coverF3Odd??0;
 if(oddPeriod){if(!packedAdj||!cellCompose||!opts.coverReplay||!Number.isSafeInteger(oddPeriod)||oddPeriod<1||oddPeriod>64)throw Error('odd normal admission');Object.assign(stats,{coverF3OddCalls:0,coverF3OddEdges:0,coverF3OddHits:0,coverF3OddCycleRows:0})}
 if(rankCap&&(!packedAdj||!cellCompose||!opts.coverReplay||opts.coverLocalMod||!Number.isSafeInteger(rankCap)||rankCap<3||rankCap>192))throw Error("F3 rank admission");
 if(boundaryCap||rankCap){
  if(boundaryCap&&(!packedAdj||!cellCompose||!opts.coverReplay||!Number.isSafeInteger(boundaryCap)||boundaryCap<2||boundaryCap>64))throw Error("F3 boundary admission");
  tripleSource=true;
  for(let t=A;t;){B.pay(w);let l=t&-t;t^=l;if(rowList[vId.get(l)].length!==3){tripleSource=false;break}}
  Object.assign(stats,{coverF3BoundaryAdmitted:tripleSource,coverF3BoundaryScans:0,coverF3BoundaryCuts:0,coverF3BoundaryRejects:0,coverF3BoundaryJoins:0,coverF3BoundaryProofRows:0,coverF3DoubleCuts:0,coverF3PendingRows:0});
 }
 // Bounded discovery in actual row graph with one seam deleted.
 function boundaryAt(j,r,a,bag,other=-1){
  stats.coverF3BoundaryScans++;const seam=rb[j]|(other<0?0n:rb[other]),seen=new Set();
  for(let h of other<0?[j]:[j,other])for(let v of scoreChoices(h,a,bag))for(let seed of rowList[v]){
   B.pay(w);if(seam&rb[seed]||seen.has(seed))continue;
   const queue=[seed],local=new Set(queue);let R=0n,tooWide=false;
   for(let i=0;i<queue.length;i++){
    B.pay(w);let h=queue[i];R|=rb[h];seen.add(h);
    for(let u of scoreChoices(h,a,bag)){
     for(let q of rowList[u]){
      B.pay();if(seam&rb[q])continue;if(!(r&rb[q]))throw Error("F3 active row");
      if(!local.has(q)){local.add(q);queue.push(q);if(queue.length>boundaryCap){tooWide=true;break}}
     }if(tooWide)break
    }if(tooWide)break
   }
   if(tooWide)return null;
   if(R&&R!==(r&~seam))return {row:j,R,size:queue.length,seam,double:other>=0}
  }return null
 }
 function boundaryDiscover(row,r,a,bag,depth){
  let cut=boundaryAt(row,r,a,bag);if(cut)return cut;
  let candidates=[row],tries=0;
  if(depth===0)for(let t=r&~rb[row];t&&tries<8;tries++){
   B.pay(w);let l=t&-t;t^=l;let j=rId.get(l);candidates.push(j);cut=boundaryAt(j,r,a,bag);if(cut)return cut
  }
  if(seamWidth===2){
   // At root bounded source-order pairs; deeper cuts only the current
   // row and up to two of its actual active incidence neighbours.
   if(depth!==0){const seen=new Set([row]);outer:for(let v of scoreChoices(row,a,bag))for(let j of rowList[v]){
    B.pay();if(!seen.has(j)){seen.add(j);candidates.push(j);if(candidates.length===3)break outer}
   }}
   for(let i=0;i<candidates.length;i++)for(let j=i+1;j<candidates.length;j++){
    B.pay();cut=boundaryAt(candidates[i],r,a,bag,candidates[j]);if(cut)return cut
   }
  }
  return null
 }
 // Sum actual original rows over F3; recover nonzero original
 // coefficients and selected blockers, replay via existing verifier.
 function regionObstruction(R,a,chosen){
  let rows=[];for(let t=R;t;){B.pay(w);let e=t&-t;t^=e;rows.push(rId.get(e))}
  if(rows.length%3===0)return null;
  let weights=[],coef=new Map();
  for(let j of rows){B.pay();weights.push([j,1]);for(let v of C[j]){B.pay();coef.set(v,((coef.get(v)??0)+1)%3)}}
  let core=0n,blockers=[];
  for(let [v,z] of coef){B.pay(w);if(!z)continue;if(a&vb[v])throw Error("F3 region active coefficient");
   let bad=chosen&conf[v];if(!bad||chosen&vb[v])throw Error("F3 region blocker");
   let q=bad&core||bad,blocker=q&-q;core|=blocker;blockers.push({v,blocker})
  }
  const proof={kind:"modular",p:3,weights,blockers};
  if(verifyCore(proof)!==core||(core&~chosen))throw Error("F3 region proof replay");
  stats.coverF3BoundaryRejects++;stats.coverF3BoundaryProofRows+=weights.length;
  return {count:0n,x:0n,...learn(core,proof,true)}
 }
 // A boundary-conditioned local section is identified by its exact
 // original residual row and available-column masks, not by a selected
 // support mask or an unvalidated syndrome alone.
 const fibreCap=opts.coverF3FibreMemo??0,fibreMemo=new Map();
 if(fibreCap){
  if(!boundaryCap||!Number.isSafeInteger(fibreCap)||fibreCap<1||fibreCap>2048)throw Error("F3 fibre admission");
  Object.assign(stats,{coverF3FibreQueries:0,coverF3FibrePositive:0,coverF3FibreNegative:0,coverF3FibreRebound:0,coverF3FibreRefused:0,coverF3FibrePeak:0,coverF3FibreRebindNodes:0})
 }
 // Reopen a historical row proof in the new chosen context. The old
 // proof is NOT a token for the new prefix; replace only actual
 // unavailable alternatives, verify the new source-bound conclusion.
 function rebindFibre(proof,chosen,counter='coverF3FibreRebindNodes'){
  let remaining=512;
  function rebuild(p,C){
   B.pay();if(!remaining--)return null;stats[counter]++;
   let core=0n,q;
   function blocker(v){
    B.pay(w);if(C&vb[v])return 0n;let b=C&conf[v];if(!b)return 0n;let preferred=b&core||b;return preferred&-preferred
   }
   if(p.kind==="global-cover"||p.kind==="conditioned-global"){
    const old=verifyCore(p);return old!==null&&!(old&~C)?{count:0n,x:0n,core:old,proof:p}:null
   }
   if(p.kind==="hall"){
    let blockers=[];for(let z of p.blockers){let u=blocker(z.v);if(!u)return null;core|=u;blockers.push({v:z.v,blocker:u})}
    q={kind:"hall",left:p.left,right:p.right,blockers};
   }else if(p.kind==="modular"){
    let blockers=[];B.pay(1+p.weights.length);
    for(let z of p.blockers){let u=blocker(z.v);if(!u)return null;core|=u;blockers.push({v:z.v,blocker:u})}
    q={kind:"modular",p:p.p,weights:p.weights,blockers};
   }else{
    let children=[];
    for(let z of p.children){B.pay(w);let l=vb[z.v];
     if(z.blocker){let u=blocker(z.v);if(!u)return null;core|=u;children.push({v:z.v,blocker:u})}
     else{let child=rebuild(z.child.proof,C|l);if(!child)return null;
      if(!(child.core&l))return child;core|=child.core&~l;children.push({v:z.v,child})}
    }q={row:p.row,children};
   }
   if((core&~C)||verifyCore(q)!==core)throw Error("F3 fibre rebind replay");
   return {count:0n,x:0n,core,proof:q}
  }
  return rebuild(proof,chosen)
 }
 function fibreQuery(r,a,chosen,depth,deg,bag){
  if(!r)return {count:1n,x:0n};
  let key=null;
  if(fibreCap){
   B.pay(2*w+1);key=r.toString(16)+":"+a.toString(16);stats.coverF3FibreQueries++;
   let old=fibreMemo.get(key);
   if(old){
    if(old.count){stats.coverF3FibrePositive++;return old}
    B.pay(w);if(verified.get(old.proof)!==old.core)throw Error("F3 retained fibre authority");
    if(!(old.core&~chosen)){stats.coverF3FibreNegative++;return old}
    const z=rebindFibre(old.proof,chosen);
    if(z){B.pay();fibreMemo.set(key,z);stats.coverF3FibreRebound++;return z}
    stats.coverF3FibreRefused++;
   }
  }
  let [d,b]=restrictPacked(r,a,deg,bag),z=coreVisit(r,a,chosen,depth+1,d,b);
  if(fibreCap){
   if(z.count){B.pay(w);if(z.x&~a)throw Error("F3 fibre witness outside carrier")}
   else{B.pay(w);if((z.core&~chosen)||verified.get(z.proof)!==z.core)throw Error("F3 fibre negative authority")}
   B.pay(2);if(!fibreMemo.has(key)&&fibreMemo.size>=fibreCap){B.pay();fibreMemo.delete(fibreMemo.keys().next().value)}
   fibreMemo.set(key,z);stats.coverF3FibrePeak=Math.max(stats.coverF3FibrePeak,fibreMemo.size)
  }
  return z
 }
 function conditionedBoundary(cut,r,a,chosen,depth,deg,bag,prior,added){
  if(cut.seam&r)return coreVisit(r,a,chosen,depth,deg,bag,prior,added,cut);
  const L=cut.R&r,R=r&~L;let la=0n;
  for(let t=L;t;){B.pay(w);let e=t&-t;t^=e;la|=rv[rId.get(e)]&a}
  const ra=a&~la;
  for(let t=la;t;){B.pay(w);let e=t&-t;t^=e;if(vr[vId.get(e)]&~L)throw Error("F3 boundary crossing")}
  for(let t=R;t;){B.pay(w);let e=t&-t;t^=e;if(rv[rId.get(e)]&la)throw Error("F3 boundary missing seam")}
  const rejected=regionObstruction(L,a,chosen);if(rejected)return rejected;
  let left={count:1n,x:0n},right={count:1n,x:0n};
  if(L){left=fibreQuery(L,la,chosen,depth,deg,bag);if(!left.count)return left}
  if(R){right=fibreQuery(R,ra,chosen,depth,deg,bag);if(!right.count)return right}
  B.pay(w);if(left.x&right.x)throw Error("F3 boundary overlap");
  B.pay(1+Math.ceil((left.count.toString(2).length+right.count.toString(2).length)/32)**2);
  stats.coverF3BoundaryJoins++;return {count:left.count*right.count,x:left.x|right.x}
 }
 // Retain exact suffix languages even without a detected separator.
 // The original masks are the key; selected histories are NOT keys.
 const suffixCap=opts.coverSuffixMemo??0,suffixPeriod=opts.coverSuffixPeriod??1,suffixMemo=new Map();
 if(suffixCap){
  if(!packedAdj||!cellCompose||!opts.coverReplay||!Number.isSafeInteger(suffixCap)||suffixCap<1||suffixCap>32768||!Number.isSafeInteger(suffixPeriod)||suffixPeriod<1||suffixPeriod>64)throw Error("suffix admission");
  Object.assign(stats,{coverSuffixQueries:0,coverSuffixPositive:0,coverSuffixNegative:0,coverSuffixRebound:0,coverSuffixRefused:0,coverSuffixRebindNodes:0,coverSuffixPeak:0,coverSuffixEvictions:0})
 }
 const conditionedCap=opts.coverF3Conditioned??0,conditionedSlice=opts.coverF3ConditionedSlice??100000,conditionedPeriod=opts.coverF3ConditionedPeriod??1;
 let conditionedLeft=conditionedCap,sharedDeletion=null;
 const conditionedAttempts=opts.coverF3ConditionedAttempts??64;
 if(opts.coverLongSupportRow&&(!packedAdj||!rowList))throw Error("long support row admission");
 if(opts.coverF3ConditionedReuse&&(!conditionedCap||!opts.coverLongSupportRow))throw Error("shared deletion admission");
 if(opts.coverF3ComponentTargets&&!opts.coverF3ConditionedReuse)throw Error("component targets admission");
 if(opts.coverF3ParallelPositive&&!opts.coverF3ComponentTargets)throw Error("parallel positive admission");
 if(conditionedCap){
  if(!opts.coverF3Global||!ci||!packedAdj||!cellCompose||!opts.coverReplay||!Number.isSafeInteger(conditionedCap)||conditionedCap<1||!Number.isSafeInteger(conditionedSlice)||conditionedSlice<1||conditionedSlice>10000000||!Number.isSafeInteger(conditionedPeriod)||conditionedPeriod<1||!Number.isSafeInteger(conditionedAttempts)||conditionedAttempts<1)throw Error("conditioned global admission");
  stats.coverF3Conditioned={attempts:0,positive:0,negative:0,empty:0,refused:0,work:0,maxDepth:0,components:0,discovered:0,tamper:0,sharedWork:0,sharedUses:0,sharedPrepared:false,sharedRefused:false,componentProbes:0,componentCompleted:0,componentRefused:0,componentHits:0,componentAcquisitions:0,componentEntries:0,componentDirect:0,parallelHits:0,parallelEntries:0};
 }
 function conditionedGlobal(r,a,chosen,depth){
  if(!conditionedLeft||!a||depth===0||depth%conditionedPeriod)return null;
  const S=stats.coverF3Conditioned,limit=Math.min(conditionedLeft,conditionedSlice,Math.floor(B.left/2));
  if(limit<Math.min(conditionedSlice,Math.max(1,w*4))||S.attempts>=conditionedAttempts)return null;
  const old=B.left,report={};S.attempts++;S.maxDepth=Math.max(S.maxDepth,depth);
  const z=algebraicBoundary(r,a,{cap:limit,report,chosen,shared:sharedDeletion&&!(a&~sharedDeletion.mask)?sharedDeletion:null});
  const used=old-B.left;conditionedLeft-=used;S.work+=used;
  if(report.matroidDiscovery?.status==="TREE"){S.discovered++;S.components=Math.max(S.components,report.matroidDiscovery.components??0)}
  if(report.sharedTree){S.sharedUses++;S.components=Math.max(S.components,sharedDeletion.components??0)}
  if(z?.count){S.positive++;return z}
  if(z?.proof){S.negative++;return z}
  if(report.globalCompleted&&report.globalEmpty)S.empty++;else S.refused++;
  return null;
 }
 // One complete original exact-one row exhausts all of its columns:
 // every branch after selecting one row alternative is a restriction of
 // V minus that row. Discover this common deletion carrier ONCE.
 function prepareSharedDeletion(){
  if(!opts.coverF3ConditionedReuse||!A||!R)return false;
  const S=stats.coverF3Conditioned,cap=Math.min(conditionedLeft,conditionedSlice,Math.floor(B.left/2)),stop={};let used=0;
  if(cap<=0)return false;
  function pay(n=1){if(n>cap-used)throw stop;B.pay(n);used+=n}
  try{
   let row=-1,max=0,min=Infinity;
   for(let j=0;j<m;j++){
    pay(w);if(C[j].length<2)return false;let large=0,small=0;
    for(let v of C[j]){pay();if(rowList[v].length>4)large++;else small++}
    if(large>max||large===max&&large>0&&small<min){row=j;max=large;min=small}
   }
   if(row<0)return false;
   const mask=A&~rv[row],ids=[];
   for(let t=mask;t;){pay(w);let l=t&-t;t^=l;ids.push(vId.get(l))}
   if(!ids.length)return false;
   const z=require('./check_pnp_matroid_discovery_20261209.js').discover(ids,rowList,opts.coverF3AlgebraicWidth??3,pay,12,!!opts.coverF3ComponentTargets);
   if(z.status!=="TREE"){S.sharedRefused=true;return false}
   sharedDeletion={mask,tree:z.tree,row,components:z.components,projection:z.projection,memo:new Map()};
   S.sharedPrepared=true;S.sharedComponents=z.components;return true
  }catch(e){if(e!==stop&&!(e instanceof RangeError))throw e;S.sharedRefused=true;return false}
  finally{conditionedLeft-=used;S.work+=used;S.sharedWork+=used}
 }
 function coreVisit(r,a,chosen,depth,deg,bag,prior=null,added=0n,pending=null){
  if(!suffixCap||!r||pending||depth%suffixPeriod!==0)return coreVisitRaw(r,a,chosen,depth,deg,bag,prior,added,pending);
  B.pay(w);const key=(r<<BigInt(n))|a;stats.coverSuffixQueries++;let old=suffixMemo.get(key);
  if(old){
   if(old.count){B.pay(w);if(old.x&~a)throw Error("suffix positive authority");stats.coverSuffixPositive++;return old}
   B.pay(w);if(verified.get(old.proof)!==old.core)throw Error("suffix negative authority");
   if(!(old.core&~chosen)){stats.coverSuffixNegative++;return old}
   let z=rebindFibre(old.proof,chosen,"coverSuffixRebindNodes");
   if(z){B.pay();suffixMemo.set(key,z);stats.coverSuffixRebound++;return z}
   stats.coverSuffixRefused++;
  }
  let z=coreVisitRaw(r,a,chosen,depth,deg,bag,prior,added,pending);
  B.pay(w);if(z.count){if(z.x&~a)throw Error("suffix carrier")}else if((z.core&~chosen)||verified.get(z.proof)!==z.core)throw Error("suffix proof");
  B.pay(2);if(!suffixMemo.has(key)&&suffixMemo.size>=suffixCap){B.pay();suffixMemo.delete(suffixMemo.keys().next().value);stats.coverSuffixEvictions++}
  suffixMemo.set(key,z);stats.coverSuffixPeak=Math.max(stats.coverSuffixPeak,suffixMemo.size);return z
 }
 function coreVisitRaw(r,a,chosen,depth,deg,bag,prior=null,added=0n,pending=null){
  B.pay(w);stats.coverNodes++;stats.coverDepth=Math.max(stats.coverDepth,depth);
  if(!r)return {count:1n,x:0n};
  const probe=opts.coverDeltaCore?ci.probe(chosen,prior,added):{hit:ci.find(chosen),token:null};let hit=probe.hit;
  if(hit!==null){stats.coverCoreHits++;return {count:0n,x:0n,core:learned[hit],proof:proofs[hit]}}
  let degree=0;while(!degreeNonempty(bag,degree)){B.pay();degree++;if(degree>n)throw Error("cover bucket")}
  let row=packedDegree?degreeRows(bag,degree).next().value:rId.get(bag[degree]&-bag[degree]),best=rv[row]&a;
  if(conditionedCap&&degree>0&&!pending){const z=conditionedGlobal(r,a,chosen,depth);if(z)return z}
  if(hallPeriod&&part!==null&&degree>1&&depth%hallPeriod===0){
   stats.coverHallCoreCalls++;for(let p=0;p<2;p++)for(let q=p+1;q<3;q++){
    stats.coverHallCorePairs++;let z=projected(r,a,p,q,chosen);
    if(z){stats.coverDead++;return {count:0n,x:0n,...z}}
   }
  }
  if(oddPeriod&&degree===2&&bag.counts[2]>=3&&(depth%oddPeriod===0)){
   const proof=oddNormal(r,a,chosen,bag);
   if(proof){stats.coverDead++;return {count:0n,x:0n,...proof}}
  }
  if(rankCap&&tripleSource&&degree>1){
   B.pay(bag.counts.length);stats.coverF3RankChecks++;let rows=0,incidences=0;
   for(let d=0;d<bag.counts.length;d++){rows+=bag.counts[d];incidences+=d*bag.counts[d]}
   // Number of active triples = sum of degrees / 3. The constant
   // collective normal is already present; test when columns are
   // fewer than rows-1, and only within the explicit row cap.
   if(incidences%3)throw Error('F3 rank degree invariant');
   if(rows<=rankCap&&incidences<3*(rows-1)){
    stats.coverF3RankEligible++;const proof=localMod(a,chosen,bag,degree,r);
    if(proof){stats.coverDead++;return {count:0n,x:0n,...proof}}
   }
  }
  if(opts.coverLocalMod&&degree>1&&degree<=3){const proof=localMod(a,chosen,bag,degree);if(proof){stats.coverDead++;return {count:0n,x:0n,...proof}}}
  if(opts.coverTie&&degree>1){
   // Most constraining tied row: larger total overlap with current
   // choices in the other rows of its candidate triples.
   let score=-1;const sums=rowList?new Map():null;
   for(let j of degreeRows(bag,degree)){let e=rb[j],value=0;
    for(let v of scoreChoices(j,a,bag)){
     if(sums){
      B.pay();let s=sums.get(v);
      if(s===undefined){s=0;for(let k of rowList[v]){B.pay();if(packedDegree&&deg[k]<0)throw Error('available touches covered');s+=deg[k]}B.pay();sums.set(v,s);stats.coverScalarScores++}else stats.coverScalarHits++;
      B.pay();value+=s-deg[j]
     }else for(let p=vr[v]&~e;p;){B.pay(w);let z=p&-p;p^=z;value+=deg[rId.get(z)]}
    }
    if(value>score){score=value;row=j;best=rv[j]&a}
   }
  }
  // Root-only original row order: prioritize rows containing many
  // long-support columns. No planted model or synthetic gate IDs.
  if(opts.coverLongSupportRow&&depth===0&&degree>1){
   let max=-1,min=Infinity,chosenRow=row;
   for(let j=0;j<m;j++){if(!(r&rb[j]))continue;B.pay(w);let large=0,small=0;
    for(let v of scoreChoices(j,a,bag)){B.pay();if(rowList[v].length>4)large++;else small++}
    if(large>max||large===max&&small<min){max=large;min=small;chosenRow=j}
   }
   if(max>0){row=chosenRow;degree=deg[row];best=rv[row]&a;stats.coverLongSupportRow={row,large:max,small:min};if(sharedDeletion&&row!==sharedDeletion.row)throw Error("shared deletion row") }
  }
  if(!pending&&islandCap&&degree>1&&depth%4===0){
   let island=smallIsland(row,r,a,bag);
   if(island){
    stats.coverIslandSplits++;stats.coverIslandRows+=island.rows;
    let rr=r&~island.r,aa=a&~island.a;
    let [d1,b1]=restrictPacked(island.r,island.a,deg,bag),left=coreVisit(island.r,island.a,chosen,depth+1,d1,b1);
    if(!left.count)return left;
    let [d2,b2]=restrictPacked(rr,aa,deg,bag),right=coreVisit(rr,aa,chosen,depth+1,d2,b2);
    if(!right.count)return right;
    B.pay(w);if(left.x&right.x)throw Error("island witness overlap");
    B.pay(1+Math.ceil((left.count.toString(2).length+right.count.toString(2).length)/32)**2);
    return {count:left.count*right.count,x:left.x|right.x}
   }
  }
  let boundary=pending;
  if(boundary){
   const s=boundary.seam&r;if(!s)throw Error("pending seam");
   // A pre-existing zero-degree row already refutes the branch.
   if(degree!==0){B.pay(w);row=rId.get(s&-s);degree=deg[row];best=rv[row]&a;stats.coverF3PendingRows++}
   else boundary=null;
  }else if(boundaryCap&&tripleSource&&degree>1&&depth%8===0){
   boundary=boundaryDiscover(row,r,a,bag,depth);
   if(boundary){row=boundary.row;degree=deg[row];best=rv[row]&a;stats.coverF3BoundaryCuts++;if(boundary.double)stats.coverF3DoubleCuts++}
  }
  let count=0n,x=0n,core=0n,children=[];
  let blocked=[];
  function collectBlocked(){for(let t=rv[row]&~best;t;){B.pay(w);let l=t&-t;t^=l;let v=vId.get(l),bad=chosen&conf[v];if(!bad)throw Error("cover blocker");if(opts.coverMinCore)blocked.push({v,bad});else{let blocker=bad&-bad;core|=blocker;children.push({v,blocker})}}}
  // Only min-core mode can defer blocked alternatives without changing
  // proof child order. A witness/backjump has no row proof to construct.
  if(!(opts.coverDeferredProof&&opts.coverMinCore))collectBlocked();
  // The optional value policy uses the source incidence only. It never
  // receives a planted endpoint. Every original branch remains available.
  let choices=null;
  if(opts.coverCellOrder&&degree>1){
   if(!packedAdj)throw Error("cell order requires packed adjacency");
   choices=[];
   // All source alternatives retained. No endpoint, random seed or
   // model count enters the ordering. Scores use the actual row degree
   // displacement of each original compatible candidate.
   for(let v of scoreChoices(row,a,bag)){
    let losses=new Map(),dead=0,forced=0,pressure=0,own=0;
    for(let j of rowList[v]){B.pay();own+=deg[j]}
    for(let u of confList[v]){B.pay();let i=u-1;if(!(bag.aw[i>>>5]&(1<<(i&31))))continue;
     for(let j of rowList[u]){B.pay();if(deg[j]<0||rowList[v].includes(j))continue;losses.set(j,(losses.get(j)??0)+1)}
    }
    for(let [j,d] of losses){B.pay();let remain=deg[j]-d;if(remain<0)throw Error("projected degree");if(remain===0)dead++;else if(remain===1)forced++;pressure+=Math.floor(256*d/deg[j])}
    choices.push({l:vb[v],dead,forced,pressure,own})
   }
   choices.sort((u,v)=>{B.pay();return u.dead-v.dead||(opts.coverCellOrder==="force"?v.forced-u.forced:opts.coverCellOrder==="slack"?u.forced-v.forced:0)||(opts.coverCellOrder==="pressure"?v.pressure-u.pressure:u.pressure-v.pressure)||u.own-v.own||(u.l<v.l?-1:1)})
  }else if(opts.coverValue&&degree>1){
   choices=[];for(let c=best;c;){B.pay(w);let l=c&-c;c^=l;let v=vId.get(l),cost=0;
    for(let t=a&conf[v];t;t&=t-1n){B.pay(w);cost++}
    choices.push({l,cost})}
   choices.sort((u,v)=>{B.pay();return (opts.coverValue==="most"?v.cost-u.cost:u.cost-v.cost)||(u.l<v.l?-1:1)})
  }
  const parallel=opts.coverF3ParallelPositive&&depth===0?new Map():null;
  for(let c=best,i=0;c;){B.pay(w);let l=choices?choices[i++].l:c&-c;c^=l;let v=vId.get(l);stats.coverBranches++;
   // Identical original support implies identical conflict posting and
   // complete continuation masks. Only positive results may be reused;
   // original negative branches still need original blocker authority.
   if(parallel){
    B.pay(w);const z=parallel.get(vr[v]);
    if(z){
     if(z.x&l)throw Error("parallel witness overlap");
     B.pay(w+1+Math.ceil((count.toString(2).length+z.count.toString(2).length)/32));
     if(!count)x=z.x|l;count+=z.count;stats.coverF3Conditioned.parallelHits++;
     if(opts.coverFirst)return {count,x};continue
    }
   }
   let owned=Boolean(opts.coverOwnedForces&&degree===1);
   let [rr,aa,d,b,T]=packedDegree?updatePacked(r,a,v,deg,bag,owned):opts.coverTrail?updateTrail(r,a,v,deg,bag):update(r,a,v,deg,bag,owned);
   const z=boundary?conditionedBoundary(boundary,rr,aa,chosen|l,depth+1,d,b,probe.token,l):coreVisit(rr,aa,chosen|l,depth+1,d,b,probe.token,l);
   if(T){if(T.packed)undoPacked(deg,bag,T.mark);else undoTrail(deg,bag,T)}
   if(z.count){if(parallel){B.pay(w);parallel.set(vr[v],z);stats.coverF3Conditioned.parallelEntries=parallel.size}if(!count)x=z.x|l;count+=z.count;if(opts.coverFirst)return {count,x};continue}
   if((z.core&~(chosen|l))!==0n)throw Error("child core outside branch");
   if(!(z.core&l)){if(count)throw Error("inconsistent core");stats.coverCoreBackjumps++;return z}
   core|=z.core&~l;children.push({v,child:z});
  }
  if(count)return {count,x};
  if(opts.coverDeferredProof&&opts.coverMinCore)collectBlocked();
  if(opts.coverMinCore){
   let unresolved=[];
   for(let c of blocked){B.pay(w);let z=c.bad&core;if(z)children.push({v:c.v,blocker:z&-z});else unresolved.push(c)}
   while(unresolved.length){
    let score=new Map(),best=0n,max=0;
    for(let c of unresolved)for(let t=c.bad;t;){B.pay(w);let z=t&-t;t^=z;let d=(score.get(z)??0)+1;score.set(z,d);if(d>max||d===max&&z<best){best=z;max=d}}
    if(!best)throw Error("empty blocker cover");core|=best;let next=[];
    for(let c of unresolved){B.pay(w);if(c.bad&best)children.push({v:c.v,blocker:best});else next.push(c)}unresolved=next;
   }
  }
  let covered=0n,replay=0n;for(let c of children){B.pay(w);stats.coverCoreChecks++;let l=vb[c.v];if(!(rv[row]&l)||(covered&l))throw Error("cover proof alternative");covered|=l;
   if(c.blocker){let u=c.blocker;if(u===l||!(u&conf[c.v])||(u&(u-1n))||!(chosen&u))throw Error("cover proof blocker");replay|=u}
   else{if(c.child.count||!(c.child.core&l))throw Error("cover proof child");
    if(cellCompose){B.pay();if(verified.get(c.child.proof)!==c.child.core)throw Error("missing retained child receipt");stats.coverCellEdges++}
    replay|=c.child.core&~l}
  }
  if(covered!==rv[row]||replay!==core||(core&~chosen))throw Error("cover proof replay");
  const proof={row,children};
  // The original local row replay is the constructor of the section:
  // all children carry checked source-bound conclusions. Retain that
  // conclusion now rather than reconstructing the interior at publication.
  if(cellCompose){B.pay();verified.set(proof,core);stats.coverCellNodes++}
  const result=learn(core,proof,degree!==1);stats.coverDead++;return {count:0n,x:0n,...result}
 }
 // Reopen exactly the dependency closure of live roots, without treating
 // a recyclable query slot as a proof coordinate. The local source scope
 // binds original normalized rows and fixed pins; no cross-source codec.
 const scope={n,H,C,fixed};
 function snapshotProofs(roots){
  const nodes=[],seen=new Map();
  function pack(p){
   B.pay();if(seen.has(p))return seen.get(p);
   let cell;
   if(p.kind==="global-cover"){
    cell={kind:"global-cover",tree:copyGlobalTree(p.tree,B)}
   }else if(p.kind==="conditioned-global"){
    B.pay(w);cell={kind:"conditioned-global",selected:p.selected,tree:copyGlobalTree(p.tree,B)}
   }else if(p.kind==="hall"){
    B.pay(2*w+1+2*p.blockers.length);cell={kind:"hall",left:p.left,right:p.right,blockers:p.blockers.map(x=>({...x}))}
   }else if(p.kind==="modular"){
    B.pay(1+p.weights.length+2*p.blockers.length);
    cell={kind:"modular",p:p.p,weights:p.weights.map(x=>x.slice()),blockers:p.blockers.map(x=>({...x}))}
   }else{
    B.pay(1+p.children.length);
    cell={row:p.row,children:p.children.map(c=>c.blocker?{v:c.v,blocker:c.blocker}:{v:c.v,ref:pack(c.child.proof)})}
   }
   let id=nodes.length;B.pay();nodes.push(cell);seen.set(p,id);return id
  }
  B.pay(1+roots.length);return {scope,nodes,roots:roots.map(z=>({ref:pack(z.proof),core:z.core}))}
 }
 function reopenSnapshot(frame){
  B.pay();if(!frame||frame.scope!==scope||!Array.isArray(frame.nodes)||!Array.isArray(frame.roots))return null;
  const cells=[];
  for(let node of frame.nodes){
   B.pay();if(!node)return null;let proof;
   if(node.kind==="global-cover"){
    proof={kind:"global-cover",tree:node.tree}
   }else if(node.kind==="conditioned-global"){
    if(typeof node.selected!=="bigint")return null;B.pay(w);proof={kind:"conditioned-global",selected:node.selected,tree:node.tree}
   }else if(node.kind==="hall"){
    if(typeof node.left!=="bigint"||typeof node.right!=="bigint"||!Array.isArray(node.blockers)||node.blockers.some(x=>!x||typeof x.blocker!=="bigint"))return null;
    B.pay(2*w+1+2*node.blockers.length);proof={kind:"hall",left:node.left,right:node.right,blockers:node.blockers.map(x=>({...x}))}
   }else if(node.kind==="modular"){
    if(!Array.isArray(node.weights)||!Array.isArray(node.blockers)||node.weights.some(x=>!Array.isArray(x)||x.length!==2)||node.blockers.some(x=>!x||typeof x.blocker!=="bigint"))return null;
    B.pay(1+node.weights.length+2*node.blockers.length);
    proof={kind:"modular",p:node.p,weights:node.weights.map(x=>x.slice()),blockers:node.blockers.map(x=>({...x}))}
   }else{
    if(!Array.isArray(node.children))return null;let children=[];
    for(let c of node.children){
     B.pay();if(!c||!Number.isSafeInteger(c.v))return null;
     if(Object.hasOwn(c,"blocker")){
      if(typeof c.blocker!=="bigint"||c.blocker<=0n||Object.hasOwn(c,"ref"))return null;
      children.push({v:c.v,blocker:c.blocker})
     }else{
      if(!Number.isSafeInteger(c.ref)||c.ref<0||c.ref>=cells.length)return null;
      children.push({v:c.v,child:cells[c.ref]})
     }
    }
    proof={row:node.row,children}
   }
   let core=verifyCore(proof);if(core===null)return null;
   B.pay();cells.push({count:0n,core,proof})
  }
  let roots=[];
  for(let r of frame.roots){B.pay();if(!r||!Number.isSafeInteger(r.ref)||r.ref<0||r.ref>=cells.length||cells[r.ref].core!==r.core)return null;roots.push(cells[r.ref])}
  return roots
 }
 // §141: existing F3 syndrome fold, specialized to original positive
 // column incidences. Each local lift is acquired by this SAME cover
 // receiver on the exact labelled local source; only positive globally
 // replayed results are returned. Refusal/empty fold falls through to
 // the original proof-carrying receiver (no fabricated global core).
 function algebraicBoundary(R,A,conditioned=null){
  const cap=conditioned?.cap??opts.coverF3Algebraic??0,width=opts.coverF3AlgebraicWidth??3;
  if(!cap)return null;
  if(!ci||!packedAdj||!cellCompose||!opts.coverReplay||!Number.isSafeInteger(cap)||cap<1||cap>10000000||!Number.isSafeInteger(width)||width<0||width>6)throw Error("F3 algebraic admission");
  const P=new K.Work(Math.min(cap,B.left)),start=P.left,pay=(n=1)=>P.pay(n),S={work:0,candidates:0,rankRefusals:0,charts:0,labels:0,booleanLabels:0,localCalls:0,localWitnesses:0,localEmpty:0,localUnknown:0,joined:0,maxShared:0,best:null};
  if(!conditioned)stats.coverF3Algebraic=S;
  const support=z=>z[0]|z[1],neg=z=>[z[1],z[0]],add=(x,y)=>[(x[0]&~support(y))|(~support(x)&y[0])|(x[1]&y[1]),(x[1]&~support(y))|(~support(x)&y[1])|(x[0]&y[0])];
  const zero=()=>[0n,0n];
  function insert(piv,z,s=null){
   while(support(z)){
    pay(3*w);let t=1n<<BigInt(support(z).toString(2).length-1),old=piv.get(t),two=Boolean(z[1]&t);
    if(!old){if(two){z=neg(z);if(s)s=neg(s)}piv.set(t,{z,s});return {independent:true}}
    let a=two?old.z:neg(old.z);z=add(z,a);if(s)s=add(s,two?old.s:neg(old.s))
   }return {independent:false,s}
  }
  function basis(V){const piv=new Map(),out=[];for(let v of V){pay(w);if(insert(piv,[vr[v],0n]).independent)out.push(v)}return out}
  function pop(x){let n=0;while(x){pay(w);x&=x-1n;n++}return n}
  function prepareChart(L,Q){
   const UL=basis(L),UR=basis(Q),piv=new Map(),dirs=[];
   for(let v of UL){let z=[vr[v],0n];if(!insert(piv,z,z).independent)throw Error("F3 left basis")}
   for(let v of UR){const z=insert(piv,[vr[v],0n],zero());if(!z.independent){if(!support(z.s))throw Error("F3 boundary zero direction");dirs.push(z.s)}}
   if(dirs.length!==UL.length+UR.length-piv.size)throw Error("F3 dimension");
   return {piv,dirs,d:dirs.length,rankL:UL.length,rankR:UR.length,rank:piv.size}
  }
  function openChart(H,target){
   let {piv,dirs,d,rankL,rankR,rank}=H,t=[target,0n],s=zero();while(support(t)){
    pay(3*w);let bit=1n<<BigInt(support(t).toString(2).length-1),old=piv.get(bit);
    if(!old)return {d,empty:true,rankL,rankR,rank};
    let two=Boolean(t[1]&bit);t=add(t,two?old.z:neg(old.z));s=add(s,two?old.s:neg(old.s))
   }
   return {d,base:neg(s),dirs,rankL,rankR,rank}
  }
  function chart(L,Q){return openChart(prepareChart(L,Q),R)
  }
  function local(V,label){
   if(!label)return {count:1n,x:0n};
   const vars=[],posting=new Map();for(let t=label;t;){pay(w);let l=t&-t;t^=l;posting.set(rId.get(l),[])}
   for(let v of V){pay(w);if(vr[v]&~label)continue;vars.push(v);let i=vars.length;for(let j of rowList[v]){pay();posting.get(j).push(i)}}
   let F=[];for(let row of posting.values()){pay(1+row.length*row.length);if(!row.length){S.localEmpty++;return {count:0n,x:0n}}F.push(row);for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++)F.push([-row[i],-row[j]])}
   S.localCalls++;const got=hyperTrade(K,vars.length,{F},P.left,{quotient:true,cover:true,coverCore:true,coverFirst:opts.coverFirst,coverTie:true,coverMinCore:true,coverMemo:64,coverCoreWidth:3,coverReplay:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverCellCompose:true,coverWidthGate:true});
   pay(got.work);
   if(got.status!=="WITNESS"){
    if(got.reason==="cover obstruction exhausted"||got.reason==="unit conflict"){S.localEmpty++;return {count:0n,x:0n}}
    S.localUnknown++;return null
   }
   let bits=BigInt(got.witness),x=0n,covered=0n;
   for(let i=0;i<vars.length;i++){pay(w);if(bits&(1n<<BigInt(i))){let v=vars[i];if(covered&vr[v])throw Error("F3 local overlap");covered|=vr[v];x|=vb[v]}}
   if(covered!==label)throw Error("F3 local coverage");
   S.localWitnesses++;return {x,count:opts.coverFirst?1n:BigInt(got.stats.coverCount)}
  }
  // §142: retain charts independently of target, and exact local
  // sections under original eligible-column and row masks.
  const recursive=opts.coverF3Recursive??0;
  if(recursive&&(!Number.isSafeInteger(recursive)||recursive<1||recursive>12))throw Error("F3 recursive depth");
  const sections=new Map(),tree=new Map(),maxEntries=512;
  if(recursive)Object.assign(S,{sectionQueries:0,sectionHits:0,sectionEmptyHits:0,sectionPeak:0,chartBuilds:0,chartHits:0,recursiveJoins:0,recursiveDepth:0,directLeaves:0,leafCalls:0,balancedRefusals:0,rootCandidates:[]});
  function save(M,key,val){pay(2);if(!M.has(key)&&M.size>=maxEntries){pay();M.delete(M.keys().next().value)}M.set(key,val)}
  function carrier(V){let mask=0n;for(let v of V){pay(w);mask|=vb[v]}return mask}
  function partition(V,key){
   pay();if(tree.has(key)){S.chartHits++;return tree.get(key)}
   let candidates=[],seen=new Set(),set=new Set(V),colors=new Map(),ok=true;pay(V.length);
   for(let v of V)if(!colors.has(v)){colors.set(v,0);let queue=[v];for(let i=0;i<queue.length;i++){let u=queue[i];for(let j of rowList[u]){
    pay();if(C[j].length!==2)continue;let h=C[j][0]===u?C[j][1]:C[j][0];if(!set.has(h))continue;let bit=1-colors.get(u);
    if(colors.has(h)){if(colors.get(h)!==bit)ok=false}else{colors.set(h,bit);queue.push(h)}
   }}}
   if(ok){let L=[],Q=[];for(let v of V){pay();(colors.get(v)?Q:L).push(v)}candidates.push([L,Q])}
   let order=[],visited=new Set(),rowsSeen=new Set();
   for(let v of V){pay();if(visited.has(v))continue;visited.add(v);let queue=[v];for(let i=0;i<queue.length;i++){let u=queue[i];order.push(u);for(let j of rowList[u]){
    pay();if(rowsSeen.has(j))continue;rowsSeen.add(j);for(let h of C[j]){pay();if(set.has(h)&&!visited.has(h)){visited.add(h);queue.push(h)}}
   }}}
   let sorted=V.slice();pay(V.length);sorted.sort((u,v)=>{pay();return rowList[u][0]-rowList[v][0]||u-v});
   for(let seq of [order,sorted,V]){pay(seq.length);let h=Math.floor(seq.length/2);candidates.push([seq.slice(0,h),seq.slice(h)])}
   let best=null;
   for(let [L,Q] of candidates){
    if(Math.min(L.length,Q.length)*4<V.length){S.balancedRefusals++;continue}
    let lm=carrier(L),rm=carrier(Q),id=lm<rm?lm:rm;if((lm&rm)||(lm|rm)!==key)throw Error("recursive partition");
    if(seen.has(id))continue;seen.add(id);S.candidates++;
    let H=prepareChart(L,Q);S.chartBuilds++;
    let score=H.d*Math.log2(3)+Math.max(L.length-H.rankL,Q.length-H.rankR);
    let item={L,Q,H,lm,rm,score};
    if(key===A)S.rootCandidates.push({left:L.length,right:Q.length,d:H.d,rankL:H.rankL,rankR:H.rankR,score});
    if(H.d>width){S.rankRefusals++;continue}
    if(!best||score<best.score)best=item;
    if(best&&best.H.d===0&&Math.abs(L.length-Q.length)<=1)break
   }
   save(tree,key,best);return best
  }
  function section(V,label,depth){
   pay(w);S.sectionQueries++;S.recursiveDepth=Math.max(S.recursiveDepth,depth);
   if(!label)return {count:1n,x:0n};
   let eligible=[],union=0n,key=0n,groups=new Map(),disjoint=true;
   for(let v of V){pay(w);let z=vr[v];if(z&~label)continue;eligible.push(v);key|=vb[v];
    let old=groups.get(z);if(old){pay();old.n++;continue}
    if(union&z)disjoint=false;union|=z;groups.set(z,{n:1,v})
   }
   let id=key.toString(16)+":"+label.toString(16);pay(2*w+1);
   if(sections.has(id)){S.sectionHits++;let old=sections.get(id);if(!old.count)S.sectionEmptyHits++;return old}
   let result=null;
   if(union!==label)result={count:0n,x:0n};
   else if(disjoint){
    // Each disjoint nonempty support class contributes exactly one
    // distinct original column, not one quotient representative.
    let x=0n,count=1n;for(let g of groups.values()){pay(w+1+Math.ceil((count.toString(2).length+Math.ceil(Math.log2(g.n+1)))/32));x|=vb[g.v];if(!opts.coverFirst)count*=BigInt(g.n)}
    S.directLeaves++;result={count,x}
   }else if(depth<recursive&&eligible.length>=6){
    // Open a retained chart on the parent carrier before conditionally
    // refining to eligible columns. Equal eligible sets with a feasible
    // label already determine that label; only the parent carrier can
    // actually share a chart across different feasible targets.
    const parentKey=opts.coverF3ParentChart?carrier(V):key;
    let part=partition(opts.coverF3ParentChart?V:eligible,parentKey);
    if(!part&&parentKey!==key){S.conditionalRefinements=(S.conditionalRefinements??0)+1;part=partition(eligible,key)}
    if(part){
     let ch=openChart(part.H,label);S.charts++;
     if(ch.empty)result={count:0n,x:0n};
     else{
      let count=0n,x=0n,unknown=false;
      function visit(i,s){
       pay(w);if(i<ch.dirs.length){for(let j=0,t=s;j<3;j++,t=add(t,ch.dirs[i])){pay(w);if(visit(i+1,t)&&opts.coverFirst)return true}return false}
       S.labels++;if(s[1]||(s[0]&~label))return false;S.booleanLabels++;
       let l=section(part.L,s[0],depth+1);if(!l){unknown=true;return false}if(!l.count)return false;
       let r=section(part.Q,label&~s[0],depth+1);if(!r){unknown=true;return false}if(!r.count)return false;
       pay(w+1+Math.ceil((l.count.toString(2).length+r.count.toString(2).length+count.toString(2).length)/32)**2);
       if(l.x&r.x)throw Error("recursive overlap");if(!count)x=l.x|r.x;count+=l.count*r.count;S.joined++;S.recursiveJoins++;return true
      }
      visit(0,ch.base);if(!unknown||opts.coverFirst&&count)result={count,x}
     }
    }
   }
   // Never repeat the entire original problem inside the prepass.
   if(result===null&&depth!==0){S.leafCalls++;result=local(eligible,label)}
   if(result!==null)save(sections,id,result);S.sectionPeak=Math.max(S.sectionPeak,sections.size);
   return result
  }
  // §143: fixed original-carrier decomposition; every chart is against
  // the entire active-source complement, never just the sibling.
  // Donor trees use original variable IDs as leaves. No claimed width
  // or cached label is trusted. Refusal and empty result use old receiver.
  function globalSection(V){
   Object.assign(S,{globalAttempts:0,globalCharts:0,globalWidth:0,globalPairs:0,globalEntries:0,globalPeak:0,globalCompleted:false,globalEmpty:false});
   if(!V.length)return null;
   const active=new Set(V);pay(V.length);
   const rankMode=opts.coverF3GlobalRankChart===true;
   function build(order,l=0,r=order.length){
    pay();if(r-l===1)return order[l];let m=Math.floor((l+r)/2);
    return [build(order,l,m),build(order,m,r)]
   }
   function prepare(tree){
    let seen=new Set();
    function walk(t){
     pay();
     if(Number.isSafeInteger(t)){
      if(!active.has(t)||seen.has(t))throw Error("global decomposition leaf");
      seen.add(t);return {v:t,basis:[t]}
     }
     if(!Array.isArray(t)||t.length!==2)throw Error("global decomposition binary node");
     const L=walk(t[0]),Q=walk(t[1]);
     return {L,Q,basis:rankMode?basis(L.basis.concat(Q.basis)):null}
    }
    const root=walk(tree);if(seen.size!==V.length)throw Error("global decomposition missing leaf");return root
   }
   function admit(node,out){
    // Bottom-up inside bases and top-down outside bases: span is
    // preserved, including rank-deficient original duplicate columns.
    const h=openChart(prepareChart(node.basis,out),R);S.globalCharts++;
    S.globalWidth=Math.max(S.globalWidth,h.d);
    if(h.d>width)return false;
    node.chart=h;
    if(node.v!==undefined)return true;
    return admit(node.L,basis(out.concat(node.Q.basis)))&&admit(node.Q,basis(out.concat(node.L.basis)))
   }
   // All global cuts are projections of ONE original affine fibre.
   // The pivot provenance is packed in original column coordinates.
   function kernelChart(early){
    const piv=new Map(),post=new Map(),orig=new Map();
    for(let v of V){pay();post.set(v,new Map())}
    let k=0;
    function distribute(z,fn){
     for(let i=0;i<2;i++)for(let t=z[i];t;){
      pay(w);let bit=t&-t;t^=bit;let v=vId.get(bit);
      if(!active.has(v))throw Error("global kernel provenance");
      fn(v,i?[0n,vr[v]]:[vr[v],0n])
     }
    }
    for(let v of V){
     pay(w);let z=insert(piv,[vr[v],0n],[vb[v],0n]);
     if(!z.independent){
      let id=k++,check=zero(),projected=early.map(()=>zero());pay(early.length);
      distribute(z.s,(u,s)=>{
       pay(w);post.get(u).set(id,s);check=add(check,s);
       for(let i=0;i<early.length;i++){pay(w);if(!early[i].blocked&&(early[i].mask&vb[u]))projected[i]=add(projected[i],s)}
      });
      if(support(check))throw Error("global kernel relation");
      for(let i=0;i<early.length;i++){
       pay();let cut=early[i];if(cut.blocked)continue;
       insert(cut.piv,projected[i]);
       if(cut.piv.size>width){cut.blocked=true;S.globalEarlyCutRanks[i]=cut.piv.size;S.globalEarlyRelations=id+1}
      }
      // A partial collection of independently projected global kernel
      // relations already certifies these candidate cuts too wide.
      // This is NOT a branch-width lower bound over other trees.
      if(early.length&&early.every(c=>c.blocked)){
       S.globalReason="candidate root cuts";S.rankRefusals+=early.length;
       return {refused:true}
      }
     }
    }
    S.globalKernelRank=piv.size;S.globalKernelNullity=k;
    if(piv.size+k!==V.length)throw Error("global kernel dimension");
    let t=openChart({piv,dirs:[],d:0,rankL:piv.size,rankR:0,rank:piv.size},R);
    if(t.empty)return null;
    let check=zero();distribute(t.base,(v,s)=>{pay(w);orig.set(v,s);check=add(check,s)});
    if(check[0]!==R||check[1])throw Error("global kernel affine origin");
    return {post,orig}
   }
   function admitKernel(node,Kc){
    let base,M;
    if(node.v!==undefined){
     base=Kc.orig.get(node.v)??zero();let p=Kc.post.get(node.v);pay(1+p.size);M=new Map(p)
    }else{
     let l=admitKernel(node.L,Kc);if(!l)return null;
     let q=admitKernel(node.Q,Kc);if(!q)return null;
     pay(w);base=add(l.base,q.base);
     if(l.M.size<q.M.size)[l,q]=[q,l];
     M=l.M;
     for(let [j,s] of q.M){
      pay(w);let t=add(M.get(j)??zero(),s);
      if(support(t))M.set(j,t);else M.delete(j)
     }
    }
    // Eliminate projected dependency contributions, not the whole
    // complement. Internal relations cancel at the first containing node.
    const piv=new Map();
    for(let z of M.values()){pay(w);insert(piv,z)}
    let d=piv.size;S.globalCharts++;S.globalWidth=Math.max(S.globalWidth,d);
    if(d>width)return null;
    pay(d);node.chart={base,dirs:[...piv.values()].map(x=>x.z),piv,d,empty:false};
    S.globalKernelProjected=(S.globalKernelProjected??0)+M.size;
    return {base,M}
   }
   function labels(h){
    const out=new Set();
    if(h.empty)return out;
    function emit(s){pay(w);S.labels++;if(!s[1]&&!(s[0]&~R)){out.add(s[0]);S.booleanLabels++}}
    if(opts.coverF3GlobalTernaryLabels){
     function visit(i,s){pay(w);if(i===h.d){emit(s);return}
      for(let j=0,t=s;j<3;j++,t=add(t,h.dirs[i]))visit(i+1,t)}
     visit(0,h.base);return out
    }
    // Pivot coordinates are an information set for the affine chart.
    // Enumerate only the two Boolean values at each pivot, not 3^d
    // coefficients, then check the remaining original row coordinates.
    const piv=h.piv??new Map();
    if(!h.piv)for(let z of h.dirs){pay(w);if(!insert(piv,z).independent)throw Error("global label dependence")}
    if(piv.size!==h.d)throw Error("global label dimension");
    let P=[...piv.keys()];pay(P.length);
    P.sort((x,y)=>{pay(w);return x>y?-1:x<y?1:0});
    function visit(i,s){
     pay(w);if(i===P.length){emit(s);return}
     let b=P[i],z=piv.get(b).z,c=s[0]&b?1:s[1]&b?2:0;
     for(let v=0;v<2;v++){
      let d=(v-c+3)%3;
      visit(i+1,d===0?s:add(s,d===1?z:neg(z)))
     }
    }
    visit(0,h.base);
    if(opts.coverF3GlobalLabelAudit){
     let ref=new Set();
     function audit(i,s){pay(w);if(i===h.d){if(!s[1]&&!(s[0]&~R))ref.add(s[0]);return}
      for(let j=0,t=s;j<3;j++,t=add(t,h.dirs[i]))audit(i+1,t)}
     audit(0,h.base);if(ref.size!==out.size)throw Error("global Boolean label cardinality");
     for(let s of ref){pay(w);if(!out.has(s))throw Error("global Boolean information set")}
     S.globalLabelAudits=(S.globalLabelAudits??0)+1
    }
    return out
   }
   function run(node){
    let allowed=labels(node.chart),T=new Map();
    if(!allowed.size)return T;
    function put(s,count,x){
     pay(w+1+Math.ceil(count.toString(2).length/32));
     if(!allowed.has(s))return;
     let old=T.get(s);
     if(old){if(!opts.coverFirst){pay(1+Math.ceil((old.count.toString(2).length+count.toString(2).length)/32));old.count+=count}}
     else T.set(s,{count:opts.coverFirst?1n:count,x})
    }
    if(node.v!==undefined){put(0n,1n,0n);put(vr[node.v],1n,vb[node.v])}
    else{
     let L=run(node.L),Q=run(node.Q);
     // Exact integer guard: no shared selected row. F3 consistency
     // alone would not justify this Boolean section multiplication.
     function join(u,l,q){
      pay(1+Math.ceil((l.count.toString(2).length+q.count.toString(2).length)/32)**2);
      put(u,l.count*q.count,l.x|q.x);S.joined++
     }
     if(L.size>Q.size)[L,Q]=[Q,L];
     if(!opts.coverF3GlobalPairJoin&&allowed.size<Q.size){
      for(let u of allowed)for(let [s,l] of L){
       pay(w);S.globalPairs++;if(s&~u)continue;
       let q=Q.get(u^s);if(q)join(u,l,q)
      }
     }else for(let [s,l] of L)for(let [t,q] of Q){
      pay(w);S.globalPairs++;
      if(!(s&t)&&allowed.has(s|t))join(s|t,l,q)
     }
    }
    S.globalEntries+=T.size;S.globalPeak=Math.max(S.globalPeak,T.size);
    return T
   }
   const supplied=conditioned?undefined:opts.coverF3GlobalTree;
   let orders=[];
   if(conditioned?.shared){
    function prune(t){pay(w);if(Number.isSafeInteger(t))return A&vb[t]?t:null;
     const l=prune(t[0]),q=prune(t[1]);return l===null?q:q===null?l:[l,q]}
    const t=prune(conditioned.shared.tree);
    if(t!==null){orders.push(t);S.sharedTree=true}
   }
   if(supplied===undefined){
    // Qualified deterministic fallback, NOT the Choi-Korhonen-Oum
    // fixed-parameter discovery algorithm. Supplied trees use same check.
    let sorted=V.slice();pay(V.length);sorted.sort((u,v)=>{pay();return rowList[u][0]-rowList[v][0]||u-v});
    orders.push(build(sorted),build(V));
    // Opt-in, independently budgeted §144 producer. A miss/refusal is
    // not an original-source obstruction and cannot authorize a core.
    const discoveryCap=opts.coverF3MatroidDiscovery??0;
    if(!Number.isSafeInteger(discoveryCap)||discoveryCap<0)throw Error("matroid discovery budget");
    if(discoveryCap&&!S.sharedTree){
     const limit=Math.min(discoveryCap,Math.floor(P.left/2)),stop={};let used=0;
     const spend=(n=1)=>{if(n>limit-used)throw stop;pay(n);used+=n};
     try{
      const z=require('./check_pnp_matroid_discovery_20261209.js').discover(V,rowList,width,spend);
      S.matroidDiscovery={status:z.status,method:z.method,reason:z.reason,cuts:z.cuts,states:z.states,components:z.components,work:used};
      if(z.status==="TREE")orders.unshift(z.tree);
     }catch(e){if(e!==stop)throw e;S.matroidDiscovery={status:"UNKNOWN",reason:"budget",work:used}}
    }
   }else orders=[supplied];
   function negative(tree){
    if(conditioned){
     if(!opts.coverF3ConditionedNegative)return null;
     const res=globalResidual(conditioned.chosen,P);
     if(!res||res.r!==R||res.a!==A)return null;
     const proof={kind:"conditioned-global",selected:conditioned.chosen,tree:copyGlobalTree(tree,P)};
     if(conditionedZeroReplay(proof,P)!==conditioned.chosen)return null;
     // The checker independently derives the residual from selected.
     // Producer replay is charged within the local budget; publication
     // retains only original mask and tree, not producer tables.
     verified.set(proof,conditioned.chosen);stats.coverProofNodes++;
     stats.coverConditionedZeroReplay=(stats.coverConditionedZeroReplay??0)+1;
     if(opts.coverAudit){
      if(conditionedZeroReplay({...proof,tree:[V[0],V[0]]},P)!==null)throw Error("conditioned duplicate leaf accepted");
      if(conditionedZeroReplay({...proof,selected:-1n},P)!==null)throw Error("conditioned invalid selected mask accepted");
      stats.coverF3Conditioned.tamper+=2
     }
     return {count:0n,core:conditioned.chosen,proof}
    }
    if(!opts.coverF3GlobalNegative)return null;
    // Complete producer emptiness does not itself authorize a core.
    // Reopen the actual source independently under the same allowance.
    if(!globalZeroReplay(tree,P)){S.globalReason="zero replay refused";return null}
    const proof={kind:"global-cover",tree:copyGlobalTree(tree,P)};
    verified.set(proof,0n);stats.coverProofNodes++;
    stats.coverGlobalZeroReplay=(stats.coverGlobalZeroReplay??0)+1;
    if(opts.coverAudit){
     if(globalZeroReplay([V[0],V[0]],P))throw Error("global duplicate leaf accepted");
     stats.coverGlobalZeroTamper=(stats.coverGlobalZeroTamper??0)+1
    }
    return {count:0n,core:0n,proof}
   }
   // Optional early rejection only for locally constructed valid trees.
   // Supplied donor trees continue through the full source validator.
   function treeMask(t){pay(w);return Number.isSafeInteger(t)?vb[t]:treeMask(t[0])|treeMask(t[1])}
   const early=opts.coverF3GlobalEarlyCut&&!rankMode&&supplied===undefined&&V.length>1?
     orders.map(t=>({mask:treeMask(t[0]),piv:new Map(),blocked:false})):[];
   if(early.length)S.globalEarlyCutRanks=early.map(()=>0);
   const Kc=rankMode?null:kernelChart(early);
   if(Kc?.refused)return null;
   if(!rankMode&&!Kc){S.globalCompleted=true;S.globalEmpty=true;return negative(orders[0])}
   for(let i=0;i<orders.length;i++){
    let tree=orders[i];
    if(early[i]?.blocked){S.rankRefusals++;continue}
    S.globalAttempts++;
    let node;try{node=prepare(tree)}catch(e){if(e instanceof K.Refusal||e instanceof RangeError)throw e;S.globalReason=e.message;return null}
    if(rankMode){if(!admit(node,[])){S.rankRefusals++;continue}}
    else{let q=admitKernel(node,Kc);if(!q){S.rankRefusals++;continue}
     if(q.M.size||q.base[0]!==R||q.base[1])throw Error("global kernel root projection")}
    let result=run(node).get(R);
    S.globalCompleted=true;S.globalEmpty=!result;
    return result??negative(tree)
   }
   S.globalReason="candidate width";return null
  }
  try{
   let V=[];for(let t=A;t;){pay(w);let e=t&-t;t^=e;V.push(vId.get(e))}
   if(opts.coverF3Global){
    // §146: all component targets are the unique original-coordinate
    // projections on the retained direct sum. Only checked positive
    // sections are memoized, with original eligible IDs and target.
    if(conditioned?.shared?.projection){
     const state=stats.coverF3Conditioned,shared=conditioned.shared;state.componentProbes++;state.components=Math.max(state.components,shared.components??0);
     let rows=[];for(let t=R;t;){pay(w);let b=t&-t;t^=b;rows.push(rId.get(b))}
     const labels=require('./check_pnp_matroid_discovery_20261209.js').projectComponents(shared.projection,rows,rowList,pay);
     let x=0n,count=1n,ok=!!labels;
     if(labels)for(const part of labels){
      pay(w);let label=0n,key=0n,eligible=[];
      for(const j of part.rows){pay(w);label|=rb[j]}
      if(!label)continue;
      for(const v of part.ids){pay(w);if((A&vb[v])&&!(vr[v]&~label)){eligible.push(v);key|=vb[v]}}
      if(!eligible.length){ok=false;break}
      pay(2*w+1);const id=key.toString(16)+":"+label.toString(16);
      let z=shared.memo.get(id);
      if(z){state.componentHits++}
      else{
       state.componentAcquisitions++;
       // Same original support-class product as §142 section(), without
       // re-entering the source parser for already disjoint classes.
       let classes=new Map(),union=0n,disjoint=true;
       for(const v of eligible){pay(w);const u=vr[v],old=classes.get(u);
        if(old){pay();old.n++}else{if(union&u)disjoint=false;union|=u;classes.set(u,{v,n:1})}}
       if(union!==label){ok=false;break}
       if(disjoint){let c=1n,bits=0n;for(const g of classes.values()){
        pay(w+1+Math.ceil((c.toString(2).length+Math.ceil(Math.log2(g.n+1)))/32));bits|=vb[g.v];if(!opts.coverFirst)c*=BigInt(g.n)}
        z={count:c,x:bits};state.componentDirect++
       }else z=local(eligible,label);
       if(!z?.count){ok=false;break}
       // All original nonempty columns in one part, same label, same
       // eligible set. No dependence on the selected history.
       if(shared.memo.size<4096){pay(2*w+1);shared.memo.set(id,z);state.componentEntries=shared.memo.size}
      }
      if(!z?.count||(x&z.x)){ok=false;break}
      pay(w+1+Math.ceil((count.toString(2).length+z.count.toString(2).length)/32)**2);x|=z.x;count*=z.count
     }
     if(ok){
      let covered=0n;for(let t=x;t;){pay(w);let b=t&-t;t^=b;const v=vId.get(b);if(!(A&b)||(covered&vr[v]))throw Error("component witness carrier");covered|=vr[v]}
      if(covered!==R)throw Error("component original cover");
      state.componentCompleted++;S.globalCompleted=true;return {count,x}
     }
     state.componentRefused++;
    }
    const result=globalSection(V);
    if(!result)return null;
    if(!result.count)return result.proof?result:null;
    let covered=0n;for(let v of V){pay(w);if(result.x&vb[v]){if(covered&vr[v])throw Error("global witness overlap");covered|=vr[v]}}
    if(covered!==R||(result.x&~A))throw Error("global original cover");
    return result
   }
   if(recursive){
    let result=section(V,R,0);
    if(!result?.count)return null;
    let covered=0n;for(let v of V){pay(w);if(result.x&vb[v]){if(covered&vr[v])throw Error("recursive witness overlap");covered|=vr[v]}}
    if(covered!==R||(result.x&~A))throw Error("recursive original cover");
    return result
   }
   if(V.length<2)return null;
   // Source-derived graph order: two-color actual degree-two postings,
   // then deterministic original-row sweep and original column order.
   let candidates=[],colors=new Map(),ok=true;
   for(let v of V)if(!colors.has(v)){colors.set(v,0);const Q=[v];for(let i=0;i<Q.length;i++){let u=Q[i];for(let j of rowList[u]){pay();if(C[j].length!==2)continue;let h=C[j][0]===u?C[j][1]:C[j][0],color=1-colors.get(u);if(colors.has(h)){if(colors.get(h)!==color)ok=false}else{colors.set(h,color);Q.push(h)}}}}
   if(ok&&colors.size===V.length){let L=[],Q=[];for(let v of V){pay();(colors.get(v)?Q:L).push(v)}if(L.length&&Q.length)candidates.push([L,Q])}
   let ordered=V.slice();pay(V.length);ordered.sort((u,v)=>{pay();return rowList[u][0]-rowList[v][0]||u-v});
   for(let seq of [ordered,V]){pay(seq.length);let mid=Math.floor(seq.length/2);candidates.push([seq.slice(0,mid),seq.slice(mid)])}
   let best=null,seen=new Set();
   for(let [L,Q] of candidates){let lm=0n,rm=0n,ls=0n,rs=0n;for(let v of L){pay(w);lm|=vb[v];ls|=vr[v]}for(let v of Q){pay(w);rm|=vb[v];rs|=vr[v]}
    if((lm&rm)||(lm|rm)!==A)throw Error("F3 partition");let key=lm<rm?lm:rm;if(seen.has(key))continue;seen.add(key);
    S.candidates++;const shared=pop(ls&rs),ch=chart(L,Q);S.maxShared=Math.max(S.maxShared,shared);
    if(!best||ch.d<best.ch.d){best={L,Q,ch,shared};S.best={d:ch.d,shared,rankL:ch.rankL,rankR:ch.rankR,rank:ch.rank,left:L.length,right:Q.length,empty:!!ch.empty}}
    if(ch.empty||ch.d>width){S.rankRefusals++;continue}
    // First admissible source partition; do not choose using a known endpoint.
    best={L,Q,ch,shared};break
   }
   if(!best||best.ch.empty||best.ch.d>width)return null;
   const {L,Q,ch}=best;S.charts++;
   let count=0n,x=0n,unknown=false;
   function visitLabel(i,s){
    pay(w);
    if(i<ch.dirs.length){for(let j=0,t=s;j<3;j++,t=add(t,ch.dirs[i])){pay(w);if(visitLabel(i+1,t)&&opts.coverFirst)return true}return false}
    S.labels++;if(s[1]||(s[0]&~R))return false;S.booleanLabels++;
    const l=local(L,s[0]);if(!l){unknown=true;return false}if(!l.count)return false;
    const r=local(Q,R&~s[0]);if(!r){unknown=true;return false}if(!r.count)return false;
    pay(w);if(l.x&r.x)throw Error("F3 local witness overlap");
    pay(1+Math.ceil((l.count.toString(2).length+r.count.toString(2).length)/32)**2);
    if(!count)x=l.x|r.x;count+=l.count*r.count;S.joined++;return true
   }
   visitLabel(0,ch.base);
   if(!count||unknown&&!opts.coverFirst)return null;
   return {count,x}
  }catch(e){if(!(e instanceof K.Refusal)&&!(e instanceof RangeError))throw e;S.refused=true;return null}
  finally{S.work=start-P.left;B.pay(S.work);if(conditioned)Object.assign(conditioned.report,S)}
 }
 // §151: exact whole-source frontier, opt-in, positive only. All
 // failed attempts remain charged. Existing independent negative
 // receipt authority and fallback are unchanged.
 function liveFrontier(){
  const cap=opts.coverLiveFrontier??0;if(!cap)return null;
  if(!Number.isSafeInteger(cap)||cap<1)throw Error("live frontier cap");
  const share=opts.coverLiveShare??2;if(share!==2&&share!==3)throw Error("frontier share");
  const limit=Math.min(cap,Math.floor(B.left*share/4)),V=[],cols=[];
  if(limit<=0)return null;
  for(let t=A;t;){B.pay(w);let b=t&-t;t^=b;let v=vId.get(b);V.push(v);cols.push(vr[v])}
  const got=require('./check_pnp_ndim_boundary_fabric_20261210.js').liveFold(m,cols,limit,{order:opts.coverLiveRetire?"retire":opts.coverLiveGreedy?"greedy":"natural",first:!!opts.coverFirst,history:!!opts.coverLiveHistory,demand:!!opts.coverLiveDemand,maxStates:opts.coverLiveStates??4096});
  B.pay(got.work);stats.coverLiveFrontier=got;
  if(got.status!=="WITNESS")return null;
  let x=0n,seen=0n,bits=BigInt(got.witness);
  for(let i=0;i<V.length;i++){B.pay(w);if(bits&(1n<<BigInt(i))){const v=V[i];if(seen&vr[v])throw Error("frontier original overlap");seen|=vr[v];x|=vb[v]}}
  if(seen!==R)throw Error("frontier original cover");
  if(got.history){
   // Bind normalized positive incidence to original variable identities.
   // Unused variables retain a free fibre; fixed assignments retain
   // original Boolean values. Not the actual physical execution trace.
   const fixedBits=[],free=[];
   for(let v=1;v<=n;v++){B.pay(w);if(fixed[v]>=0)fixedBits.push([v,fixed[v]]);else if(!(A&vb[v]))free.push(v)}
   B.pay(w*(V.length+m+1));stats.coverLiveHistoryScope={version:1,originalVariables:n,columns:V,rows:C.map(c=>c.slice()),fixed:fixedBits,free}
  }
  return {count:BigInt(got.count),x}
 }
 const live=liveFrontier(),sharedReady=live?false:prepareSharedDeletion();
 const fold=live??(sharedReady?null:algebraicBoundary(R,A)),z=fold??(ci?coreVisit(R,A,0n,0,degrees,initialBag):visit(R,A,0));
 if(opts.coverReplay&&ci&&!z.count){if(verifyCore(z.proof)!==0n)throw Error("independent root exhaustion replay");stats.coverProofRoots++}
 if(opts.coverSnapshot){
  if(!opts.coverReplay||!ci)throw Error('snapshot requires original replay');
  let ids=ci.frontier();B.pay(1+ids.length);let roots=ids.map(i=>({core:learned[i],proof:proofs[i]}));if(!z.count){B.pay();roots.push(z)}
  let frame=snapshotProofs(roots),reopened=reopenSnapshot(frame);if(!reopened||reopened.length!==roots.length)throw Error('snapshot reopen');
  let edges=0;for(let c of frame.nodes){B.pay();if(c.children){B.pay(c.children.length);edges+=c.children.filter(c=>Object.hasOwn(c,'ref')).length}}
  stats.coverSnapshot={roots:roots.length,nodes:frame.nodes.length,edges,tamper:0,exhaustion:!z.count};
  if(opts.coverAudit||opts.coverSnapshotAudit){
   if(reopenSnapshot({...frame,scope:{...scope}})!==null)throw Error('foreign snapshot');stats.coverSnapshot.tamper++;
   if(frame.roots.length){B.pay(frame.roots.length);let bad={...frame,roots:frame.roots.map((r,i)=>i? r:{...r,core:r.core^1n})};if(reopenSnapshot(bad)!==null)throw Error('wrong root label');stats.coverSnapshot.tamper++}
   if(frame.nodes.length){B.pay(frame.nodes.length);let bad={...frame,nodes:frame.nodes.map((r,i)=>i?r:{row:0,children:[{v:1,ref:0}]})};if(reopenSnapshot(bad)!==null)throw Error('forward proof edge');stats.coverSnapshot.tamper++}
  }
 }
 let unused=0;for(let v=1;v<=n;v++)if(fixed[v]<0&&!(A&vb[v]))unused++;
 stats.coverCount=opts.coverFirst?null:String(z.count<<BigInt(unused));
 if(!z.count)return {reason:"cover obstruction exhausted"};
 const y=new Int8Array(n+1);B.pay(n+1);for(let v=1;v<=n;v++){B.pay(w);y[v]=fixed[v]>=0?fixed[v]:Number(Boolean(z.x&vb[v]))}
 return {y}
}

// §136: original signed exact-one equations; reverse-cut F2/F3 projection.
// A contradiction certifies an empty language, consistency never certifies SAT.
function cutModularReceiver(scopes,order,rank,B,stats,mode){
 const q=order.length,m=scopes.length,w=1+Math.ceil(q/32)+Math.ceil(m/32),bits=order.map((_,i)=>1n<<BigInt(i)),id=new Map(bits.map((b,i)=>[b,i]));
 const mod=(x,p)=>((x%p)+p)%p,support=a=>a[0]|a[1],swap=a=>[a[1],a[0]];
 const add=(a,b,p)=>p===2?[a[0]^b[0],0n]:[(a[0]&~support(b))|(~support(a)&b[0])|(a[1]&b[1]),(a[1]&~support(b))|(~support(a)&b[1])|(a[0]&b[0])];
 const scale=(a,k,p)=>k===0?[0n,0n]:p===3&&k===2?swap(a):a;
 const fields=mode===2?[2]:mode===3?[3]:[2,3],initial=B.left,bases=[];
 Object.assign(stats,{cutModularBuild:0,cutModularQueries:0,cutModularChecks:0,cutModularPrunes:0,cutModularReplay:0,cutModularAudit:0,cutModularKeyHits:0,cutModularFields:fields,cutModularRanks:[],cutModularFirst:null});
 for(let p of fields){
  const piv=new Map();let mask=0n,empty=null;B.pay(1+q+m);
  for(let j=0;j<m;j++){
   let a=[0n,0n],b=1,proof=[1n<<BigInt(j),0n];B.pay(w);
   for(let l of scopes[j]){
    B.pay(w);let v=Math.abs(l),z=bits[rank[v]];if(z===undefined||order[rank[v]]!==v)throw Error("modular source variable");
    a=add(a,scale([z,0n],mod(l>0?1:-1,p),p),p);if(l<0)b--;
   }
   b=mod(b,p);
   while(support(a)){
    B.pay(3*w);let i=support(a).toString(2).length-1,z=bits[i],c=a[0]&z?1:2,old=piv.get(i);
    if(!old){if(c===2){a=swap(a);proof=swap(proof);b=mod(2*b,p)}
     piv.set(i,{a,b,proof});mask|=z;break}
    let k=mod(-c,p);a=add(a,scale(old.a,k,p),p);proof=add(proof,scale(old.proof,k,p),p);b=mod(b+k*old.b,p);
   }
   if(!support(a)&&b){empty={a,b,proof};break}
  }
  bases.push({p,piv,mask,empty});stats.cutModularRanks.push(piv.size);
 }
 stats.cutModularBuild=initial-B.left;
 function sum(mask,p){let r=0;while(mask){B.pay(w);mask&=mask-1n;r=(r+1)%p}return r}
 // Independent scalar replay from source rows, not bit-plane elimination.
 function replay(row,p,known,ones,stage){
  const coeff=new Int32Array(q),weights=[],core=[];let rhs=0;B.pay(1+q+m);
  for(let j=0;j<m;j++){
   B.pay(w);let z=1n<<BigInt(j),c=row.proof[0]&z?1:row.proof[1]&z?2:0;
   if(!c)continue;weights.push([j,c]);rhs+=c;
   for(let l of scopes[j]){B.pay();coeff[rank[Math.abs(l)]]+=l>0?c:-c;if(l<0)rhs-=c}
  }
  let a=[0n,0n],lhs=0;for(let i=0;i<q;i++){
   B.pay(w);let c=mod(coeff[i],p),z=bits[i];if(!c)continue;
   if(!(known&z))throw Error("modular proof unknown coordinate");
   a[c-1]|=z;let b=Number(Boolean(ones&z));lhs+=c*b;core.push(b?order[i]:-order[i])
  }
  if(a[0]!==row.a[0]||a[1]!==row.a[1]||mod(rhs,p)!==row.b||mod(rhs-lhs,p)===0)throw Error("modular independent replay");
  stats.cutModularReplay++;if(!stats.cutModularFirst)stats.cutModularFirst={p,stage,weights,core,residue:mod(rhs-lhs,p)};
 }
 function check(ids,atoms,rep,stage){
  stats.cutModularQueries++;B.pay(w);
  let known=(1n<<BigInt(stage))-1n,ones=rep;
  for(let i of ids){B.pay();let f=atoms[i];if(f.rule!==0&&f.L.length!==1)continue;
   for(let l of f.L){B.pay(w);let z=bits[rank[Math.abs(l)]],b=Number(l>0)^(f.rule===0?1:0);if(!(known&z)){known|=z;if(b)ones|=z}}}
  for(let {p,piv,mask,empty} of bases){
   if(empty){replay(empty,p,known,ones,stage);stats.cutModularPrunes++;return true}
   // Earlier prefix pivots were tested at their own layer; suffix units
   // can also activate later pivots. Unknown is not a live certificate.
   B.pay(w);let t=mask&known&~((1n<<BigInt(Math.max(0,stage-1)))-1n);
   while(t){B.pay(w);let z=t&-t;t^=z;let row=piv.get(id.get(z));if(support(row.a)&~known)continue;
    stats.cutModularChecks++;
    if(mod(sum(row.a[0]&ones,p)+2*sum(row.a[1]&ones,p),p)!==row.b){replay(row,p,known,ones,stage);stats.cutModularPrunes++;return true}
   }
  }
  return false
 }
 return {check};
}

function quotientFabric(n,scopes,cross,fixed,B,stats,opts){
 // Canonical residual atoms: exact zero, exact one, or at least one.
 // Equal suffix predicates are interned before states are materialized.
 const order=[];for(let v=1;v<=n;v++){B.pay();if(fixed[v]<0)order.push(v)}
 const q=order.length,C=scopes.concat(cross);
 if(opts.quotientComponents){
  // Actual source components, no fixture-provided reordering.
  const parent=Array.from({length:n+1},(_,i)=>i),size=Array(n+1).fill(1);
  B.pay(2*(n+1));
  function root(v){while(parent[v]!==v){B.pay();v=parent[v]}B.pay();return v}
  for(let c of C)for(let l of c){let a=root(Math.abs(c[0])),b=root(Math.abs(l));if(a===b)continue;if(size[a]<size[b])[a,b]=[b,a];parent[b]=a;size[a]+=size[b];B.pay(2)}
  const groups=new Map();for(let v of order){let p=root(v);if(!groups.has(p))groups.set(p,[]);groups.get(p).push(v)}
  order.splice(0,order.length,...[...groups.values()].flat());stats.quotientComponents=groups.size
 }
 if(opts.quotientOrder){
  // Greedy frontier order from original signed factor incidence only.
  const occ=Array.from({length:n+1},()=>[]),left=C.map(c=>c.length),opened=C.map(()=>false),live=new Set(order),next=[];
  B.pay(1+n+C.length);
  for(let j=0;j<C.length;j++)for(let l of C[j]){B.pay();occ[Math.abs(l)].push(j)}
  while(live.size){
   let best=0,score=Infinity;
   for(let v of live){let delta=0,tight=0;B.pay();for(let j of occ[v]){B.pay();if(left[j]===1)delta-=Number(opened[j]);else if(!opened[j])delta++;tight+=left[j]}
    // Prefer minimum active frontier increase; then small residual rows.
    let z=delta*(1+n*C.length)+tight;
    if(z<score||z===score&&v<best){best=v;score=z}
   }
   next.push(best);live.delete(best);for(let j of occ[best]){B.pay();opened[j]=true;left[j]--}
  }
  order.splice(0,order.length,...next);stats.quotientSourceOrder=next.slice()
 }
 const atoms=[null],intern=new Map(),rank=new Int32Array(n+1),starts=new Int32Array(q),ends=new Int32Array(q);
 B.pay(1+n+3*q);for(let i=0;i<q;i++)rank[order[i]]=i;
 function atom(rule,L){
  B.pay(1+L.length*(1+Math.ceil(Math.log2(n+2)/32)));
  if(!L.length)return rule===0?0:-1;
  if(opts.quotientNormalize){
   // All unit predicates share one representation; complementing both
   // literals of exact-one on two occurrences preserves the relation.
   if(L.length===1){if(rule===0)L=[-L[0]];rule=1}
   else if(rule===1&&L.length===2&&L[0]<0){B.pay(2);L=L.map(l=>-l)}
  }
  const key=rule+":"+L.join(",");let id=intern.get(key);
  if(id===undefined){id=atoms.length;intern.set(key,id);atoms.push({rule,L,next:[null,null]})}
  return id
 }
 function canonical(ids){
  B.pay(1+ids.length);let a=[...new Set(ids.filter(x=>x!==0))];a.sort((x,y)=>{B.pay();return x-y});return a
 }
 // Canonical early semantic normalization of exact-one pairs:
 // parity-connected components, anchored at earliest remaining variable.
 // Replace every parity graph by its unique signed star; retain all
 // nonpair factors verbatim. No existential projection of future bits.
 function pairNormal(ids){
  if(!opts.quotientPairs)return ids;
  const adj=new Map(),other=[];
  function add(v,w,d){B.pay();if(!adj.has(v))adj.set(v,[]);adj.get(v).push([w,d])}
  for(let id of ids){B.pay();let a=atoms[id];if(a.rule!==1||a.L.length!==2){other.push(id);continue}
   let [l,m]=a.L,v=Math.abs(l),w=Math.abs(m),d=1^Number(l<0)^Number(m<0);add(v,w,d);add(w,v,d)}
  const seen=new Map(),vs=[...adj.keys()].sort((a,b)=>{B.pay();return rank[a]-rank[b]});
  for(let root of vs){B.pay();if(seen.has(root))continue;seen.set(root,0);const queue=[root];
   for(let i=0;i<queue.length;i++){let v=queue[i],p=seen.get(v);for(let [w,d] of adj.get(v)){B.pay();let t=p^d;
    if(seen.has(w)){if(seen.get(w)!==t)return null;continue}seen.set(w,t);queue.push(w)}}
   for(let v of queue.slice(1)){B.pay();other.push(atom(1,[root,seen.get(v)?v:-v]));stats.quotientPairEdges++}
  }
  let out=canonical(other);if(out.length!==ids.length||out.some((x,i)=>x!==ids[i]))stats.quotientPairRewrites++;
  return out
 }
 // Unit closure within a residual language; retain every implied
 // future bit as a unit factor, so no consumer-visible suffix is erased.
 function close(ids){
  ids=canonical(ids);if(!opts.quotientClose)return ids;
  const forced=new Map();
  for(;;){
   let changed=false;
   function pin(l,b){let v=Math.abs(l),bit=Number(l>0)===b?1:0;B.pay();if(forced.has(v))return forced.get(v)===bit;forced.set(v,bit);changed=true;return true}
   for(let id of ids){B.pay();let a=atoms[id];
    if(a.rule===0){for(let l of a.L)if(!pin(l,0))return null}
    else if(a.L.length===1&&!pin(a.L[0],1))return null
   }
   if(!changed)return ids;
   const rest=[];
   for(let id of ids){let a=atoms[id],L=[],hits=0;
    for(let l of a.L){B.pay();let b=forced.get(Math.abs(l));if(b===undefined)L.push(l);else hits+=Number(b===Number(l>0))}
    if(a.rule===0&&hits||a.rule===1&&hits>1)return null;
    if(a.rule===2&&hits)continue;
    const t=atom(a.rule===1&&hits===1?0:a.rule,L);if(t<0)return null;if(t)rest.push(t)
   }
   for(let [v,b] of forced){B.pay();rest.push(atom(1,[b?v:-v]))}
   ids=canonical(rest)
  }
 }
 // Occurrence-indexed local propagation. Every updated factor is a
 // cofactor of its original slot, so its variables only disappear.
 // Reuse the parent postings for both children, never miss an incidence.
 function index(ids){
  const posting=new Map(),units=new Map();
  B.pay(1+ids.length);
  for(let j=0;j<ids.length;j++){let a=atoms[ids[j]];
   if(a.L.length===1){let l=a.L[0];units.set(Math.abs(l),{j,b:Number(l>0)^(a.rule===0?1:0)})}
   for(let l of a.L){B.pay();let v=Math.abs(l);if(!posting.has(v))posting.set(v,[]);posting.get(v).push(j)}
  }
  return {posting,units}
 }
 function indexedClose(ids,idx,v,b,initial=false){
  const {posting,units}=idx,forced=new Map(),queue=[],slots=ids.slice();
  B.pay(1+ids.length);
  function pin(v,b,retain){B.pay();let old=forced.get(v);if(old!==undefined)return old.b===b;forced.set(v,{b,retain});queue.push(v);return true}
  function infer(id){if(id<=0)return id===0;let a=atoms[id];
   if(a.rule===0){for(let l of a.L)if(!pin(Math.abs(l),Number(l<0),true))return false}
   else if(a.L.length===1&&!pin(Math.abs(a.L[0]),Number(a.L[0]>0),true))return false;
   return true
  }
  if(initial){for(let id of ids){B.pay();if(!infer(id))return null}}
  else {
   let u=units.get(v);
   if(u){B.pay();if(u.b!==b)return null;
    // Normalized parent has exactly one canonical unit for v and no
    // other remaining factor mentions v. Reopen only that coordinate.
    if(posting.get(v).length===1){slots[u.j]=0;stats.quotientUnitFast++;return canonical(slots)}
   }
   if(!pin(v,b,false))return null
  }
  for(let i=0;i<queue.length;i++){
   let w=queue[i],value=forced.get(w).b;
   stats.quotientPropagations++;
   for(let j of posting.get(w)??[]){
    B.pay();stats.quotientIncidenceVisits++;let id=slots[j];if(!id)continue;
    const a=atoms[id];let p=-1;
    for(let t=0;t<a.L.length;t++){B.pay();if(Math.abs(a.L[t])===w){p=t;break}}
    if(p<0)continue;
    let hit=Number(a.L[p]>0)===value,z;
    if(a.rule===0&&hit)return null;
    if(a.rule===2&&hit)z=0;
    else{B.pay(a.L.length);let L=a.L.slice();L.splice(p,1);z=atom(a.rule===1&&hit?0:a.rule,L)}
    if(z<0)return null;slots[j]=z;
    if(z&&!infer(z))return null
   }
  }
  for(let [w,p] of forced){B.pay();if(p.retain)slots.push(atom(1,[p.b?w:-w]))}
  return canonical(slots)
 }
 if(opts.quotientIndexed){stats.quotientUnitFast=0;stats.quotientPropagations=0;stats.quotientIncidenceVisits=0;if(opts.quotientLazy){stats.quotientLazyUnits=0;stats.quotientIndexes=0}}
 let roots=[];
 for(let j=0;j<C.length;j++){
  let L=C[j].slice().sort((a,b)=>{B.pay();return rank[Math.abs(a)]-rank[Math.abs(b)]});B.pay(1+L.length);
  if(!L.length)return {reason:"quotient empty source factor"};
  if(L.some(l=>fixed[Math.abs(l)]>=0))throw Error("unrestricted factor");
  starts[rank[Math.abs(L[0])]]++;ends[rank[Math.abs(L[L.length-1])]]++;
  roots.push(atom(j<scopes.length?1:2,L))
 }
 if(opts.quotientPairs){stats.quotientPairEdges=0;stats.quotientPairRewrites=0}
 roots=opts.quotientIndexed?indexedClose(roots,index(roots),0,0,true):close(roots);if(roots)roots=pairNormal(roots);if(!roots)return {reason:"quotient closed obstruction"};
 function step(id,v,b){
  B.pay();const a=atoms[id],l=a.L[0];if(Math.abs(l)!==v){if(rank[Math.abs(l)]<rank[v])throw Error("late atom");return id}
  let t=a.next[b];if(t!==null)return t;
  const hit=Number(l>0)===b;
  if(a.rule===0&&hit)t=-1;else if(a.rule===2&&hit)t=0;else t=atom(a.rule===1&&hit?0:a.rule,a.L.slice(1));
  a.next[b]=t;return t
 }
 const limit=opts.quotientStates??8192;if(!Number.isSafeInteger(limit)||limit<1)throw Error("quotient state cap");
 stats.quotientFree=q;stats.quotientFactors=C.length;stats.quotientWidth=0;stats.quotientMaxStates=1;stats.quotientTransitions=0;stats.quotientTotalStates=1;stats.quotientSemanticMax=0;stats.quotientMaxPrefixes="1";stats.quotientLayers=[];stats.quotientAudit=0;
 const monitor=opts.monitor,word=1+Math.ceil(n/32),cut=opts.cutModular?cutModularReceiver(scopes,order,rank,B,stats,opts.cutModular):null;
 if(monitor)Object.assign(stats,{coverMonitorPrunes:0,coverMonitorKeyHits:0,coverMonitorCalls:0,coverMonitorAudit:0,coverMonitorIndex:monitor.stats});
 function deadRepresentative(ids,rep,stage){
  if(!monitor||!monitor.cores.length)return false;
  let mask=rep;B.pay(word);
  // Only a positive retained singleton can certify a future selected
  // triple. Do not infer a selected bit from a coarse class identity.
  for(let id of ids){B.pay();let a=atoms[id];if(a.L.length!==1)continue;let l=a.L[0];if((a.rule===0?l<0:l>0)){B.pay(word);mask|=(1n<<BigInt(Math.abs(l)-1))&monitor.support}}
  stats.coverMonitorCalls++;let z=monitor.find(mask);if(z===null)return false;
  if((mask&monitor.cores[z])!==monitor.cores[z])throw Error("monitor inclusion");
  stats.coverMonitorPrunes++;
  // Independent small-case check of the *entire* residual function.
  if(opts.quotientAudit&&q<=12)for(let x=0;x<(1<<(q-stage));x++){
   B.pay(1+ids.length);let ok=true;for(let id of ids){let a=atoms[id],count=0;
    for(let l of a.L){B.pay();count+=Number(Boolean(x>>(rank[Math.abs(l)]-stage)&1)===(l>0))}
    if(a.rule===2?count===0:count!==a.rule){ok=false;break}
   }
   if(ok)throw Error("monitor rejected live residual");stats.coverMonitorAudit++
  }
  return true
 }
 function modularDead(ids,rep,stage){
  if(!cut||!cut.check(ids,atoms,rep,stage))return false;
  if(opts.quotientAudit&&q<=12)for(let x=0;x<(1<<(q-stage));x++){
   B.pay(1+ids.length);let ok=true;
   for(let id of ids){let a=atoms[id],count=0;for(let l of a.L){B.pay();count+=Number(Boolean(x>>(rank[Math.abs(l)]-stage)&1)===(l>0))}
    if(a.rule===2?count===0:count!==a.rule){ok=false;break}}
   if(ok)throw Error("modular rejected live residual");stats.cutModularAudit++
  }
  return true
 }
 if(modularDead(roots,0n,0))return {reason:"quotient modular root obstruction"};
 let live=0,layer=[{ids:roots,count:1n,...(monitor?{rep:0n}:{})}],layers=[layer],countBits=1+Math.ceil(q/32);
 if(cut)layer[0].cutRep=0n;
 for(let i=0;i<q;i++){
  B.pay();live+=starts[i]-ends[i];stats.quotientWidth=Math.max(stats.quotientWidth,live);
  const next=[],keys=new Map(),dead=monitor||cut?new Set():null;let prefixes=0n;
  for(let a of layer){
   a.edges=[-1,-1];let pinned=null;
   if(opts.quotientLazy&&opts.quotientIndexed){
    // The indexed closure invariant: every retained unit is canonical
    // and its coordinate occurs nowhere else in the conjunction.
    for(let j=0;j<a.ids.length;j++){B.pay();let atom=atoms[a.ids[j]];if(atom.L.length===1&&Math.abs(atom.L[0])===order[i]){pinned={j,b:Number(atom.L[0]>0)^(atom.rule===0?1:0)};break}}
   }
   const idx=opts.quotientIndexed&&!pinned?index(a.ids):null;
   if(opts.quotientLazy&&idx)stats.quotientIndexes++;
   for(let b=0;b<2;b++){
    B.pay(1+countBits);stats.quotientTransitions++;let ids=[],bad=false;
    if(pinned){if(pinned.b!==b)continue;B.pay(1+a.ids.length);ids=a.ids.slice();ids.splice(pinned.j,1);stats.quotientLazyUnits++}
    else if(idx)ids=indexedClose(a.ids,idx,order[i],b);
    else{for(let id of a.ids){let z=step(id,order[i],b);if(z<0){bad=true;break}if(z)ids.push(z)}
     if(bad)continue;ids=close(ids)}
    if(!ids)continue;if(!pinned)ids=pairNormal(ids);if(!ids)continue;B.pay(1+ids.length);const key=ids.join(",");let j=keys.get(key);
    if(j===undefined){
     let rep=0n,cutRep=0n;
     if(cut){B.pay(word);if(dead.has(key)){stats.cutModularKeyHits++;continue}cutRep=a.cutRep|(b?1n<<BigInt(i):0n);if(modularDead(ids,cutRep,i+1)){B.pay(1+ids.length);dead.add(key);continue}}
     if(monitor){B.pay(word);if(dead.has(key)){stats.coverMonitorKeyHits++;continue}
      rep=a.rep|(b?((1n<<BigInt(order[i]-1))&monitor.support):0n);
      if(deadRepresentative(ids,rep,i+1)){B.pay(1+ids.length);dead.add(key);continue}
     }
     if(next.length>=limit)return {reason:"quotient state cap"};j=next.length;keys.set(key,j);next.push({ids,count:0n,...(monitor?{rep}:{}),...(cut?{cutRep}:{})});stats.quotientTotalStates++
    }
    next[j].count+=a.count;prefixes+=a.count;a.edges[b]=j;
   }
  }
  stats.quotientMaxStates=Math.max(stats.quotientMaxStates,next.length);if(prefixes>BigInt(stats.quotientMaxPrefixes))stats.quotientMaxPrefixes=String(prefixes);
  stats.quotientLayers.push({stage:i+1,width:live,states:next.length,prefixes:String(prefixes)});
  if(!next.length)return {reason:"quotient exhausted"};layers.push(next);layer=next
 }
 if(layer.some(a=>a.ids.length))throw Error("unclosed frontier");
 for(let a of layer){B.pay();a.code=1}
 if(q)stats.quotientLayers[q-1].semantic=1;stats.quotientSemanticMax=1;
 const reduced=Array.from({length:q},()=>[null]);B.pay(q);
 for(let i=q-1;i>=0;i--){
  const M=new Map(),A=layers[i],N=layers[i+1];let dead=0;
  for(let a of A){B.pay(4);let x=a.edges[0]<0?0:N[a.edges[0]].code,y=a.edges[1]<0?0:N[a.edges[1]].code;
   if(!x&&!y){a.code=0;dead++;continue}let key=x+","+y;if(!M.has(key)){M.set(key,M.size+1);reduced[i].push([x,y]);B.pay(2)}a.code=M.get(key)}
  let size=M.size+Number(dead>0);stats.quotientSemanticMax=Math.max(stats.quotientSemanticMax,size);if(i)stats.quotientLayers[i-1].semantic=size
 }
 // Independent truth-table audit on small admitted suffixes, not used
 // for acquisition. Compare full literal predicate to canonical code.
 if(opts.quotientAudit&&q<=12)for(let i=0;i<=q;i++){
  const a=new Map(),b=new Map();
  for(let node of layers[i]){
   let truth="";for(let x=0;x<(1<<(q-i));x++){
    B.pay(1+node.ids.length);let ok=true;
    for(let id of node.ids){let f=atoms[id],count=0;for(let l of f.L){B.pay();count+=Number(Boolean(x>>(rank[Math.abs(l)]-i)&1)===(l>0))}
     if(f.rule===2?count===0:count!==f.rule){ok=false;break}}
    truth+=Number(ok);stats.quotientAudit++
   }
   if(a.has(node.code)&&a.get(node.code)!==truth||b.has(truth)&&b.get(truth)!==node.code)throw Error("semantic quotient audit");
   a.set(node.code,truth);b.set(truth,node.code)
  }
 }
 // A concrete suffix discriminator between different class codes,
 // extracted from the actual ordered cofactor table, then independently
 // replayed against the two original residual atom conjunctions.
 if(opts.quotientDiscriminator){
  stats.quotientDiscriminators=[];
  for(let i=0;i<q;i++){
   let A=layers[i],a=A[0],b=null;for(let z of A){B.pay();if(z.code!==a.code){b=z;break}}
   if(!b)continue;
   let c=a.code,d=b.code,suffix=[];
   for(let j=i;j<q;j++){B.pay();let x=c?reduced[j][c]:[0,0],y=d?reduced[j][d]:[0,0],bit=x[0]!==y[0]?0:1;
    if(x[bit]===y[bit])throw Error("no discriminator");suffix.push(bit);c=x[bit];d=y[bit]}
   function check(node){for(let id of node.ids){let f=atoms[id],count=0;for(let l of f.L){B.pay();count+=Number(suffix[rank[Math.abs(l)]-i]===Number(l>0))}if(f.rule===2?count===0:count!==f.rule)return false}return true}
   let left=check(a),right=check(b);if(left===right||left!==Boolean(c)||right!==Boolean(d))throw Error("discriminator replay");
   stats.quotientDiscriminators.push({stage:i,left:a.code,right:b.code,suffix:suffix.join(""),leftAccept:left,rightAccept:right});
   if(stats.quotientDiscriminators.length===4)break
  }
 }
 stats.quotientAtoms=atoms.length-1;
 if(!layers[0][0].code)return {reason:"quotient empty language"};
 const y=new Int8Array(n+1);B.pay(n+1);for(let v=1;v<=n;v++)if(fixed[v]>=0)y[v]=fixed[v];
 let code=layers[0][0].code;for(let i=0;i<q;i++){B.pay(4);const edge=reduced[i][code];if(!edge)throw Error("quotient missing class");const b=edge[0]?0:1;code=edge[b];if(!code)throw Error("quotient reopen");y[order[i]]=b}
 return {y}
}

function quotientCampaign(K,advanced=false,extended=false,obstruction=false){
 const cap=80000000,rows=[],controls=[],small=[];let points=0,seed=133369;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},ck=(b,m)=>{if(!b)throw Error(m)};
 function lift(u,T){let n=T.length+1,F=[[1]],C=Array.from({length:u},()=>[]);for(let j=0;j<T.length;j++)for(let v of T[j])C[v].push(j+2);
  for(let R of C){let c=[-1,...R];F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}return {n,F,T,u}}
 function run(a,opts={},budget=cap){let B=new K.Work(budget);try{B.pay(a.liftWork??0);let Q=K.productiveSource(a.n,a.F,0n,B);ck(Q.defect===1,"one defect");let r=hyperTrade(K,a.n,Q,B.left,{quotient:true,quotientAudit:true,...opts});if(r.status==="WITNESS")ck(K.valid(a.F,BigInt(r.witness)),"original endpoint");return {...r,totalWork:budget-B.left+r.work}}catch(e){if(!(e instanceof K.Refusal))throw e;return {status:"UNKNOWN",reason:"source cap",totalWork:budget-B.left}}}
 function truth(a){let count=0;for(let x=0n;x<1n<<BigInt(a.n);x++){points++;if(K.valid(a.F,x))count++}return count}
 function hub(k){let T=[];for(let i=0;i<k;i++){let j=3+6*i;T.push([j,j+1,j+2],[j+3,j+4,j+5],[0,j,j+3],[1,j+1,j+4],[2,j+2,j+5])}return lift(3+6*k,T)}
 function split(k,interleaved){let A=[],B=[],T=[];for(let i=0;i<k;i++){let j=6*i,a=[j,j+1,j+2],b=[j,j+3,j+4],c=[j+3,j+4,j+5],d=[j+1,j+2,j+5];A.push(a,b);B.push(c,d);T.push(a,b,c,d)}return lift(6*k,interleaved?T:A.concat(B))}
 for(let k of [2,4,8,16,32,64,96]){
  let a=hub(k),r=run(a);ck(r.status==="WITNESS","hub "+k+" "+r.reason+" "+r.totalWork);
  let prior=run(a,{quotient:false,chart:true,chartCross:true,separator:true,separatorLift:true});
  rows.push({kind:"hub",k,n:a.n,u:a.u,result:r,prior:{status:prior.status,reason:prior.reason,work:prior.totalWork,width:prior.stats?.separatorWidth}});
  if(k===2){let c=truth(a);ck(c===2&&BigInt(r.stats.quotientLayers.at(-1).prefixes)===BigInt(c),"hub truth");small.push({kind:"hub",k,count:c})}
  if(k===96){let tight=run(a,{},30000000);controls.push({kind:"tight-budget",k,result:tight})}
 }
 for(let k of [2,4,6,8,10,12]){
  let a=split(k,false),r=run(a,{quotientStates:1024}),b=split(k,true),s=run(b,{quotientStates:1024});
  ck(s.status==="WITNESS","interleaved");if(k<=10){ck(r.status==="WITNESS","split positive "+k+" "+r.reason);let cut=r.stats.quotientLayers[2*k-1];ck(cut.states===2**k&&cut.semantic===2**k,"injective semantic cut "+JSON.stringify(cut))}else ck(r.status==="UNKNOWN"&&r.reason==="quotient state cap","split cap");
  let discovered=run(a,{quotientStates:1024,quotientComponents:true});
  ck(discovered.status==="WITNESS"&&discovered.stats.quotientMaxStates===2,"source component order");
  controls.push({kind:"split-order",k,n:a.n,result:r,interleaved:s,discovered});
  if(k===2){let c=truth(a);ck(c===4,"split count");small.push({kind:"split",k,count:c})}
 }
 for(let k of [2,3,4,6,8,10])for(let t=0;t<4;t++){
  const T=[],seen=new Set(),add=c=>{c.sort((a,b)=>a-b);let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};
  if(t%2===0)for(let i=0;i<k;i++)add([3*i,3*i+1,3*i+2]);
  while(T.length<4*k){let C=new Set();while(C.size<3)C.add(rnd(3*k));add([...C])}
  for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
  let a=lift(3*k,T),r=run(a,{quotientStates:2048}),count=null;
  if(k<=3){count=truth(a);ck((r.status==="WITNESS")===(count>0),"small X3C truth");if(count)ck(BigInt(r.stats.quotientLayers.at(-1)?.prefixes??1)===BigInt(count),"small exact count");small.push({kind:"random",k,t,count});if(obstruction){let z=run(a,{cover:true,coverCore:true,coverMemo:2048,coverReplay:true,coverAudit:true}),w=run(a,{quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,coverWeld:true});ck((z.status==="WITNESS")===(count>0)&&Number(z.stats.coverCount??0)===count,"cover small exact count");ck((w.status==="WITNESS")===(count>0),"transport small truth");if(count)ck(Number(w.stats.quotientLayers.at(-1)?.prefixes??1)===count,"transport exact count");let m=run(a,{quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,coverMonitor:true});ck((m.status==="WITNESS")===(count>0),"monitor small truth");if(count)ck(Number(m.stats.quotientLayers.at(-1)?.prefixes??1)===count,"monitor exact count");controls.push({kind:"cover-small",k,t,count,cover:z,weld:w,monitor:m})}}
  rows.push({kind:"random-x3c",k,t,n:a.n,u:a.u,count,planted:t%2===0,result:r})
 }
 // Inconsistent original X3C with every element occurring multiple times.
 // All triples contain element zero, so no exact cover of six elements.
 let unsat=lift(6,[[0,1,2],[0,1,3],[0,2,4],[0,3,5],[0,4,5]]),un=run(unsat),uc=truth(unsat);
 ck(uc===0&&un.status==="UNKNOWN","uninhabited original exact cover");
 small.push({kind:"uninhabited-x3c",count:uc,result:un});
 if(obstruction){
  // Positive transport fixture: selecting a=2 deletes p,q,r through
  // three actual rows, leaving an odd exact-one cycle on x,y,z.
  // Unit closure alone cannot refute that residual before another bit.
  let witnessCase={n:12,F:[[1]]},C=[[2,3],[4,5,7],[5,6,8],[6,4,9],[2,7,10],[2,8,11],[2,9,12]];
  for(let c of C){witnessCase.F.push([-1,...c]);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)witnessCase.F.push([-1,-c[i],-c[j]])}
  let count=0,checks=0;for(let x=0n;x<1n<<BigInt(witnessCase.n);x++){checks++;if(K.valid(witnessCase.F,x))count++}
  let plain=run(witnessCase,{quotientIndexed:true,quotientNormalize:true,quotientLazy:true}),m=run(witnessCase,{quotientIndexed:true,quotientNormalize:true,quotientLazy:true,coverMonitor:true});
  ck(plain.status==="WITNESS"&&m.status==="WITNESS"&&Number(plain.stats.quotientLayers.at(-1).prefixes)===count&&Number(m.stats.quotientLayers.at(-1).prefixes)===count,"actual monitor exact count");
  ck(m.stats.coverMonitorPrunes>0&&m.stats.coverMonitorAudit>0&&m.stats.quotientTotalStates<plain.stats.quotientTotalStates,"actual early dead class "+JSON.stringify(m.stats));
  controls.push({kind:"cover-monitor-positive",count,checks,plain,monitor:m});
  const z=run(unsat,{cover:true,coverCore:true,coverReplay:true,coverAudit:true});ck(z.status==="UNKNOWN"&&z.stats.coverCount==="0","independent empty cover");
  controls.push({kind:"cover-empty",result:z});
  let a={n:4,F:[[1],[-1,2,3],[-1,-2,-3]]},u=run(a,{cover:true,coverCore:true,coverReplay:true,coverAudit:true});ck(u.status==="WITNESS"&&u.stats.coverCount==="4","unused coordinates counted");controls.push({kind:"cover-unused",result:u});
  let bad={n:3,F:[[1],[-1,-2,3],[-1,2,-3]]},v=run(bad,{cover:true});ck(v.status==="UNKNOWN"&&v.reason==="cover obstruction ingress","mixed sign refusal");controls.push({kind:"cover-mixed",result:v});
 }
 // Growing connected planted 3-partite matching source, random triple order.
 // A retained plant only qualifies inhabitation, never enters receiver.
 for(let k of [8,12,16,24,32])for(let t=0;t<2;t++){
  let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};
  for(let i=0;i<k;i++)add([i,k+i,2*k+i]);
  while(T.length<6*k)add([rnd(k),k+rnd(k),2*k+rnd(k)]);
  let plant=T.slice(0,k).map(c=>c.join(","));for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
  let a=lift(3*k,T),x=1n;for(let i=0;i<T.length;i++)if(plant.includes(T[i].join(",")))x|=1n<<BigInt(i+1);
  ck(K.valid(a.F,x),"dense exact cover plant");
  let result=run(a,{quotientStates:2048});
  let closure=run(a,{quotientStates:2048,quotientClose:true});
  let extra={};if(advanced){
   extra.indexed=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true});
   extra.ordered=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true});
   extra.lazy=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true});
   if(extended)extra.pairs=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,quotientPairs:true,quotientDiscriminator:true});
   for(let z of [extra.indexed,extra.ordered,extra.lazy,...(extended?[extra.pairs]:[])])if(z.status==="WITNESS"&&closure.status==="WITNESS")ck(z.stats.quotientLayers.at(-1).prefixes===closure.stats.quotientLayers.at(-1).prefixes,"dense exact count");
  }
  rows.push({kind:"dense-3d-matching",k,t,n:a.n,u:a.u,planted:true,result,closure,...extra})
 }
 function originalLift(n,F){let B=new K.Work(cap),Q=K.oneDefectLift(n,F,B);return {n:Q.N,F:Q.G,liftWork:cap-B.left}}
 for(let n=3;n<=6;n++)for(let t=0;t<10;t++){
  let F=Array.from({length:2*n},()=>{let v=new Set();while(v.size<3)v.add(1+rnd(n));return [...v].map(i=>rnd(2)?i:-i)}),a=originalLift(n,F),r=run(a),count=0;
  for(let x=0n;x<1n<<BigInt(n);x++){points++;if(K.valid(F,x))count++}
  ck((r.status==="WITNESS")===(count>0),"original width-three one defect");if(r.status==="WITNESS")ck(K.valid(F,BigInt(r.witness)&((1n<<BigInt(n))-1n)),"original lift pullback");
  let closure=run(a,{quotientClose:true});ck((closure.status==="WITNESS")===(count>0),"closed original lift truth");if(count)ck(BigInt(closure.stats.quotientLayers.at(-1)?.prefixes??1)===BigInt(r.stats.quotientLayers.at(-1)?.prefixes??1),"closure model count");
  let extra={};if(advanced){extra.indexed=run(a,{quotientIndexed:true,quotientNormalize:true});extra.ordered=run(a,{quotientIndexed:true,quotientNormalize:true,quotientOrder:true});extra.lazy=run(a,{quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true});
   if(extended)extra.pairs=run(a,{quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,quotientPairs:true,quotientDiscriminator:true});
   for(let z of [extra.indexed,extra.ordered,extra.lazy,...(extended?[extra.pairs]:[])]){ck((z.status==="WITNESS")===(count>0),"indexed original truth");if(count)ck((z.stats.quotientLayers.at(-1)?.prefixes??"1")===(r.stats.quotientLayers.at(-1)?.prefixes??"1"),"indexed exact count")}}
  small.push({kind:"one-defect",n,t,count,result:r,closure,...extra})
 }
 // Source-order wide separator with 2^k viable prefixes, but only two
 // residual functions (true, r). Deduplicate before constructing codes.
 for(let k of [8,16,32,64,128,256]){
  let F=Array.from({length:k},(_,i)=>[i+1,k+1]),a=originalLift(k+1,F),r=run(a);
  ck(r.status==="WITNESS"&&r.stats.quotientMaxStates===2,"star quotient "+k+" "+r.reason);
  let cut=r.stats.quotientLayers[k-1];ck(cut.states===2&&cut.semantic===2&&BigInt(cut.prefixes)===(1n<<BigInt(k)),"star cut");
  rows.push({kind:"one-defect-star",k,n:a.n,result:r})
 }
 if(extended){
  // Reuse actual §130 mixed-gauge interval fixtures and all their pins.
  // Independent exhaustive counts, including empty intervals, no witness
  // supplied to any acquisition arm.
  for(let row of intervalCampaign(K).rows){
   let {mode,k,t,n,A,S,exists}=row,a=fixture(k,130987+k*100+t,mode),pins={x:0n,A:BigInt(A),S:BigInt(S)},count=0,checks=0;
   for(let y=0n;y<1n<<BigInt(n);y++){checks++;if((y&pins.A)===pins.A&&(y&pins.S)===y&&K.valid(a.F,y))count++}
   ck(Boolean(count)===exists,"original interval oracle");
   let z=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,quotientPairs:true,quotientDiscriminator:true,interval:pins});
   ck((z.status==="WITNESS")===exists,"indexed interval outcome "+mode+" "+k+" "+t+" "+z.reason);
   if(exists){let y=BigInt(z.witness);ck((y&pins.A)===pins.A&&(y&pins.S)===y&&BigInt(z.stats.quotientLayers.at(-1)?.prefixes??1)===BigInt(count),"indexed interval exact count")}
   controls.push({kind:"indexed-interval",mode,k,t,n,A,S,count,checks,result:z})
  }
  // Held-out sources: independent fixed seed, same density and ingress;
  // no tuning to a supplied endpoint. Keep all refusals.
  seed=1342026;
  for(let k of [40,48,64])for(let t=0;t<2;t++){
   let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};
   for(let i=0;i<k;i++)add([i,k+i,2*k+i]);
   while(T.length<6*k)add([rnd(k),k+rnd(k),2*k+rnd(k)]);
   let plant=T.slice(0,k).map(c=>c.join(","));for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
   let a=lift(3*k,T),x=1n;for(let i=0;i<T.length;i++)if(plant.includes(T[i].join(",")))x|=1n<<BigInt(i+1);ck(K.valid(a.F,x),"heldout plant");
   const lazy=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true});
   const pairs=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,quotientPairs:true,quotientDiscriminator:true});
   if(lazy.status==="WITNESS"&&pairs.status==="WITNESS")ck(lazy.stats.quotientLayers.at(-1).prefixes===pairs.stats.quotientLayers.at(-1).prefixes,"heldout exact count");
   if(obstruction){let cover=run(a,{cover:true,coverMemo:2048}),hall=run(a,{cover:true,coverMemo:2048,coverHall:true}),core=run(a,{cover:true,coverMemo:2048,coverCore:true,coverCoreWidth:12});
   let first=run(a,{cover:true,coverMemo:2048,coverCore:true,coverFirst:true,coverTie:true,coverCoreWidth:8});
   let minCore=run(a,{cover:true,coverMemo:2048,coverCore:true,coverFirst:true,coverTie:true,coverCoreWidth:8,coverMinCore:true});
   let weld=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,coverWeld:true});
   let monitor=run(a,{quotientStates:2048,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,coverMonitor:true});
   rows.push({kind:"heldout-dense",k,t,n:a.n,u:a.u,planted:true,lazy,pairs,cover,hall,core,first,minCore,weld,monitor})}else rows.push({kind:"heldout-dense",k,t,n:a.n,u:a.u,planted:true,lazy,pairs})
  }
 }
 let z=run(hub(4),{},0);ck(z.status==="UNKNOWN","zero cap");controls.push({kind:"budget",result:z});
 return {cap,points,rows,controls,small}
}

function separatorFabric(K,n,H,forms,free,B,stats,width=6,lift=false,exactOne=false){
 if(exactOne&&lift)throw Error('exact-one lift not admitted');
 if(!Number.isInteger(width)||width<0||width>10)throw Error("separator width");
 let q=free.length;const originalQ=q,adj=Array.from({length:q+1},()=>new Set()),factors=[],trace=[],wide=[];
 B.pay(1+q);
 const sort=a=>a.sort((u,v)=>{B.pay();return u-v});
 function clique(ids){for(let i=0;i<ids.length;i++)for(let j=i+1;j<ids.length;j++){B.pay();adj[ids[i]].add(ids[j]);adj[ids[j]].add(ids[i])}}
 function read(f,ids,mask){let a=0;for(let j=0;j<f.ids.length;j++){B.pay(1+ids.length);let p=ids.indexOf(f.ids[j]);if(p<0)throw Error("separator scope");a|=((mask>>p)&1)<<j}return f.table[a]}
 stats.separatorWidth=0;stats.separatorRows=0;stats.separatorFactors=0;stats.separatorPivots=0;stats.separatorOrder=[];
 // Actual original clauses: exact local pullback; remove only constants or
 // full tables, never an untested marginal. A bounded bag includes pivot.
 for(const c of H){
  const S=new Set();for(const l of c){B.pay();for(const j of forms[Math.abs(l)].a){B.pay();S.add(j)}}
  const ids=sort([...S]);if(ids.length>width+1){if(!lift)return {reason:"separator input width"};wide.push(c);continue}
  const table=new Uint8Array(1<<ids.length);let count=0;B.pay(table.length);
  for(let mask=0;mask<table.length;mask++){
   let paid=0;for(const l of c){B.pay();const f=forms[Math.abs(l)];let b=f.b;for(const j of f.a){B.pay(1+ids.length);b^=(mask>>ids.indexOf(j))&1}if(b===Number(l>0))paid++}const ok=exactOne?paid===1:paid>0;
   table[mask]=Number(ok);count+=Number(ok);stats.separatorRows++;
  }
  if(!count)return {reason:"separator local obstruction"};
  if(count===table.length)continue;
  // Exact inessential-coordinate removal, including constants after pullback.
  let keep=ids.filter((_,j)=>{for(let m=0;m<table.length;m++){B.pay();if(table[m]!==table[m^(1<<j)])return true}return false});
  let compact=new Uint8Array(1<<keep.length);B.pay(compact.length);for(let m=0;m<compact.length;m++){let a=0;for(let j=0;j<keep.length;j++){B.pay(1+ids.length);a|=((m>>j)&1)<<ids.indexOf(keep[j])}compact[m]=table[a]}
  clique(keep);factors.push({ids:keep,table:compact});stats.separatorFactors++;
 }
 if(lift){
  stats.separatorWide=wide.length;stats.separatorAux=0;
  if(wide.length){
   // Original factorDAG emitter: unique gate values on the original
   // free input. Only wide factors are lifted; no original clause omitted.
   const G=K.factorDAG(originalQ,B),g=new Map();
   function form(v){if(g.has(v))return g.get(v);let f=forms[v],a=f.b?-1:1;
    for(let j of sort([...f.a])){B.pay();let u=j+1;a=G.or(G.and(a,-u),G.and(-a,u))}g.set(v,a);return a}
   const roots=wide.map(c=>{B.pay(1+c.length);return G.any(c.map(l=>l>0?form(l):-form(-l)))});
   const zero=q+1,em=G.emit(roots,Array.from({length:q},(_,i)=>i+1),zero,zero);
   q=em.nv;B.pay(1+q-originalQ);while(adj.length<=q)adj.push(new Set());
   stats.separatorAux=q-originalQ;
   for(const c of em.F.concat([[-zero]],em.roots.map(l=>[l]))){
    B.pay(1+c.length);const ids=sort([...new Set(c.map(Math.abs))]);if(ids.length>width+1)return {reason:"separator gate width"};
    const table=new Uint8Array(1<<ids.length);B.pay(table.length);
    for(let m=0;m<table.length;m++){B.pay(1+c.length*ids.length);table[m]=Number(c.some(l=>Boolean(m>>ids.indexOf(Math.abs(l))&1)===(l>0)));stats.separatorRows++}
    clique(ids);factors.push({ids,table});stats.separatorFactors++;
   }
  }
 }
 const live=new Set(Array.from({length:q},(_,i)=>i+1)),order=[],bags=[];
 while(live.size){
  let v=0;for(const u of live){B.pay();if(!v||adj[u].size<adj[v].size||adj[u].size===adj[v].size&&u<v)v=u}
  const ns=sort([...adj[v]]);stats.separatorWidth=Math.max(stats.separatorWidth,ns.length);
  if(ns.length>width)return {reason:"separator induced width"};
  order.push(v);bags.push(ns);clique(ns);for(const u of ns){B.pay();adj[u].delete(v)}adj[v].clear();live.delete(v)
 }
 stats.separatorOrder=order.slice();const rank=new Int32Array(q+1);for(let i=0;i<q;i++){B.pay();rank[order[i]]=i}
 const buckets=Array.from({length:q},()=>[]);
 function route(f){let i=q;for(const v of f.ids){B.pay();i=Math.min(i,rank[v])}if(i===q){if(!f.table[0])return false}else buckets[i].push(f);return true}
 for(const f of factors)if(!route(f))return {reason:"separator obstruction"};
 for(let i=0;i<q;i++){
  const v=order[i],active=buckets[i],S=new Set();for(const f of active)for(const u of f.ids){B.pay();if(u!==v)S.add(u)}
  const ids=sort([...S]);if(ids.some(u=>!bags[i].includes(u)))throw Error("fill certificate");
  const full=[v,...ids],table=new Uint8Array(1<<ids.length),choice=new Uint8Array(table.length);B.pay(2*table.length);
  let count=0;for(let m=0;m<table.length;m++){let a=active.every(f=>read(f,full,m<<1)),b=active.every(f=>read(f,full,(m<<1)|1));B.pay(2+active.length);table[m]=Number(a||b);choice[m]=Number(!a&&b);count+=table[m];stats.separatorRows+=2}
  trace.push({v,ids,table,choice});stats.separatorPivots++;
  if(!count)return {reason:"separator obstruction"};
  if(count!==table.length&&!route({ids,table}))return {reason:"separator obstruction"};
 }
 const bits=new Uint8Array(q+1);B.pay(q+1);
 for(let i=trace.length-1;i>=0;i--){let t=trace[i],m=0;for(let j=0;j<t.ids.length;j++){B.pay();m|=bits[t.ids[j]]<<j}if(!t.table[m])throw Error("separator reopening");bits[t.v]=t.choice[m]}
 const y=new Int8Array(n+1);B.pay(n+1);for(let v=1;v<=n;v++){let f=forms[v],b=f.b;for(let j of f.a){B.pay();b^=bits[j]}y[v]=b}return {y}
}

function separatorCampaign(K,liftTest=false){
 const cap=30000000,rows=[],controls=[],liftRows=[];let points=0,small=0;
 const ck=(x,m)=>{if(!x)throw Error(m)};
 function specimen(k,t){
  let seed=132369+k*137+t,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  let n=4*k+1,ids=Array.from({length:4*k},(_,i)=>i+2);for(let i=ids.length-1;i>0;i--){let j=rnd(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}
  const L=ids.map(v=>rnd(2)?v:-v),x=i=>L[i%k],p=i=>L[k+i],s=i=>L[2*k+i],z=i=>L[3*k+i],F=[[1]],scopes=[],cross=[];
  function row(c){scopes.push(c);F.push([-1,...c]);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-1,-c[i],-c[j]])}
  let plant=1n;function set(l,b){if((l>0)===b)plant|=1n<<BigInt(Math.abs(l)-1)}
  for(let i=0;i<k;i++){row([x(i),p(i),s(i)]);row([x(i+1),-p(i),z(i)]);let c=[x(i),x(i+1),x(i+2)];cross.push(c);F.push([-1,...c]);let a=i%3===0,b=(i+1)%3===0,pp=b;set(x(i),a);set(p(i),pp);set(s(i),!a&&!pp);set(z(i),!b&&pp)}
  return {n,F,plant,L,scopes,cross,k}
 }
 function run(a,opts={},budget=cap){let B=new K.Work(budget);try{let Q=K.productiveSource(a.n,a.F,0n,B);ck(Q.defect===1,"one defect");let r=hyperTrade(K,a.n,Q,B.left,{chart:true,chartCross:true,separator:true,...opts});if(r.status==="WITNESS")ck(K.valid(a.F,BigInt(r.witness)),"original replay");return {...r,totalWork:budget-B.left+r.work}}catch(e){if(!(e instanceof K.Refusal))throw e;return {status:"UNKNOWN",reason:"source budget",totalWork:budget-B.left}}}
 for(let k of [3,6,12,24,48,96,144])for(let t=0;t<3;t++){
  const a=specimen(k,t);ck(K.valid(a.F,a.plant),"fixture");let r=run(a);ck(r.status==="WITNESS","separator "+k+" "+JSON.stringify(r));ck(r.stats.chartFree===2*k&&r.stats.chartRank===2*k,"independent rows");ck(r.stats.separatorWidth<=6&&r.stats.separatorPivots===2*k,"width");
  let solutions=null;if(k===3){solutions=0;for(let v=0n;v<1n<<BigInt(a.n);v++){points++;if(K.valid(a.F,v))solutions++}ck(solutions>0,"small");small++}
  let prev=run(a,{separator:false,smallChart:true});ck(prev.status==="UNKNOWN"&&prev.reason==="nonbinary chart","prior refusal");
  rows.push({k,t,n:a.n,solutions,prior:prev.status,result:r});
  if(t===0){
   const all=(1n<<BigInt(a.n))-1n,v=1n<<BigInt(Math.abs(a.L[0])-1),A=a.plant&v,S=A?all:all^v;
   let pin=run(a,{interval:{x:0n,A,S}});ck(pin.status==="WITNESS"&&((BigInt(pin.witness)&v)===A),"interval");controls.push({kind:"pin",k,result:pin});
   let budget=run(a,{},0);ck(budget.status==="UNKNOWN","cap");controls.push({kind:"cap",k,result:budget});
   if(k>=12){let w={...a,F:a.F.concat([[-1,...a.L.slice(0,8)]])},z=run(w);ck(z.status==="UNKNOWN"&&z.reason==="separator input width","wide control");controls.push({kind:"wide",k,result:z});if(liftTest){
    // Whole ring clause, support grows with the source. Preserve cyclic
    // source order in the OR emitter; no planted assignment supplied.
    for(let size of [8,k]){
     let u={...a,F:a.F.concat([[-1,...a.L.slice(0,size)]])},v=run(u,{separatorLift:true});
     if(v.status==="WITNESS")ck(K.valid(u.F,BigInt(v.witness)),"lift witness");
     liftRows.push({kind:"wide",k,size,result:v})
    }
    // A nonredundant wide crossing: false on the original phase-zero
    // plant, true on the shifted phase-one section. No plant supplied.
    const nonred=a.L.slice(0,k).filter((_,i)=>i%3!==0),nr={...a,F:a.F.concat([[-1,...nonred]])};
    ck(!K.valid(nr.F,a.plant),"nonredundant original crossing");
    let direct=run(nr),lifted=run(nr,{separatorLift:true});
    ck(direct.status==="UNKNOWN"&&direct.reason==="separator input width","nonredundant wide control");
    ck(lifted.status==="WITNESS"&&K.valid(nr.F,BigInt(lifted.witness)),"nonredundant lifted witness "+JSON.stringify(lifted));
    liftRows.push({kind:"nonredundant-wide",k,size:nonred.length,result:lifted,direct:direct.status});
    if(k===12){
     const L=a.L.slice(0,k).map(l=>Boolean(a.plant&(1n<<BigInt(Math.abs(l)-1)))===(l>0)?l:-l),F=a.F.slice();
     for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)F.push([-1,L[i],L[j]]);
     const u={...a,F};ck(K.valid(F,a.plant),"clique plant");let v=run(u,{separatorLift:true});
     ck(v.status==="UNKNOWN"&&v.reason==="separator induced width","induced-width control "+JSON.stringify(v));
     liftRows.push({kind:"inhabited-clique",k,result:v})
    }
   }}
  }
 }
 // All eight patterns forbidden on the SAME original triple. No positive
 // result may be published for this inhabited-parity but empty CNF.
 let a=specimen(3,0),c=a.L.slice(0,3),bad={...a,F:a.F.concat(Array.from({length:8},(_,m)=>[-1,...c.map((l,j)=>(m>>j&1)?-l:l)]))};let z=run(bad);ck(z.status==="UNKNOWN","empty control");controls.push({kind:"empty",result:z});
 return {cap,small,points,rows,controls,...(liftTest?{liftRows}:{})}
}

function smallFabricFactor(K,n,H,forms,free,B,stats){
 const G=K.factorDAG(free.length,B),order=free.map((_,i)=>i+1),g=Array(n+1);
 for(let v=1;v<=n;v++){
  const f=forms[v];let a=f.b?-1:1,ids=[...f.a].sort((x,y)=>{B.pay();return x-y});
  for(const j of ids){B.pay();const u=j+1;a=G.or(G.and(a,-u),G.and(-a,u))}
  g[v]=a;
 }
 const factors=new Set();
 for(const c of H){B.pay(1+c.length);const lits=[...new Set(c.map(l=>l>0?g[l]:-g[-l]))].sort((a,b)=>{B.pay();return a-b});factors.add(G.any(lits))}
 const z=G.projectBuckets([...factors],order),ev=G.evaluator(0n);
 stats.chartFactorCount=factors.size;stats.chartFactorPeak=z.peak;stats.chartFactorPivots=z.trace.length;
 if(!z.factors.every(ev))return {reason:"small factor obstruction"};
 const seed=G.reopen(z,0n),read=G.evaluator(seed),y=new Int8Array(n+1);B.pay(1+n);
 for(let v=1;v<=n;v++)y[v]=Number(read(g[v]));
 return {y};
}

function binaryFabricCampaign(K){
 const ck=(x,m)=>{if(!x)throw Error(m)},cap=10000000;
 function specimen(k,t){
  let seed=131369+k*137+t,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  let E=[];for(let i=0;i<k;i++)for(let d of [...new Set([0,1,3%k])])E.push([i,k+(i+d)%k]);
  let n=2*k+E.length+1,ids=Array.from({length:n-1},(_,i)=>i+2);
  for(let i=ids.length-1;i>0;i--){let j=rnd(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}
  const L=ids.map(v=>rnd(2)?v:-v),F=[[1]],scopes=[],cross=[];
  for(let j=0;j<E.length;j++){let [u,v]=E[j],c=[L[u],L[v],L[2*k+j]];scopes.push(c);F.push([-1,...c]);for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)F.push([-1,-c[a],-c[b]])}
  for(let i=0;i<k;i++){let c=[L[i],L[(i+1)%k]];cross.push(c);F.push([-1,...c])}
  return {n,F,L,scopes,cross,E,k};
 }
 const rows=[];let points=0,small=0,large=0,negative=0,maxFree=0,sharedCapRefusals=0;
 const additional=[];
 for(let k of [2,3,4,8,16,32,64,128])for(let t=0;t<3;t++){
  const a=specimen(k,t),{n,F,L,scopes,E}=a,B=new K.Work(cap),Q=K.productiveSource(n,F,0n,B),q=hyperTrade(K,n,Q,B.left,{chart:true});
  ck(Q.defect===1&&q.status==="WITNESS"&&K.valid(F,BigInt(q.witness)),"chart witness "+k+" "+JSON.stringify(q));
  ck(q.stats.chartRank===E.length&&q.stats.chartFree===2*k&&q.stats.chartWidth===2,"independent row/slack chart");
  let x=BigInt(q.witness),base=1n;
  for(let i=0;i<L.length;i++)if((L[i]>0)===(i>=2*k))base|=1n<<BigInt(Math.abs(L[i])-1);
  const truth=(l,z)=>Boolean(z&(1n<<BigInt(Math.abs(l)-1)))===(l>0);
  ck(scopes.every(c=>c.filter(l=>truth(l,base)).length===1&&c.filter(l=>truth(l,x)).length===1),"integer conservation both endpoints");
  ck(a.cross.every(c=>!c.some(l=>truth(l,base)))&&a.cross.every(c=>c.some(l=>truth(l,x))),"productive trade");
  let d=x^base,changed=0;while(d){d&=d-1n;changed++}
  let solutions=null;if(k<=3){solutions=0;for(let y=0n;y<1n<<BigInt(n);y++){points++;if(K.valid(F,y))solutions++}ck(solutions>0,"exhaustive");small++}else large++;
  maxFree=Math.max(maxFree,q.stats.chartFree);
  let tight;try{let b=new K.Work(1000000),p=K.productiveSource(n,F,0n,b);tight=hyperTrade(K,n,p,b.left,{chart:true}).status}catch(e){if(!(e instanceof K.Refusal))throw e;tight="UNKNOWN"}sharedCapRefusals+=Number(tight==="UNKNOWN");
  rows.push({k,t,n,rows:E.length,changed,solutions,work:cap-B.left+q.work,tight,chart:q.stats,witness:q.witness});
  if(t===0){if(k>=4){let wide=F.concat([[-1,L[0],L[1],L[2]]]),z=hyperTrade(K,n,K.productiveSource(n,wide,0n,new K.Work(cap)),cap,{chart:true});ck(z.status==="UNKNOWN"&&z.reason==="nonbinary chart","wide refusal");negative++}
   if(k>=4){
    const taut=F.concat([[-1,...scopes[0],L[1],L[2]]]),b=new K.Work(cap),p=K.productiveSource(n,taut,0n,b),v=hyperTrade(K,n,p,b.left,{chart:true});
    ck(v.status==="WITNESS"&&v.stats.chartTautologies>=1&&K.valid(taut,BigInt(v.witness)),"wide implied clause");
    additional.push({kind:"wide-parity-tautology",k,work:cap-b.left+v.work,width:v.stats.chartWidth,tautologies:v.stats.chartTautologies});
    // Root from the conservation-feasible base: prescribe one original
    // coordinate of the previously verified target, without passing it.
    const all=(1n<<BigInt(n))-1n,root=1n<<BigInt(Math.abs(L[0])-1),A=((x^base)&root)?root:0n,S=A?all:all^root;
    const rootBase=base,bb=new K.Work(cap),pp=K.productiveSource(n,F,0n,bb),w=hyperTrade(K,n,pp,bb.left,{chart:true,interval:{x:rootBase,A,S}});
    ck(w.status==="WITNESS"&&K.valid(F,BigInt(w.witness))&&(((BigInt(w.witness)^base)&root)===A),"root interval replay");
    additional.push({kind:"single-coordinate-interval",k,work:cap-bb.left+w.work,rootFlip:A!==0n,width:w.stats.chartWidth});
   }
   let z=hyperTrade(K,n,Q,0,{chart:true});ck(z.status==="UNKNOWN","budget refusal");negative++;
  }
 }
 return {small,large,points,negative,maxFree,sharedCapRefusals,rows,additional};
}

function binaryFabricOverlapCampaign(K,hybrid=false){
 const cap=10000000,rows=[];
 for(let mode of ["cycle","random"])for(let k of [16,32,64,96,128])for(let t=0;t<3;t++){
  const {n,F,plant}=fixture(k,130369+k*100+t,mode),B=new K.Work(cap),Q=K.productiveSource(n,F,0n,B);
  if(Q.defect!==1||!K.valid(F,plant))throw Error("original source");
  const result=hyperTrade(K,n,Q,B.left,{chart:true,chartCross:hybrid,smallChart:hybrid});
  if(result.status==="WITNESS"&&!K.valid(F,BigInt(result.witness)))throw Error("original replay");
  rows.push({mode,k,t,n,totalWork:cap-B.left+result.work,result})
 }
 return {cap,rows};
}


function cutModularCampaign(K,dense=true,search=false,cap=80000000){
 if(!Number.isSafeInteger(cap)||cap<=0)throw Error('campaign cap');
 const rows=[],controls=[],ck=(b,m)=>{if(!b)throw Error(m)},opts={quotient:true,quotientIndexed:true,quotientNormalize:true,quotientOrder:true,quotientLazy:true,quotientStates:2048,quotientAudit:true};
 function run(a,extra={},originalOnly=false){
  const B=new K.Work(cap),Q=K.productiveSource(a.n,a.F,0n,B);
  if(!originalOnly)ck(Q.defect===1,"one defect");
  // Mixed-sign controls have no required one-defect base: use original
  // source unchanged, never the productive relaxation of multiple defects.
  const r=hyperTrade(K,a.n,originalOnly?{F:a.F}:Q,B.left,{...opts,...extra});if(r.status==="WITNESS")ck(K.valid(a.F,BigInt(r.witness)),"original endpoint");
  const s=r.stats;return {status:r.status,reason:r.reason,work:cap-B.left+r.work,states:s.quotientTotalStates,peak:s.quotientMaxStates,count:r.status==="WITNESS"?(extra.cover?s.coverCount:s.quotientLayers?.at(-1)?.prefixes??"1"):null,build:s.cutModularBuild,checks:s.cutModularChecks,queries:s.cutModularQueries,prunes:s.cutModularPrunes,replay:s.cutModularReplay,audit:s.cutModularAudit,first:s.cutModularFirst,nodes:s.coverNodes,branches:s.coverBranches,coreHits:s.coverCoreHits,backjumps:s.coverCoreBackjumps,touches:s.coverTrailTouches,undos:s.coverTrailUndos,localCalls:s.coverLocalCalls,localTests:s.coverLocalTests,localRows:s.coverLocalRows,localHits:s.coverLocalHits,localF2:s.coverLocalF2,localF3:s.coverLocalF3,localFirst:s.coverLocalFirst,scalarScores:s.coverScalarScores,scalarHits:s.coverScalarHits,owned:s.coverOwnedForces,delta:s.coverCoreIndex?.coreDeltaLookups,fallback:s.coverCoreIndex?.coreDeltaFallbacks,deltaTests:s.coverCoreIndex?.coreDeltaTests,pubQueries:s.coverCoreIndex?.corePublicationQueries,pubTests:s.coverCoreIndex?.corePublicationTests,pubRetired:s.coverCoreIndex?.corePublicationRetired,pubOverflow:s.coverCoreIndex?.corePublicationOverflow,sparseQueries:s.coverCoreIndex?.coreSparseQueries,sparseWords:s.coverCoreIndex?.coreSparseWords,packedMoves:s.coverPackedMoves,packedCopies:s.coverPackedCopies,groupQueries:s.coverCoreIndex?.coreGroupQueries,groupVisits:s.coverCoreIndex?.coreGroupVisits,groupTests:s.coverCoreIndex?.coreGroupTests,attempts:s.coverCorePublications,skipped:s.coverCoreSkipped,activePeak:s.coverCoreIndex?.maxCoreFrontier,insertions:s.coverCoreIndex?.coreInsertions,subsumed:s.coverCoreIndex?.coreSubsumed,retired:s.coverCoreIndex?.coreRetired,evictions:s.coverCoreIndex?.coreEvictions,slotPeak:s.coverSlotPeak,slotReuse:s.coverSlotReuse,slotReleases:s.coverSlotReleases,proofNodes:s.coverProofNodes,proofRoots:s.coverProofRoots,adjChecks:s.coverAdjChecks,adjRemovals:s.coverAdjRemovals,adjScores:s.coverAdjScores,snapshot:s.coverSnapshot,cellNodes:s.coverCellNodes,cellEdges:s.coverCellEdges,islandScans:s.coverIslandScans,islandSplits:s.coverIslandSplits,islandRows:s.coverIslandRows,widthChecks:s.coverWidthChecks,widthSkipped:s.coverWidthSkipped,widthRejected:s.coverWidthRejected,widthMaxObserved:s.coverWidthMaxObserved,f3Admitted:s.coverF3BoundaryAdmitted,f3Scans:s.coverF3BoundaryScans,f3Cuts:s.coverF3BoundaryCuts,f3Rejects:s.coverF3BoundaryRejects,f3Joins:s.coverF3BoundaryJoins,f3ProofRows:s.coverF3BoundaryProofRows,f3DoubleCuts:s.coverF3DoubleCuts,f3PendingRows:s.coverF3PendingRows,f3RankChecks:s.coverF3RankChecks,f3RankEligible:s.coverF3RankEligible,f3RankRows:s.coverF3RankRows,f3RankHits:s.coverF3RankHits,f3RankOrdered:s.coverF3RankOrdered,f3FibreQueries:s.coverF3FibreQueries,f3FibrePositive:s.coverF3FibrePositive,f3FibreNegative:s.coverF3FibreNegative,f3FibreRebound:s.coverF3FibreRebound,f3FibreRefused:s.coverF3FibreRefused,f3FibrePeak:s.coverF3FibrePeak,f3FibreRebindNodes:s.coverF3FibreRebindNodes,f3Algebraic:s.coverF3Algebraic,conditionedGlobal:s.coverF3Conditioned,conditionedZeroReplay:s.coverConditionedZeroReplay,longRow:s.coverLongSupportRow,globalZeroReplay:s.coverGlobalZeroReplay,globalZeroTamper:s.coverGlobalZeroTamper,f3TritChecks:s.coverF3TritChecks,f3TritHits:s.coverF3TritHits,f3TritChildren:s.coverF3TritChildren,f3OddCalls:s.coverF3OddCalls,f3OddEdges:s.coverF3OddEdges,f3OddHits:s.coverF3OddHits,f3OddCycleRows:s.coverF3OddCycleRows,suffixQueries:s.coverSuffixQueries,suffixPositive:s.coverSuffixPositive,suffixNegative:s.coverSuffixNegative,suffixRebound:s.coverSuffixRebound,suffixRefused:s.coverSuffixRefused,suffixRebindNodes:s.coverSuffixRebindNodes,suffixPeak:s.coverSuffixPeak,suffixEvictions:s.coverSuffixEvictions,packedTrailRecords:s.coverPackedTrailRecords,packedTrailUndo:s.coverPackedTrailUndo,packedTrailPeak:s.coverPackedTrailPeak,packedTrailBoundaries:s.coverPackedTrailBoundaries,hallAdmitted:s.coverHallCoreAdmitted,hallCalls:s.coverHallCoreCalls,hallPairs:s.coverHallCorePairs,hallHits:s.coverHallCoreHits,hallRows:s.coverHallCoreRows,hallBlockers:s.coverHallCoreBlockers,hallReplay:s.coverHallCoreReplay,hallTamper:s.coverHallCoreTamper}
 }
 function liftRows(n,C){
  const F=[[1]];for(let R of C){let c=[-1,...R.map(l=>l>0?l+1:l-1)];F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  return {n:n+1,F}
 }
 function truth(a){let count=0;for(let x=0n;x<1n<<BigInt(a.n);x++)if(K.valid(a.F,x))count++;return count}
 const triple=[];for(let j=2;j<=5;j++)triple.push([1,...[2,3,4,5].filter(i=>i!==j)]);
 const cases=[["F3-selective",liftRows(5,triple)],["F2-odd",liftRows(4,[[1,2,3],[1,3,4],[1,4,2]])],["signed",liftRows(4,[[1,-2,3],[1,3,4],[1,4,-2]])],["wide-relaxation",liftRows(4,[[1,2,3,4]])]];
 let R=[[1,2],[1,3],[2,3],[1,2,3],[-1,2],[-2,3]];
 for(let mask=0;mask<64;mask++)cases.push(["enumerated-"+mask,liftRows(3,R.filter((_,j)=>mask>>j&1))]);
 if(!search)for(let [name,a] of cases){
  let count=truth(a),base=run(a,{quotientOrder:false},true),f2=run(a,{quotientOrder:false,cutModular:2},true),f3=run(a,{quotientOrder:false,cutModular:3},true),both=run(a,{quotientOrder:false,cutModular:true},true);
  for(let z of [base,f2,f3,both]){ck((z.status==="WITNESS")===(count>0),"truth "+name);if(count)ck(Number(z.count)===count,"count "+name)}
  if(name==="F3-selective")ck(f3.first?.stage===1&&f3.first.core.length===1&&f3.first.core[0]===-2&&(!f2.first||f2.first.stage>1),"F3 distinct cut "+JSON.stringify({f2,f3}));
  if(name==="F2-odd")ck(f2.prunes>0,"F2 control");
  controls.push({name,count,base,f2,f3,both});
 }
 if(search==='snapshot'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverMemo:1,coverRecycle:true,coverSnapshot:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),opt=run(a,cfg,true);
   ck((opt.status==="WITNESS")===(count>0),"snapshot truth "+mask);if(count)ck(Number(opt.count)===count,"snapshot count "+mask);
   if(opt.snapshot)ck(opt.snapshot.tamper>=1,"snapshot audit");controls.push({name:"snapshot-"+mask,count,opt})
  }
 }else if(search==='f3-odd'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  for(let t=0;t<18;t++){
   let n=t<6?4:6,R=[];
   if(t<6)for(let i=1;i<=4;i++)for(let j=i+1;j<=4;j++)R.push([i,j]);
   else if(t<12)for(let i=1;i<=3;i++)for(let j=4;j<=6;j++)R.push([i,j]);
   else R=[[1,2],[2,3],[3,4],[4,5],[5,1],[3,5,6]];
   R=R.map(row=>row.map(v=>1+(v-1+t)%n));R=R.slice(t%R.length).concat(R.slice(0,t%R.length));
   const a=liftRows(n,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3Odd:1},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"odd truth");if(count)ck(Number(z.count)===count,"odd count");ck(z.snapshot,"odd snapshot")}
   if(t<6||t>=12)ck(opt.f3OddHits===1&&opt.nodes===1,"odd cycle root rejection");
   else ck(opt.f3OddHits===0&&count===2,"bipartite odd control");
   controls.push({name:"F3-odd-"+t,count,base,opt})
  }
 }else if(search==='f3-trit'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverF3Rank:96,coverSnapshot:true,coverSnapshotAudit:true};
  for(let t=0;t<12;t++){
   // K4 is a connected 3-uniform incidence system with consistent
   // F3 equations and unique ternary solution all 2, no Boolean lift.
   // K3,3 is the inhabited comparison.
   let R=[],n=t<6?4:6;
   if(t<6)for(let i=1;i<=4;i++)for(let j=i+1;j<=4;j++)R.push([i,j]);
   else for(let i=1;i<=3;i++)for(let j=4;j<=6;j++)R.push([i,j]);
   R=R.map(row=>row.map(v=>1+(v-1+t)%n));R=R.slice(t%R.length).concat(R.slice(0,t%R.length));
   const a=liftRows(n,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3Trit:true},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"trit truth");if(count)ck(Number(z.count)===count,"trit count");ck(z.snapshot,"trit snapshot")}
   if(t<6)ck(opt.f3TritHits===1&&opt.nodes===1&&opt.f3RankHits===0,"F3 consistent Boolean obstruction");
   else ck(opt.f3TritHits===0&&count===2,"F3 inhabited trit");
   controls.push({name:"F3-trit-"+t,count,base,opt})
  }
 }else if(search==='hall-core'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  for(let t=0;t<12;t++){
   let T=[];for(let i=0;i<3;i++)T.push([i,4,8+i],[i,5,8+i+1]);T.push([3,6,8],[3,6,9],[3,7,10],[3,7,11]);
   if(t>=6)T.push([2,6,10],[2,7,11]);
   let R=Array.from({length:12},()=>[]);for(let i=0;i<T.length;i++)for(let j of T[i])R[4*Math.floor(j/4)+(j+t)%4].push(1+(i+t)%T.length);
   ck(new Set(R.map(x=>x.join(","))).size===12&&R.every(x=>x.length>=2),"Hall fixture distinct rows");
   let a=liftRows(T.length,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverHallCore:1},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"Hall truth");if(count)ck(Number(z.count)===count,"Hall count");ck(z.snapshot,"Hall snapshot")}
   ck(opt.hallAdmitted,"Hall source admission");if(t<6)ck(count===0&&opt.hallHits===1&&opt.nodes===1&&opt.hallReplay>=2,"Hall root proof");
   controls.push({name:"hall-core-"+t,count,base,opt})
  }
  // Conditioned Hall deficit: selecting column 1 removes L0,R0,Z0.
  // L1,L2 then have only R1 as a projected neighbour; choosing the
  // other original L0 alternative allows valid lifts.
  {
   const T=[[0,0,0],[0,2,1],[1,1,2],[1,1,3],[1,2,0],[2,1,3],[2,1,4],[2,3,0],[3,2,2],[3,2,4],[3,3,1],[3,4,2],[4,3,2],[4,3,4],[4,4,1],[4,4,3],[1,0,4],[2,0,2],[3,3,0],[4,4,4]];
   const R=Array.from({length:15},()=>[]);for(let i=0;i<T.length;i++){let [l,r,z]=T[i];R[l].push(i+1);R[5+r].push(i+1);R[10+z].push(i+1)}
   const a=liftRows(T.length,R);
   // Exhaust exactly one original column per first-part row and replay
   // each full candidate against the original CNF. This enumerates all
   // original models because the first-part rows partition columns.
   let count=0;
   function enumerate(j,x){if(j===5){if(K.valid(a.F,x))count++;return}for(let v of R[j])enumerate(j+1,x|(1n<<BigInt(v)))}
   enumerate(0,1n);
   const base=run(a,{...cfg,coverTie:false},true),opt=run(a,{...cfg,coverTie:false,coverHallCore:1},true);
   ck(count>0&&base.count===String(count)&&opt.count===String(count)&&opt.hallBlockers>0&&opt.hallTamper===2&&opt.snapshot,"conditioned Hall proof "+JSON.stringify(opt));
   controls.push({name:"hall-conditioned",count,base,opt})
  }
  // Deterministic small planted incidence systems; source and witness
  // are independently enumerated, no plant enters the receiver.
  let seed=1420369;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  for(let t=0;t<48;t++){
   const T=[],seen=new Set(),push=v=>{let key=v.join(",");if(!seen.has(key)){seen.add(key);T.push(v)}};
   for(let i=0;i<4;i++)push([i,4+i,8+i]);
   while(T.length<14)push([rnd(4),4+rnd(4),8+rnd(4)]);
   let R=Array.from({length:12},()=>[]);for(let i=0;i<T.length;i++)for(let j of T[i])R[j].push(i+1);
   if(R.some(r=>r.length<2)||new Set(R.map(r=>r.join(","))).size!==12)continue;
   const a=liftRows(T.length,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverHallCore:1},true);
   ck(count>0&&base.count===String(count)&&opt.count===String(count)&&opt.snapshot,"Hall original residual count");
   controls.push({name:"hall-residual-"+t,count,base,opt})
  }
 }else if(search==='packed-trail'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  const R=[[1,2],[1,3],[2,3],[3,4],[4,5],[5,6],[1,2,6]];
  for(let mask=0;mask<128;mask++){
   let a=liftRows(6,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverPackedTrail:true},true);
   for(let z of [base,opt])ck((z.status==="WITNESS")===(count>0),"packed trail status "+mask);
   if(count)ck(Number(opt.count)===count,"packed trail count "+mask);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"packed trail trace");ck(opt.snapshot,"packed trail snapshot");
   controls.push({name:"packed-trail-"+mask,count,base,opt})
  }
 }else if(search==='suffix'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  const G=[[1,2],[1,3],[2,3],[3,4],[4,5],[5,6],[1,2,6]];
  for(let mask=0;mask<128;mask++){
   const a=liftRows(6,G.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverSuffixMemo:64},true),first=run(a,{...cfg,coverSuffixMemo:64,coverFirst:true},true);
   for(let z of [base,opt,first])ck((z.status==="WITNESS")===(count>0),"suffix truth "+mask);
   if(count)ck(Number(opt.count)===count,"suffix count "+mask);ck(opt.snapshot,"suffix snapshot");
   controls.push({name:"suffix-"+mask,count,base,opt,first})
  }
  for(let k of [4,8,16]){
   let R=[];for(let i=0;i<k;i++){R.push([2*i+1,2*i+2]);R.push([2*i+1,2*i+2,2*k+1])}
   let a=liftRows(2*k+1,R),opt=run(a,{...cfg,coverSuffixMemo:512},true);
   ck(opt.status==="WITNESS"&&BigInt(opt.count)===(1n<<BigInt(k))&&opt.suffixPositive>0,"suffix positive reuse");
   controls.push({name:"suffix-binary-"+k,count:String(1n<<BigInt(k)),opt})
  }
  // Distinct original a,b have identical incidence. Choosing either
  // blocks d and leaves an odd triangle of duplicated choices; c
  // instead permits d and two valid z lifts. No supplied solution.
  for(let t=0;t<6;t++){
   let R=[[1,2,3],[1,2,4],[4,5,6,7,8],[7,8,9,10],[9,10,5,6]];
   R=R.map(r=>r.map(v=>1+(v-1+t)%10));
   let a=liftRows(10,R),count=truth(a),base=run(a,{...cfg,coverTie:false},true),opt=run(a,{...cfg,coverTie:false,coverSuffixMemo:512},true);
   ck(count===2&&base.count==="2"&&opt.count==="2"&&opt.suffixRebound>0&&opt.snapshot?.nodes>0,"changed prefix negative suffix "+t+" "+JSON.stringify(opt));
   controls.push({name:"suffix-rebind-"+t,count,base,opt})
  }
  // Same selected boundary residual but distinct blockers. Existing
  // original F3 fibre fixture, now without any separator discovery.
  for(let t=0;t<6;t++){
   let T=[[0,1,2],[3,4,5],[0,3,4],[1,2,5],[1,3,5],[2,4,5]];
   for(let i=0;i<9;i++)T.push([6+i,6+(i+8)%9,15+i%3]);T.push([0,6,7],[0,8,9]);
   let R=Array.from({length:18},()=>[]);for(let i=0;i<T.length;i++)for(let j of T[i])R[j].push(1+(i+t%3)%T.length);
   let a=liftRows(T.length,R),base=run(a,cfg,true),opt=run(a,{...cfg,coverSuffixMemo:512},true);
   ck(base.status!=="WITNESS"&&opt.status!=="WITNESS"&&opt.snapshot?.exhaustion,"suffix empty proof");controls.push({name:"suffix-empty-"+t,count:0,base,opt})
  }
 }else if(search==='f3-global-conditioned'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverF3Algebraic:1000000,coverF3AlgebraicWidth:1,coverF3Global:true,coverF3GlobalNegative:true,coverF3MatroidDiscovery:150000,coverSnapshot:true};
  const adaptive={coverF3Conditioned:1000000,coverF3ConditionedSlice:300000,coverF3ConditionedNegative:true};
  function check(a,count,name,extra={},conditional=adaptive,requireWitness=true){
   const base=run(a,{...cfg,...extra},true),opt=run(a,{...cfg,...extra,...conditional},true);
   for(const z of [base,opt]){if(z.status==="WITNESS")ck(count>0n&&BigInt(z.count)===count,"conditioned original count "+name)}
   if(count===0n)ck(opt.status!=="WITNESS"&&opt.snapshot?.exhaustion,"conditioned original negative "+name);
   if(count>0n&&requireWitness)ck(opt.status==="WITNESS","conditioned witness "+name);
   controls.push({name,count:String(count),base,opt})
  }
  const R0=[[1,2],[1,3],[2,3],[3,4],[4,5],[5,6],[1,2,6]];
  for(let mask=0;mask<128;mask++){let a=liftRows(6,R0.filter((_,j)=>mask>>j&1));check(a,BigInt(truth(a)),"conditioned-small-"+mask,{coverF3Algebraic:0})}
  // Connected global switch family. Selecting the gate leaves 2^k
  // local covers; each selector has one completion.
  for(let k of [3,4,8,16,32]){
   const g=4*k+1,s=3,n=g+s,R=[[g,g+1,g+2,g+3]];
   for(let j=0;j<4;j++)for(let i=0;i<k;i++){
    const v=[i+1,k+i+1,2*k+i+1,3*k+i+1],row=[v[j],v[(j+1)%4]];
    for(let h=0;h<s;h++){const q=((i>>h)+h)%4;if(q===j||q===(j+1)%4)row.push(g+h+1)}
    R.push(row)
   }
   const a=liftRows(n,R),count=(1n<<BigInt(k))+3n;
   if(k<=3)ck(BigInt(truth(a))===count,"switch truth");
   check(a,count,"conditioned-switch-"+k,{coverLongSupportRow:true},adaptive,false);
   check(a,count,"conditioned-shared-"+k,{coverLongSupportRow:true},{...adaptive,coverF3ConditionedReuse:true},true);
   check(a,count,"conditioned-components-"+k,{coverLongSupportRow:true},{...adaptive,coverF3ConditionedReuse:true,coverF3ComponentTargets:true},true);
   if(k<=16)check(a,count,"conditioned-original-order-"+k,{},adaptive,false);
  }
  // Many original alternatives with recurring local projected targets.
  // Selectors retain distinct original IDs even when support coincides.
  for(const [k,s] of [[8,8],[8,16],[16,16],[16,32]]){
   const g=4*k+1,n=g+s,R=[Array.from({length:s+1},(_,h)=>g+h)];
   for(let j=0;j<4;j++)for(let i=0;i<k;i++){
    const v=[i+1,k+i+1,2*k+i+1,3*k+i+1],row=[v[j],v[(j+1)%4]];
    for(let h=0;h<s;h++){const q=((i>>(h%3))+h)%4;if(q===j||q===(j+1)%4)row.push(g+h+1)}
    R.push(row)
   }
   const a=liftRows(n,R),count=(1n<<BigInt(k))+BigInt(s);
   const base=run(a,{...cfg,...adaptive,coverLongSupportRow:true,coverF3ConditionedReuse:true},true);
   const opt=run(a,{...cfg,...adaptive,coverLongSupportRow:true,coverF3ConditionedReuse:true,coverF3ComponentTargets:true},true);
   const parallel=run(a,{...cfg,...adaptive,coverLongSupportRow:true,coverF3ConditionedReuse:true,coverF3ComponentTargets:true,coverF3ParallelPositive:true},true);
   for(const z of [base,opt,parallel])if(z.status==="WITNESS")ck(BigInt(z.count)===count,"many selector multiplicity");
   ck(parallel.status==="WITNESS","parallel count completion");
   controls.push({name:"component-many-"+k+"-"+s,count:String(count),base,opt,parallel})
  }
  check(liftRows(6,R0),0n,"conditioned-budget-refusal",{coverF3Algebraic:0},{coverF3Conditioned:1,coverF3ConditionedSlice:1});
  check(liftRows(4,[[1,2],[2,3],[3,4],[4,1]]),2n,"conditioned-budget-active",{coverF3Algebraic:0},{coverF3Conditioned:1,coverF3ConditionedSlice:1});

 }else if(search==='f3-global-discovery'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverF3Algebraic:2000000,coverF3AlgebraicWidth:3,coverF3Global:true,coverF3GlobalNegative:true,coverSnapshot:true};
  function check(a,count,name,budget=300000){
   const base=run(a,cfg,true),opt=run(a,{...cfg,coverF3MatroidDiscovery:budget},true);
   for(const z of [base,opt]){ck((z.status==="WITNESS")===(count>0n),"matroid truth "+name);if(count)ck(BigInt(z.count)===count,"matroid count "+name)}
   if(opt.globalZeroReplay)ck(!count&&opt.snapshot?.exhaustion,"matroid negative replay");
   controls.push({name,count:String(count),base,opt});
  }
  const R0=[[1,2],[1,3],[2,3],[3,4],[4,5],[5,6],[1,2,6]];
  for(let mask=0;mask<128;mask++){let a=liftRows(6,R0.filter((_,j)=>mask>>j&1));check(a,BigInt(truth(a)),"matroid-small-"+mask)}
  for(let k of [3,4,8,16])for(let gauge=0;gauge<2;gauge++){
   let R=[],n=4*k+1;for(let i=0;i<k;i++){let a=4*i+1,b=a+1,c=a+2,d=a+3;R.push([a,b],[b,c],[c,d],[d,a],[a,b,n])}
   if(gauge)R=R.reverse().map(row=>row.map(v=>n+1-v));
   check(liftRows(n,R),1n<<BigInt(k),"matroid-nested-"+k+"-"+gauge);
  }
  // Both original column order and first-row sweep separate roles
  // rather than blocks. Only the original source permutation changes.
  for(let k of [8,16,32]){
   let R=[],n=4*k+1;for(let j=0;j<5;j++)for(let i=0;i<k;i++){
    let a=i+1,b=k+i+1,c=2*k+i+1,d=3*k+i+1;
    R.push([[a,b],[b,c],[c,d],[d,a],[a,b,n]][j]);
   }
   const a=liftRows(n,R),count=1n<<BigInt(k),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3MatroidDiscovery:300000},true);
   if(base.status==="WITNESS")ck(BigInt(base.count)===count,"interleaved baseline count");
   ck(opt.status==="WITNESS"&&BigInt(opt.count)===count&&opt.f3Algebraic?.globalCompleted&&opt.f3Algebraic?.matroidDiscovery?.status==="TREE","interleaved discovered count");
   controls.push({name:"matroid-interleaved-"+k,count:String(count),base,opt});
  }
  check(liftRows(4,[[1,2],[2,3],[3,4],[4,1]]),2n,"matroid-budget-refusal",1);

 }else if(search==='f3-global'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverF3Algebraic:2000000,coverF3AlgebraicWidth:3,coverF3Global:true};
  let seed=4123;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  function check(n,R,name){
   const a=liftRows(n,R),count=truth(a);
   const opt=run(a,{...cfg,coverF3GlobalLabelAudit:true,coverF3GlobalNegative:true,coverSnapshot:true},true),
    ternary=run(a,{...cfg,coverF3GlobalTernaryLabels:true,coverF3GlobalPairJoin:true},true),
    rank=run(a,{...cfg,coverF3GlobalRankChart:true},true),
    first=run(a,{...cfg,coverFirst:true,coverF3GlobalEarlyCut:true},true);
   for(let z of [opt,ternary,rank,first])ck((z.status==="WITNESS")===(count>0),"global truth "+name);
   if(count)for(let z of [opt,ternary,rank])ck(Number(z.count)===count,"global count "+name);
   if(opt.globalZeroReplay)ck(!count&&opt.snapshot?.exhaustion&&opt.globalZeroReplay>=2&&opt.globalZeroTamper&&!opt.nodes,"global zero receipt "+name);
   controls.push({name,count,opt,ternary,rank,first})
  }
  const R0=[[1,2],[1,3],[2,3],[3,4],[4,5],[5,6],[1,2,6]];
  for(let mask=0;mask<128;mask++)check(6,R0.filter((_,j)=>mask>>j&1),"global-small-"+mask);
  for(let j=0;j<180;j++){
   let n=5+rnd(5),R=[];
   for(let i=0;i<3+rnd(10);i++){
    let m=2+rnd(Math.min(n-1,4)),s=new Set();while(s.size<m)s.add(1+rnd(n));
    R.push([...s].sort((a,b)=>a-b))
   }
   check(n,R,"global-random-"+j)
  }
  for(let nested of [false,true])for(let k of [3,4,8,16,32])for(let gauge=0;gauge<2;gauge++){
   let R=[],n=(nested?4:2)*k+1;
   for(let i=0;i<k;i++){
    if(nested){let a=4*i+1,b=a+1,c=a+2,d=a+3;R.push([a,b],[b,c],[c,d],[d,a],[a,b,n])}
    else R.push([2*i+1,2*i+2],[2*i+1,2*i+2,n])
   }
   if(gauge)R=R.reverse().map(row=>row.map(v=>n+1-v));
   const a=liftRows(n,R),expected=1n<<BigInt(k),opt=run(a,cfg,true),
    ternary=run(a,{...cfg,coverF3GlobalTernaryLabels:true,coverF3GlobalPairJoin:true},true);
   for(let z of [opt,ternary])ck(z.status==="WITNESS"&&BigInt(z.count)===expected&&z.f3Algebraic?.globalCompleted,"global structured count "+k);
   controls.push({name:"global-"+(nested?"nested-":"bridge-")+k+"-"+gauge,count:String(expected),opt,ternary})
  }
  for(let [name,tree] of [["valid",[[2,3],[4,5]]],["duplicate",[[2,2],[4,5]]],["missing",[[2,3],4]],["foreign",[[2,3],[4,6]]]]){
   const a=liftRows(4,[[1,2],[2,3],[3,4],[4,1]]),opt=run(a,{...cfg,coverF3GlobalTree:tree},true);
   ck(opt.status==="WITNESS"&&opt.count==="2","global donor tree fallback");
   ck(name==="valid"?opt.f3Algebraic.globalCompleted:!opt.f3Algebraic.globalCompleted&&opt.f3Algebraic.globalReason,"global donor tree authority");
   controls.push({name:"global-tree-"+name,count:2,opt})
  }
  for(let [name,extra] of [["work",{coverF3Algebraic:1}],["width",{coverF3AlgebraicWidth:0}]]){
   const a=liftRows(4,[[1,2],[2,3],[3,4],[4,1]]),opt=run(a,{...cfg,...extra,coverF3GlobalNegative:true},true);
   ck(opt.status==="WITNESS"&&opt.count==="2"&&!opt.f3Algebraic.globalCompleted&&!opt.globalZeroReplay,"global transactional refusal");
   controls.push({name:"global-refusal-"+name,count:2,opt})
  }
 }else if(search==='f3-recursive'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3};
  const rec={...cfg,coverF3Algebraic:2000000,coverF3AlgebraicWidth:3,coverF3Recursive:8};
  for(let k of [3,4,6,8,16,32])for(let gauge=0;gauge<2;gauge++){
   let R=[];for(let i=0;i<k;i++){R.push([2*i+1,2*i+2]);R.push([2*i+1,2*i+2,2*k+1])}
   if(gauge)R=R.reverse().map(r=>r.map(v=>2*k+2-v));
   let a=liftRows(2*k+1,R),expected=1n<<BigInt(k),base=k<=8?run(a,cfg,true):null,opt=run(a,rec,true);
   ck(opt.status==="WITNESS"&&BigInt(opt.count)===expected,"recursive original count "+k+" "+JSON.stringify(opt));
   if(base)ck(base.status==="WITNESS"&&base.count===opt.count,"recursive baseline");
   if(k<=6)ck(truth(a)===2**k,"recursive exhaustive");
   controls.push({name:"recursive-"+k+"-"+gauge,count:String(expected),base,opt})
  }
  for(let k of [3,8,16,32]){
   let R=[];for(let i=0;i<k;i++)for(let j=0;j<3;j++)R.push([1+i,1+k+(i+j)%k]);
   let a=liftRows(2*k,R),base=run(a,cfg,true),opt=run(a,rec,true);
   ck(base.status==="WITNESS"&&opt.status==="WITNESS"&&base.count==="2"&&opt.count==="2","recursive bipartite count");controls.push({name:"recursive-bipartite-"+k,count:2,base,opt})
  }
  // Genuine nested connected sections, not just disjoint-support leaves.
  // Each four-cycle has two original Boolean lifts; a single common
  // bridge column is forced zero by the duplicated constraint plus bridge.
  for(let k of [3,4,6,8,16])for(let gauge=0;gauge<2;gauge++){
   let R=[];for(let i=0;i<k;i++){let a=4*i+1,b=a+1,c=a+2,d=a+3;R.push([a,b],[b,c],[c,d],[d,a],[a,b,4*k+1])}
   if(gauge)R=R.reverse().map(r=>r.map(v=>4*k+2-v));
   let a=liftRows(4*k+1,R),expected=1n<<BigInt(k),base=k<=6?run(a,cfg,true):null,opt=run(a,rec,true),parent=run(a,{...rec,coverF3ParentChart:true},true);
   for(let z of [opt,parent])ck(z.status==="WITNESS"&&BigInt(z.count)===expected,"nested original count "+k);
   if(base)ck(base.status==="WITNESS"&&base.count===opt.count,"nested baseline");
   if(k===3)ck(truth(a)===2**k,"nested exhaustive");
   controls.push({name:"recursive-nested-"+k+"-"+gauge,count:String(expected),base,opt,parent})
  }
  const rows0=[[1,2],[1,3],[2,3],[3,4],[4,5],[5,6],[1,2,6]];
  for(let mask=0;mask<128;mask++){
   const a=liftRows(6,rows0.filter((_,j)=>mask>>j&1)),count=truth(a),opt=run(a,rec,true),first=run(a,{...rec,coverFirst:true},true),parent=run(a,{...rec,coverF3ParentChart:true},true);
   for(let z of [opt,first,parent])ck((z.status==="WITNESS")===(count>0),"recursive small status "+mask);
   if(count)ck(Number(opt.count)===count&&Number(parent.count)===count,"recursive small count "+mask);
   controls.push({name:"recursive-small-"+mask,count,opt,first,parent})
  }
 }else if(search==='f3-algebraic'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3};
  // Connected degree-two posting graphs. Rows are distinct edges of
  // a cubic bipartite graph, each column touches three rows. Both
  // halves have rank k, total rank 2k-1, so d=1 despite 3k shared rows.
  for(let k of [3,4,5,6,8,16,32])for(let gauge=0;gauge<2;gauge++){
   let R=[];for(let i=0;i<k;i++)for(let j=0;j<3;j++)R.push([1+i,1+k+(i+j)%k]);
   if(gauge)R=R.reverse().map(row=>row.map(v=>2*k+1-v));
   const a=liftRows(2*k,R),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3Algebraic:2000000,coverF3AlgebraicWidth:1},true);
   ck(base.status==="WITNESS"&&opt.status==="WITNESS"&&Number(base.count)===2&&Number(opt.count)===2,"algebraic original count");
   if(k<=8)ck(truth(a)===2,"algebraic exhaustive");
   ck(opt.f3Algebraic.best.d===1&&opt.f3Algebraic.best.shared===3*k&&opt.f3Algebraic.joined===2,"algebraic compression exercised");
   controls.push({name:"algebraic-"+k+"-"+gauge,count:2,base,opt})
  }
 }else if(search==='f3-fibre'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true,coverF3Boundary:16};
  // Left has two distinct valid seam choices. On the right, retain a
  // small inhabited block or the rank-deficient connected odd-cycle
  // block. The latter is not empty merely by row-count modulo three.
  for(let t=0;t<12;t++){
   const L=[[0,1,2],[3,4,5],[0,3,4],[1,2,5],[1,3,5],[2,4,5]];
   let T=L.slice(),m;
   if(t<6){T.push([6,7,8],[0,6,7],[0,6,8],[0,7,8]);m=9}
   else{
    // Transpose the 9-cycle and 3 triple rows into 3-uniform columns.
    for(let i=0;i<9;i++)T.push([6+i,6+(i+8)%9,15+i%3]);
    T.push([0,6,7],[0,8,9]);m=18;
   }
   let n=T.length,R=Array.from({length:m},()=>[]);
   for(let i=0;i<n;i++)for(let j of T[i])R[j].push(1+(i+t%3)%n);
   ck(new Set(R.map(r=>r.slice().sort((a,b)=>a-b).join(","))).size===m&&R.every(r=>r.length>=2),"distinct fibre rows");
   const a=liftRows(n,R);
   // 18 original bits in the negative family. The original truth
   // loop is deliberately explicit, not a field-consistency oracle.
   const count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3FibreMemo:64},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"F3 fibre truth "+t);if(count)ck(Number(z.count)===count,"F3 fibre count "+t);ck(z.snapshot,"F3 fibre snapshot")}
   controls.push({name:"F3-fibre-"+t,count,base,opt})
  }
  ck(controls.some(x=>x.opt.f3FibrePositive>0),"positive fibre reuse");
 }else if(search==='f3-rank'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  // Actual connected rank-deficient controls. Odd 9-cycle forces
  // every x=2 over F3; three degree-three rows then contradict 1.
  // Bipartite K3,3 has exactly two Boolean lifts, despite deficit.
  for(let t=0;t<16;t++){
   let n=t<8?9:6,R=[];
   if(t<8){for(let i=0;i<9;i++)R.push([i+1,(i+1)%9+1]);for(let i=0;i<3;i++)R.push([i+1,i+4,i+7])}
   else for(let i=1;i<=3;i++)for(let j=4;j<=6;j++)R.push([i,j]);
   R=R.map(r=>r.map(v=>1+(v-1+t)%n));R=R.slice(t%R.length).concat(R.slice(0,t%R.length));
   const a=liftRows(n,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3Rank:64},true),ordered=run(a,{...cfg,coverF3Rank:64,coverF3RankOrder:true},true);
   for(let z of [base,opt,ordered]){ck((z.status==="WITNESS")===(count>0),"F3 rank truth "+t);if(count)ck(Number(z.count)===count,"F3 rank count "+t);ck(z.snapshot,"F3 rank snapshot")}
   ck(opt.f3RankEligible>0&&ordered.f3RankEligible>0,"F3 rank gate exercised");
   if(t<8)ck(opt.f3RankHits===1&&ordered.f3RankHits===1&&opt.nodes===1&&ordered.nodes===1,"F3 connected root rejection");
   else ck(count===2&&opt.f3RankHits===0&&ordered.f3RankHits===0,"F3 rank deficit inhabited");
   controls.push({name:"F3-rank-"+t,count,base,opt,ordered})
  }
  // Repeat original shared seam controls with rank only as a control.
  const T=[[0,1,2],[1,2,3],[2,3,4],[3,4,0],[4,0,1],[5,6,7],[0,5,6],[0,5,7],[0,6,7]];
  for(let t=0;t<8;t++){let R=Array.from({length:8},()=>[]);for(let i=0;i<T.length;i++)for(let j of T[i])R[(j+t)%8].push(1+(i+t)%T.length);
   const a=liftRows(T.length,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3Rank:64},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"F3 rank seam truth "+t);if(count)ck(Number(z.count)===count,"F3 rank seam count "+t);ck(z.snapshot,"F3 rank seam snapshot")}
   controls.push({name:"F3-rank-seam-"+t,count,base,opt})
  }
 }else if(search==='f3-double'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  for(let t=0;t<12;t++){
   let T=[[0,2,3],[1,4,5],[0,4,5],[1,2,4],[1,3,5],[2,3,4],[6,7,8],[0,6,7],[1,6,8],[0,7,8],[1,7,8]];
   if(t>=6)T=T.filter(v=>!(v[0]===0&&v[1]===2&&v[2]===3));
   let n=T.length,m=9,R=Array.from({length:m},()=>[]);
   for(let i=0;i<n;i++)for(let j of T[i])R[(j+t)%m].push(1+(i+t)%n);
   ck(new Set(R.map(r=>r.slice().sort((a,b)=>a-b).join(","))).size===m&&R.every(r=>r.length>=2),"distinct double seam source rows");
   const a=liftRows(n,R),count=truth(a),base=run(a,{...cfg,coverF3Boundary:12},true),opt=run(a,{...cfg,coverF3Boundary:12,coverF3SeamWidth:2},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"F3 double truth "+t);if(count)ck(Number(z.count)===count,"F3 double count "+t);ck(z.snapshot,"F3 double snapshot")}
   controls.push({name:"F3-double-"+t,count,base,opt})
  }
  ck(controls.every(x=>x.opt.f3Admitted)&&controls.some(x=>x.opt.f3DoubleCuts>0)&&controls.some(x=>x.opt.f3PendingRows>0)&&controls.some(x=>x.opt.f3Rejects>0)&&controls.some(x=>x.opt.f3Joins>0),"F3 double exercise");
 }else if(search==='f3-boundary'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverSnapshot:true,coverSnapshotAudit:true};
  for(let t=0;t<16;t++){
   let T=t<8?[[0,1,2],[3,4,5],[0,3,4],[1,2,5],[1,3,5],[2,4,5],[6,7,8],[0,6,7],[0,6,8],[0,7,8]]:[[0,1,2],[1,2,3],[2,3,4],[3,4,0],[4,0,1],[5,6,7],[0,5,6],[0,5,7],[0,6,7]];
   let n=T.length,m=1+Math.max(...T.flat()),R=Array.from({length:m},()=>[]);
   for(let i=0;i<n;i++)for(let j of T[i])R[(j+t)%m].push(1+(i+t)%n);
   ck(new Set(R.map(r=>r.slice().sort((a,b)=>a-b).join(","))).size===m&&R.every(r=>r.length>=2),"distinct F3 source rows");
   const a=liftRows(n,R),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverF3Boundary:12},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"F3 boundary truth "+t);if(count)ck(Number(z.count)===count,"F3 boundary count "+t);ck(z.snapshot,"F3 snapshot")}
   controls.push({name:"F3-boundary-"+t,count,base,opt})
  }
  ck(controls.every(x=>x.opt.f3Admitted)&&controls.some(x=>x.opt.f3Cuts>0)&&controls.some(x=>x.opt.f3Rejects>0)&&controls.some(x=>x.opt.f3Joins>0),"F3 boundary exercise");
 }else if(search==='width-gate'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverCoreWidth:2,coverSnapshot:true,coverSnapshotAudit:true};
  for(let mask=0;mask<64;mask++){
   let a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverWidthGate:true},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"width gate truth "+mask);if(count)ck(Number(z.count)===count,"width gate count "+mask);ck(z.snapshot,"width snapshot")}
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps&&base.attempts===opt.attempts,"width gate trace");
   controls.push({name:"width-"+mask,count,base,opt})
  }
 }else if(search==='island'){
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverSnapshot:true,coverSnapshotAudit:true};
  for(let mask=0;mask<16;mask++){let rows=[[1,2],[3,4],[5,6],[7,8],[9,10]];
   if(mask&1)rows.push([1,2,3]);if(mask&2)rows.push([5,7]);if(mask&4)rows.push([6,8]);if(mask&8)rows.push([5,8]);
   const a=liftRows(10,rows),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverIsland:12},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"island truth "+mask);if(count)ck(Number(z.count)===count,"island count "+mask)}
   controls.push({name:"island-"+mask,count,base,opt})}
  ck(controls.some(x=>x.opt?.islandSplits>0),"island controls must split");
 }else if(search==='cell-order'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3,coverCellCompose:true,coverSnapshot:true,coverSnapshotAudit:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),runs=[];
   for(let order of ["force","slack","pressure"]){
    const z=run(a,{...cfg,coverCellOrder:order},true);
    ck((z.status==="WITNESS")===(count>0),"cell-order truth "+mask);if(count)ck(Number(z.count)===count,"cell-order count "+mask);ck(z.snapshot&&z.snapshot.tamper>=1,"cell-order snapshot");runs.push({order,...z})
   }controls.push({name:"order-"+mask,count,runs})
  }
 }else if(search==='cell'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:3};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverCellCompose:true,coverSnapshot:true,coverSnapshotAudit:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"cell trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"cell truth "+mask);if(count)ck(Number(z.count)===count,"cell count "+mask)}
   ck(opt.snapshot&&opt.snapshot.tamper>=1,"cell snapshot replay");controls.push({name:"cell-"+mask,count,base,opt})
  }
 }else if(search==='adjacency'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverPackedAdjacency:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"adjacency trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"adjacency truth "+mask);if(count)ck(Number(z.count)===count,"adjacency count "+mask)}
   controls.push({name:"adjacency-"+mask,count,base,opt})
  }
 }else if(search==='recycle'||search==='frontier'||search==='diagnostic'){
  const B=new K.Work(80000000),cores=[],ix=K.supportCoreIndex(8,cores,B,"rare",4,true,true,3);
  let seed=138369,checks=0,free=[],serial=0,stamp=new Map(),reuse=0;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  function add(c){let reused=free.length>0,i=reused?free.pop():cores.length;cores[i]=c;let r=ix.insert(i);if(r.accepted){stamp.set(i,++serial);for(let j of r.retired){stamp.delete(j);cores[j]=undefined;free.push(j)}}else{cores[i]=undefined;free.push(i)}if(reused)reuse++;ck(cores.length<=4&&ix.frontier().length<=3,"bounded slots")}
  // explicit old slot reused before a negative parent token is consumed
  add(3n);add(12n);add(48n);let p=ix.probe(1n);add(192n);add(5n);ck(ix.probe(5n,p.token,4n).hit===ix.find(5n),"recycled journal");
  for(let t=0;t<2048;t++){
   let mask=BigInt(rnd(256)),bit=1n<<BigInt(rnd(8));mask&=~bit;let p=ix.probe(mask);
   if(t%4===0)for(let j=0;j<t%7+1;j++)add(BigInt(1+rnd(255)));
   let key=mask|bit,hit=ix.probe(key,p.token,bit).hit,full=ix.find(key);
   ck(hit===full,"recycle exact hit");let candidates=ix.frontier().filter(i=>(cores[i]&key)===cores[i]);
   ck((full===null)===(candidates.length===0)&& (full===null||candidates.includes(full)),"recycle membership");checks++
  }
  ck(ix.stats.coreEvictions>0&&reuse>0,"recycling exercised");
  // Test refusal on every precharge boundary for a full frontier.
  let refused=0,committed=0,queryChecks=0;
  for(let budget=0;budget<240;budget++){
   const W=new K.Work(100000),cs=[3n,12n,48n,192n],j=K.supportCoreIndex(8,cs,W,"rare",4,true,true,3);
   j.insert(0);j.insert(1);j.insert(2);const tok=j.probe(128n).token,old=j.frontier().join(","),oldStats=JSON.stringify(j.stats);
   W.left=budget;
   try{const z=j.insert(3);ck(z.accepted,"frontier victim");committed++}
   catch(e){if(!(e instanceof K.Refusal))throw e;refused++;ck(j.frontier().join(",")===old&&JSON.stringify(j.stats)===oldStats,"refused publication changed frontier")}
   W.left=100000; // independent test harness resumes only for comparison
   for(let i=0;i<7;i++){let bit=1n<<BigInt(i),q=128n|bit;ck(j.probe(q,tok,bit).hit===j.find(q),"refusal token");queryChecks++}
  }
  ck(refused>0&&committed>0,"refusal sweep");
  controls.push({name:"bounded-index",checks,reuse,stats:ix.stats,refused,committed,queryChecks});
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverMemo:1};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverRecycle:true},true);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"recycle truth "+mask);if(count)ck(Number(z.count)===count,"recycle count "+mask)}
   ck(opt.slotPeak<=2,"receiver slot cap");controls.push({name:"recycle-"+mask,count,base,opt})
  }
 }else if(search==='grouped'){
  const B=new K.Work(80000000),cores=[],ix=K.supportCoreIndex(12,cores,B,"rare",8,true,true),ref=K.supportCoreIndex(12,cores,B,"rare",8,true,false);
  let seed=137693,queries=0,extensions=0;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  for(let t=0;t<2048;t++){
   let mask=BigInt(rnd(4096)),bit=1n<<BigInt(rnd(12));mask&=~bit;
   let a=ix.probe(mask),b=ref.probe(mask);ck(a.hit===b.hit&&a.hit===ix.find(mask),"group parent");
   if(a.hit===null){for(let j=0;j<t%5;j++){cores.push(BigInt(1+rnd(4095)));ix.insert(cores.length-1);ref.insert(cores.length-1)}extensions++}
   ck(ix.probe(mask|bit,a.token,bit).hit===ref.probe(mask|bit,b.token,bit).hit&&ix.find(mask|bit)===ref.find(mask|bit),"group child");queries++;
   if(t%7===0){cores.push(BigInt(1+rnd(4095)));ix.insert(cores.length-1);ref.insert(cores.length-1)}
  }
  controls.push({name:"group-index",queries,extensions,stats:ix.stats});
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverGroupedCore:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"group trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"group truth "+mask);if(count)ck(Number(z.count)===count,"group count "+mask)}
   controls.push({name:"group-"+mask,count,base,opt})
  }
 }else if(search==='packed'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverPackedDegrees:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"packed trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"packed truth "+mask);if(count)ck(Number(z.count)===count,"packed count "+mask)}
   controls.push({name:"packed-"+mask,count,base,opt})
  }
 }else if(search==='sparse'){
  let seed=137391,cores=[],B=new K.Work(80000000),ix=K.supportCoreIndex(385,cores,B,"rare",8,true),ref=K.supportCoreIndex(385,cores,B,"rare",8,false),queries=0;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  const word=()=>{let x=0n;for(let i=0;i<12;i++)x|=1n<<BigInt(rnd(385));return x};
  for(let t=0;t<1024;t++){
   // Include high-bit and word-boundary coordinates, and dense selections.
   let mask=word()|word()|word(),bit=1n<<BigInt(rnd(385));mask&=~bit;
   let a=ix.probe(mask),b=ref.probe(mask);ck(a.hit===b.hit&&a.hit===ix.find(mask),"sparse parent");
   if(t%2===0){let c=word()&word();if(!c)c=1n<<BigInt(rnd(385));cores.push(c);ix.insert(cores.length-1);ref.insert(cores.length-1)}
   ck(ix.probe(mask|bit,a.token,bit).hit===ref.probe(mask|bit,b.token,bit).hit&&ix.find(mask|bit)===ref.find(mask|bit),"sparse child");queries++;
  }
  for(let k of [31,32,63,64,127,128,383,384]){const cc=[1n<<BigInt(k)],j=K.supportCoreIndex(385,cc,B,"rare",8,true);j.insert(0);ck(j.find(cc[0])===0&&j.find(0n)===null,"word boundary")}
  controls.push({name:"sparse-index",queries,stats:ix.stats,reference:ref.stats});
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]],cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverSparseCore:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"sparse trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"sparse truth "+mask);if(count)ck(Number(z.count)===count,"sparse count "+mask)}
   controls.push({name:"sparse-"+mask,count,base,opt})
  }
 }else if(search==='publication'){
  let seed=137369,queries=0,stale=0,cores=[],B=new K.Work(80000000),ix=K.supportCoreIndex(12,cores,B,"rare",8);
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  for(let t=0;t<2048;t++){
   let mask=BigInt(rnd(4096)),bit=1n<<BigInt(rnd(12));mask&=~bit;
   const p=ix.probe(mask);ck(p.hit===ix.find(mask),"parent probe");
   if(p.hit===null){for(let j=0;j<t%5;j++){cores.push(BigInt(1+rnd(4095)));ix.insert(cores.length-1);stale++}
    ck(ix.probe(mask|bit,p.token,bit).hit===ix.find(mask|bit),"publication delta probe");queries++}
   if(t%7===0){cores.push(BigInt(1+rnd(4095)));ix.insert(cores.length-1)}
  }
  // Explicit retirement, equal-pivot precedence, journal overflow, empty
  // core and foreign token. All compare exact ID, not just hit existence.
  const cc=[14n,13n,4n,8n,16n,0n],jj=K.supportCoreIndex(8,cc,B,"rare",2);
  jj.insert(0);let p=jj.probe(3n);jj.insert(1);ck(jj.probe(15n,p.token,12n).hit===jj.find(15n),"invalid extension fallback");
  let t=jj.probe(1n);jj.insert(2);jj.insert(3);jj.insert(4);ck(jj.probe(5n,t.token,4n).hit===jj.find(5n),"overflow");
  let u=jj.probe(1n);jj.insert(5);ck(jj.probe(3n,u.token,2n).hit===5,"empty publication");ck(jj.probe(3n,{},2n).hit===5,"foreign token");
  controls.push({name:"publication-index",queries,stale,stats:ix.stats,explicit:jj.stats});
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]];
  const cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true};
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),base=run(a,cfg,true),opt=run(a,{...cfg,coverPublicationWindow:64,coverDeferredProof:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"same publication trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"publication truth "+mask);if(count)ck(Number(z.count)===count,"publication count "+mask)}
   controls.push({name:"publication-"+mask,count,base,opt})
  }
 }else if(search==='delta'){
  let seed=136369,queries=0,stale=0,cores=[],B=new K.Work(80000000),ix=K.supportCoreIndex(8,cores,B,"rare");
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  for(let t=0;t<512;t++){
   let mask=BigInt(rnd(256)),bit=1n<<BigInt(rnd(8));mask&=~bit;
   const p=ix.probe(mask);ck(p.hit===ix.find(mask),"parent probe");
   if(p.hit===null){if(t%4===0){cores.push(BigInt(1+rnd(255)));ix.insert(cores.length-1);stale++}
    ck(ix.probe(mask|bit,p.token,bit).hit===ix.find(mask|bit),"delta probe");queries++}
   if(t%7===0){cores.push(BigInt(1+rnd(255)));ix.insert(cores.length-1)}
  }
  const ix2=K.supportCoreIndex(8,[0n],B,"rare"),p=ix2.probe(0n);ix2.insert(0);ck(ix2.probe(1n,p.token,1n).hit===0,"empty core invalidates token");
  controls.push({name:"posting-generation",queries,stale,stats:ix.stats});
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]];
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true};
   const base=run(a,cfg,true),opt=run(a,{...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true},true);
   ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"same delta trace "+mask);
   for(let z of [base,opt]){ck((z.status==="WITNESS")===(count>0),"delta truth "+mask);if(count)ck(Number(z.count)===count,"delta count "+mask)}
   controls.push({name:"delta-"+mask,count,base,opt})
  }
 }else if(search==='scalar'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]];
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),cfg={cover:true,coverCore:true,coverMinCore:true,coverTie:true,coverReplay:true,coverAudit:true};
   const base=run(a,cfg,true),scalar=run(a,{...cfg,coverScalarScore:true},true);
   ck(base.nodes===scalar.nodes&&base.branches===scalar.branches&&base.coreHits===scalar.coreHits&&base.backjumps===scalar.backjumps,'same score trace '+mask);
   for(let z of [base,scalar]){ck((z.status==='WITNESS')===(count>0),'scalar truth '+mask);if(count)ck(Number(z.count)===count,'scalar count '+mask)}
   controls.push({name:'scalar-'+mask,count,base,scalar})
  }
 }else if(search==='local'){
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]];
  const cases=Array.from({length:64},(_,mask)=>[String(mask),liftRows(4,R.filter((_,j)=>mask>>j&1))]);
  cases.push(['F3-closed',liftRows(4,[[1,2,3],[1,2,4],[1,3,4],[2,3,4]])]);
  cases.push(['F2-closed',liftRows(3,[[1,2],[2,3],[3,1]])]);
  for(let [name,a] of cases){const count=truth(a),cfg={cover:true,coverCore:true,coverMinCore:true,coverReplay:true,coverAudit:true};
   const base=run(a,cfg,true),f2=run(a,{...cfg,coverLocalMod:2},true),both=run(a,{...cfg,coverLocalMod:true},true);
   for(let z of [base,f2,both]){ck((z.status==='WITNESS')===(count>0),'local truth '+name);if(count)ck(Number(z.count)===count,'local count '+name)}
   if(name==='F3-closed')ck(both.localF3>0&&f2.localF2===0,'local F3');if(name==='F2-closed')ck(f2.localF2>0,'local F2');
   controls.push({name,count,base,f2,both})
  }
 }else if(search){
  // Count and proof-replay controls: positive exact-one rows with
  // overlaps, infeasible cases, and unused coordinates.
  const R=[[1,2],[1,3],[2,3],[1,2,3],[2,4],[3,4]];
  for(let mask=0;mask<64;mask++){
   const a=liftRows(4,R.filter((_,j)=>mask>>j&1)),count=truth(a),cfg={cover:true,coverCore:true,coverMinCore:true,coverReplay:true,coverAudit:true};
   const plain=run(a,cfg,true),trail=run(a,{...cfg,coverTrail:true},true),least=run(a,{...cfg,coverTrail:true,coverValue:"least"},true);
   for(let z of [plain,trail,least]){ck((z.status==="WITNESS")===(count>0),"trail truth "+mask);if(count)ck(Number(z.count)===count,"trail count "+mask)}
   ck(plain.nodes===trail.nodes,"same trail branch trace "+mask);controls.push({name:"trail-"+mask,count,plain,trail,least})
  }
 }
 if(dense){
  let seed=1342026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
  for(let k of [40,48,64])for(let t=0;t<2;t++){
   let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};
   for(let i=0;i<k;i++)add([i,k+i,2*k+i]);while(T.length<6*k)add([rnd(k),k+rnd(k),2*k+rnd(k)]);
   let plant=T.slice(0,k).map(c=>c.join(","));for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}
   const C=Array.from({length:3*k},()=>[]);for(let j=0;j<T.length;j++)for(let v of T[j])C[v].push(j+1);
   let a=liftRows(T.length,C),x=1n;for(let i=0;i<T.length;i++)if(plant.includes(T[i].join(",")))x|=1n<<BigInt(i+1);ck(K.valid(a.F,x),"heldout plant");
   if(search){
    const cfg={cover:true,coverCore:true,coverMinCore:true,coverFirst:true,coverTie:true,coverMemo:2048,coverCoreWidth:8};
    if(search==='snapshot'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:32};
     if(k===40){const base=run(a,old),opt=run(a,{...old,coverSnapshot:true,coverSnapshotAudit:true});rows.push({k,t,n:a.n,base,opt})}
    }else if(search==='adjacency'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true};
     const base=run(a,old),opt=run(a,{...old,coverPackedAdjacency:true});
     if(base.status==='WITNESS'&&opt.status==='WITNESS')ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,'same adjacency trace');
     rows.push({k,t,n:a.n,base,opt})
    }else if(search==='f3-odd'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
      const base=run(a,old),runs=[];for(let period of [1,4,8])runs.push({period,...run(a,{...old,coverF3Odd:period})});rows.push({k,t,base,runs})
     }
    }else if(search==='f3-trit'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true,coverF3Rank:96,coverF3RankOrder:true};
      const base=run(a,old),opt=run(a,{...old,coverF3Trit:true});rows.push({k,t,base,opt})
     }
    }else if(search==='hall-core'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
      const base=run(a,old),runs=[];for(let period of [4,16,32])runs.push({period,...run(a,{...old,coverHallCore:period})});rows.push({k,t,base,runs})
     }
    }else if(search==='packed-trail'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
     const base=run(a,old),opt=run(a,{...old,coverPackedTrail:true});
     if(base.status==="WITNESS"&&opt.status==="WITNESS")ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"dense packed trail trace");
     rows.push({k,t,base,opt})
    }else if(search==='suffix'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
     if(k===64&&t===0){let base=run(a,old),runs=[];for(let [memo,period] of [[512,1],[4096,1],[4096,4]])runs.push({memo,period,...run(a,{...old,coverSuffixMemo:memo,coverSuffixPeriod:period})});rows.push({k,t,base,runs})}
     else if(k===48&&t===0){let base=run(a,old),opt=run(a,{...old,coverSuffixMemo:4096});rows.push({k,t,base,opt})}
    }else if(search==='f3-global'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
      const base=run(a,old),opt=run(a,{...old,coverF3Algebraic:1000000,coverF3AlgebraicWidth:3,coverF3Global:true}),early=run(a,{...old,coverF3Algebraic:1000000,coverF3AlgebraicWidth:3,coverF3Global:true,coverF3GlobalEarlyCut:true});rows.push({k,t,base,opt,early})
     }
    }else if(search==='f3-recursive'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
      const base=run(a,old),opt=run(a,{...old,coverF3Algebraic:1000000,coverF3AlgebraicWidth:3,coverF3Recursive:8});rows.push({k,t,base,opt})
     }
    }else if(search==='f3-algebraic'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
     const base=run(a,old),opt=run(a,{...old,coverF3Algebraic:1000000,coverF3AlgebraicWidth:3});rows.push({k,t,base,opt})
    }else if(search==='f3-fibre'){
     // No dense rerun: neither one- nor two-row seam was discovered
     // on the matched dense cohort; memo is invoked only after a cut.
    }else if(search==='f3-rank'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
      const base=run(a,old),runs=[];for(let [rankCap,order] of [[24,false],[48,false],[96,false],[96,true]])runs.push({rankCap,order,...run(a,{...old,coverF3Rank:rankCap,coverF3RankOrder:order})});rows.push({k,t,base,runs})
     }
    }else if(search==='f3-double'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
      const base=run(a,old),opt=run(a,{...old,coverF3Boundary:12,coverF3SeamWidth:2});rows.push({k,t,base,opt})
     }
    }else if(search==='f3-boundary'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true,coverWidthGate:true};
     const base=run(a,old),opt=run(a,{...old,coverF3Boundary:12});rows.push({k,t,base,opt})
    }else if(search==='width-gate'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true};
     const base=run(a,old),opt=run(a,{...old,coverWidthGate:true});
     if(base.status==="WITNESS"&&opt.status==="WITNESS")ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps&&base.attempts===opt.attempts,"dense width gate trace");
     rows.push({k,t,base,opt})
    }else if(search==='island'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true};
     const base=run(a,old),opt=run(a,{...old,coverIsland:12});rows.push({k,t,base,opt})
    }else if(search==='cell-order'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3,coverCellCompose:true};
      const base=run(a,old),runs=[];for(let order of ["force","slack","pressure"])runs.push({order,...run(a,{...old,coverCellOrder:order})});rows.push({k,t,base,runs})
     }
    }else if(search==='cell'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true,coverRecycle:true,coverMemo:64,coverCoreWidth:3};
     const base=run(a,old),opt=run(a,{...old,coverCellCompose:true}),reopen=k===40?run(a,{...old,coverCellCompose:true,coverSnapshot:true,coverSnapshotAudit:true}):null;
     if(reopen)ck(reopen.status==="WITNESS"&&reopen.snapshot?.tamper>=2,"dense cell snapshot");
     if(base.status==='WITNESS'&&opt.status==='WITNESS')ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,"same cell trace");
     rows.push({k,t,base,opt,reopen})
    }else if(search==='frontier'||search==='diagnostic'){
     if(k===64&&t===0){
      const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverReplay:true};
      if(search==='diagnostic'){rows.push({k,t,opt:run(a,{...old,coverMemo:64,coverCoreWidth:3,coverRecycle:true})})}
      else{const base=run(a,old),runs=[];for(let [activeCap,width] of [[64,3],[256,3],[1024,3],[256,4],[512,5],[2048,8]])runs.push({activeCap,width,...run(a,{...old,coverMemo:activeCap,coverCoreWidth:width,coverRecycle:true})});rows.push({k,t,base,runs})}
     }
    }else if(search==='recycle'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverReplay:true};
     const base=run(a,old),opt=run(a,{...old,coverRecycle:true});
     rows.push({k,t,n:a.n,base,opt})
    }else if(search==='grouped'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true};
     const base=run(a,old),opt=run(a,{...old,coverGroupedCore:true});
     if(base.status==='WITNESS'&&opt.status==='WITNESS')ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,'same grouped trace');
     rows.push({k,t,n:a.n,base,opt})
    }else if(search==='packed'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true};
     const base=run(a,old),opt=run(a,{...old,coverPackedDegrees:true});
     if(base.status==='WITNESS'&&opt.status==='WITNESS')ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,'same packed trace');
     rows.push({k,t,n:a.n,base,opt})
    }else if(search==='sparse'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true};
     const base=run(a,old),opt=run(a,{...old,coverSparseCore:true});
     if(base.status==='WITNESS'&&opt.status==='WITNESS')ck(base.nodes===opt.nodes&&base.branches===opt.branches&&base.coreHits===opt.coreHits&&base.backjumps===opt.backjumps,'same sparse trace');
     rows.push({k,t,n:a.n,base,opt})
    }else if(search==='publication'){
     const old={...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true};const base=run(a,old),pub=run(a,{...old,coverPublicationWindow:64}),opt=run(a,{...old,coverPublicationWindow:64,coverDeferredProof:true});for(let z of [pub,opt])if(base.status==='WITNESS'&&z.status==='WITNESS')ck(base.nodes===z.nodes&&base.branches===z.branches&&base.coreHits===z.coreHits&&base.backjumps===z.backjumps,'same dense publication trace');rows.push({k,t,n:a.n,base,pub,opt})
    }else if(search==='delta'){
     const base=run(a,cfg),owned=run(a,{...cfg,coverScalarScore:true,coverOwnedForces:true}),opt=run(a,{...cfg,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true});
     for(let z of [owned,opt])if(base.status==="WITNESS"&&z.status==="WITNESS")ck(base.nodes===z.nodes&&base.branches===z.branches&&base.coreHits===z.coreHits&&base.backjumps===z.backjumps,"same dense delta trace");
     rows.push({k,t,n:a.n,base,owned,opt})
    }else if(search==='scalar'){
     const base=run(a,cfg),scalar=run(a,{...cfg,coverScalarScore:true});
     if(base.status==='WITNESS'&&scalar.status==='WITNESS')ck(base.nodes===scalar.nodes&&base.branches===scalar.branches&&base.coreHits===scalar.coreHits&&base.backjumps===scalar.backjumps,'same dense trace');
     rows.push({k,t,n:a.n,base,scalar})
    }else if(search==='local'){
     const base=run(a,cfg),f2=run(a,{...cfg,coverLocalMod:2}),both=run(a,{...cfg,coverLocalMod:true});rows.push({k,t,n:a.n,base,f2,both})
    }else{const base=run(a,cfg),trail=run(a,{...cfg,coverTrail:true}),least=run(a,{...cfg,coverTrail:true,coverValue:"least"});rows.push({k,t,n:a.n,base,trail,least})}
   }else{
    let base=run(a),both=run(a,{cutModular:true});if(base.status==="WITNESS"&&both.status==="WITNESS")ck(base.count===both.count,"heldout count");
    rows.push({k,t,n:a.n,base,both})
   }
  }
 }
 return {cap,controls,rows}
}

module.exports={separatorFabric,cutModularCampaign,hyperTrade,fixture,campaign,jointCampaign,intervalCampaign,binaryFabricCampaign,binaryFabricOverlapCampaign,separatorCampaign,quotientCampaign};
if(require.main===module){const K=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(process.argv.includes('--cover-f3-odd')?cutModularCampaign(K,true,'f3-odd'):process.argv.includes('--cover-f3-trit')?cutModularCampaign(K,true,'f3-trit'):process.argv.includes('--cover-hall-core')?cutModularCampaign(K,true,'hall-core'):process.argv.includes('--cover-packed-trail')?cutModularCampaign(K,true,'packed-trail'):process.argv.includes('--cover-suffix')?cutModularCampaign(K,true,'suffix'):process.argv.includes('--cover-f3-global-conditioned')?cutModularCampaign(K,false,'f3-global-conditioned',4000000):process.argv.includes('--cover-f3-global-discovery')?cutModularCampaign(K,false,'f3-global-discovery'):process.argv.includes('--cover-f3-global')?cutModularCampaign(K,true,'f3-global'):process.argv.includes('--cover-f3-global-controls')?cutModularCampaign(K,false,'f3-global'):process.argv.includes('--cover-f3-recursive')?cutModularCampaign(K,true,'f3-recursive'):process.argv.includes('--cover-f3-algebraic')?cutModularCampaign(K,true,'f3-algebraic'):process.argv.includes('--cover-f3-fibre')?cutModularCampaign(K,false,'f3-fibre'):process.argv.includes('--cover-f3-rank')?cutModularCampaign(K,true,'f3-rank'):process.argv.includes('--cover-f3-double')?cutModularCampaign(K,true,'f3-double'):process.argv.includes('--cover-f3-boundary')?cutModularCampaign(K,true,'f3-boundary'):process.argv.includes('--cover-width-gate')?cutModularCampaign(K,true,'width-gate'):process.argv.includes('--cover-island')?cutModularCampaign(K,true,'island'):process.argv.includes('--cover-cell-order')?cutModularCampaign(K,true,'cell-order'):process.argv.includes('--cover-cell-compose')?cutModularCampaign(K,true,'cell'):process.argv.includes('--cover-frontier-diagnostic')?cutModularCampaign(K,true,'diagnostic',160000000):process.argv.includes('--cover-frontier')?cutModularCampaign(K,true,'frontier'):process.argv.includes('--cover-proof-snapshot')?cutModularCampaign(K,true,'snapshot'):process.argv.includes('--cover-packed-adjacency')?cutModularCampaign(K,true,'adjacency'):process.argv.includes('--cover-recycle')?cutModularCampaign(K,true,'recycle'):process.argv.includes('--cover-grouped-core')?cutModularCampaign(K,true,'grouped'):process.argv.includes('--cover-packed-degrees')?cutModularCampaign(K,true,'packed'):process.argv.includes('--cover-sparse-core')?cutModularCampaign(K,true,'sparse'):process.argv.includes('--cover-publication')?cutModularCampaign(K,true,'publication'):process.argv.includes('--cover-delta-core')?cutModularCampaign(K,true,'delta'):process.argv.includes('--cover-scalar-score')?cutModularCampaign(K,true,'scalar'):process.argv.includes('--cover-local-mod')?cutModularCampaign(K,true,'local'):process.argv.includes('--cover-trail')?cutModularCampaign(K,true,true):process.argv.includes('--cut-modular')?cutModularCampaign(K):process.argv.includes('--cover-obstruction')?quotientCampaign(K,true,true,true):process.argv.includes('--quotient-parity')?quotientCampaign(K,true,true):process.argv.includes('--quotient-incremental')?quotientCampaign(K,true):process.argv.includes('--quotient-fabric')?quotientCampaign(K):process.argv.includes('--separator-lift')?separatorCampaign(K,true):process.argv.includes('--separator-fabric')?separatorCampaign(K):process.argv.includes('--binary-fabric-hybrid')?binaryFabricOverlapCampaign(K,true):process.argv.includes('--binary-fabric-overlap')?binaryFabricOverlapCampaign(K):process.argv.includes('--binary-fabric')?binaryFabricCampaign(K):process.argv.includes('--interval')?intervalCampaign(K):process.argv.includes('--joint')||process.argv.includes('--indexed')?jointCampaign(K,process.argv.includes('--indexed')):campaign(K,require('./check_pnp_conservation_fibre_walk_20261208.js'),require('./check_pnp_signed_one_conservation_20261208.js'),require('./check_pnp_overlapping_matching_exchange_20261208.js')),null,2))}
