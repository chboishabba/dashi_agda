
"use strict";
// Independent original tripartite oracle and X3C oracle. No CI required.
const {solve,rail}=require("./check_pnp_collective_activation_boundary_20261213.js");

function jointWindowCampaign(){
 const {normalHallWindow}=require("./check_pnp_collective_activation_boundary_20261213.js");
 let seed=739369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={cases:0,assignments:0,dead:0,forced:0,work:0,short:0};
 for(let t=0;t<5000;t++){
  let n=1+rnd(10),rows=Array.from({length:1+rnd(2)},()=>({base:rnd(3),d:new Map(Array.from({length:n},(_,i)=>[i,rnd(5)-2]))})),cut={cap:rnd(n*2+1),terms:Array.from({length:n},(_,i)=>[2*i+rnd(2),1+rnd(4)]).filter(()=>rnd(4)>0)},bits=Array.from({length:n},()=>rnd(5)<1?rnd(2):-1);
  let work=0,z=normalHallWindow(rows,cut,bits,(v=1)=>work+=v),floor=Infinity,mins=Array.from({length:n},()=>[Infinity,Infinity]),good=[];
  for(let a=0;a<2**n;a++){let x=Array.from({length:n},(_,i)=>a>>i&1);if(x.some((b,i)=>bits[i]>=0&&bits[i]!==b))continue;S.assignments++;if(!rows.every(R=>(R.base-1+[...R.d].reduce((s,[i,c])=>s+c*x[i],0))%3===0))continue;let cost=cut.terms.reduce((s,[l,w])=>s+(x[l>>1]===(l&1)?w:0),0);floor=Math.min(floor,cost);for(let i=0;i<n;i++)mins[i][x[i]]=Math.min(mins[i][x[i]],cost);if(cost<=cut.cap)good.push(x)}
  if(z.floor!==floor||z.dead!==(floor>cut.cap))throw Error("joint floor");
  for(const [i,a,b] of z.profiles)if(a!==mins[i][0]||b!==mins[i][1])throw Error("joint profile");
  for(const [i,b] of z.forced)if(!good.every(x=>x[i]===b))throw Error("joint force");
  if(!z.dead){let support=new Set(cut.terms.map(([l])=>l>>1));for(const R of rows)for(const [i,v] of R.d)if(v%3)support.add(i);for(const i of support)if(bits[i]<0)for(let b=0;b<2;b++)if((mins[i][1-b]>cut.cap)!==z.forced.some(([j,c])=>j===i&&c===b))throw Error("joint complete local polarity")}
  if(t%10===0){let w=0,stop=Symbol(),hit=false;try{normalHallWindow(rows,cut,bits,(v=1)=>{if(w+v>work-1)throw stop;w+=v})}catch(e){if(e!==stop)throw e;hit=true}if(!hit)throw Error("joint short");S.short++}
  S.cases++;S.dead+=z.dead;S.forced+=z.forced.length;S.work+=work;
 }
 let rows=[{base:0,d:new Map([[0,1],[1,1]])},{base:0,d:new Map([[1,1],[2,1]])}],cut={cap:1,terms:[[1,1],[5,1]]},bits=[-1,-1,-1],z=normalHallWindow(rows,cut,bits,()=>{});
 if(JSON.stringify(z.forced)!==JSON.stringify([[0,0],[1,1],[2,0]]))throw Error("joint-only example");return S
}


function carryCampaign(){
 const {carryNormal}=require("./check_pnp_collective_activation_boundary_20261213.js");
 let seed=384369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={cases:0,rows:0,dead:0,assignments:0,certified:0};
 for(let t=0;t<2000;t++){let n=1+rnd(8),nr=2+rnd(5),rows=[];for(let j=0;j<nr;j++)rows.push({base:rnd(5)-2,d:new Map(Array.from({length:n},(_,i)=>[i,rnd(7)-3]))});
  if(t%2===0)for(let i=0;i<n;i++){let sum=rows.reduce((s,R)=>s+R.d.get(i),0);rows[nr-1].d.set(i,rows[nr-1].d.get(i)-((sum%3+3)%3))}
  let z=carryNormal(rows,()=>{});S.cases++;S.rows+=!!z.row;S.dead+=z.dead;
  for(let a=0;a<2**n;a++){S.assignments++;if(!rows.every(R=>R.base+[...R.d].reduce((s,[i,v])=>s+v*(a>>i&1),0)===1))continue;S.certified++;if(z.dead)throw Error("false carry dead");if(z.row&&z.row.base+[...z.row.d].reduce((s,[i,v])=>s+v*(a>>i&1),0)!==1)throw Error("carry not exact")}
 }return S
}


function transportCampaign(){
 const {blockerTransport}=require("./check_pnp_collective_activation_boundary_20261213.js");
 let seed=36985,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let S={sources:0,assignments:0,inhabited:0,certs:0,nonforced:0,repairs:0,refused:0,patterns:0,work:0,short:0};
 for(let t=0;t<1800;t++){
  let n=3+rnd(7),m=2+rnd(10),C=[];for(let i=0;i<m;i++){let s=new Set;while(s.size<1+rnd(Math.min(3,n)))s.add(rnd(n));if(!s.size)s.add(rnd(n));C.push([...s])}
  let H=[];for(let x=0;x<2**m;x++){let c=Array(n).fill(0);for(let i=0;i<m;i++)if(x>>i&1)for(const r of C[i])c[r]++;if(c.every(v=>v===1))H.push(x);S.assignments++}
  let i=rnd(m),w=0,z=blockerTransport(n,C,i,(v=1)=>w+=v);S.sources++;S.inhabited+=!!H.length;S.work+=w;S.patterns+=z.patterns??0;
  if(t%6===0){let u=0,stop=Symbol(),hit=false;try{blockerTransport(n,C,i,(v=1)=>{if(u+v>w-1)throw stop;u+=v})}catch(e){if(e!==stop)throw e;hit=true}if(!hit)throw Error("transport cap");S.short++}
  if(z.status!=="PRODUCTIVE"){S.refused++;continue}
  S.certs++;if(H.some(x=>!(x>>i&1)))S.nonforced++;
  for(const x of H){let goal=new Set(C[i]),B=[];for(let j=0;j<m;j++)if(x>>j&1&&C[j].some(r=>goal.has(r)))B.push(j);let R=z.rules.get(B.join(","));if(!R)throw Error("missing local trace");let y=x;for(let j of B)y&=~(1<<j);for(let j of R)y|=1<<j;if(!(y>>i&1)||!H.includes(y))throw Error("transport lost witness");S.repairs++}
 }return S
}


function regionalProfileCampaign(){
 const L=require("./check_pnp_ndim_boundary_fabric_20261210.js");
 let seed=6935,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let S={sources:0,assignments:0,productive:0,nonforced:0,profiles:0,repairs:0,short:0,work:0};
 for(let t=0;t<1600;t++){
  let n=1+rnd(8),m=1+rnd(11),C=Array.from({length:m},()=>BigInt(1+rnd((1<<n)-1))),all=(1n<<BigInt(n))-1n;if(C.reduce((s,c)=>s|c,0n)!==all)continue;
  let B=BigInt(rnd(1<<n)),target=rnd(m),P=new Map(),Q=new Map(),H=[];
  for(let x=0;x<2**m;x++){S.assignments++;let seen=0n,ok=true;for(let i=0;i<m;i++)if(x>>i&1){if(seen&C[i]){ok=false;break}seen|=C[i]}if(!ok||(seen&~B)!==(all&~B))continue;let b=String(seen&B);P.set(b,1);if(x>>target&1)Q.set(b,1);H.push([x,b])}
  let z=L.liveFold(n,C,1e7,{profile:{boundary:B,target},maxStates:65536,order:"natural"});if(z.status!=="PROFILE")throw Error("profile");
  let A=new Map(z.parent),D=new Map(z.child);if(A.size!==P.size||D.size!==Q.size||[...P].some(([k])=>!A.has(k))||[...Q].some(([k])=>!D.has(k)))throw Error("image");
  for(const [b,w] of [...A,...D])if(!H.some(([x,k])=>k===b&&BigInt(x)===BigInt(w)))throw Error("regional trace");
  let productive=P.size===Q.size;if(productive!==z.productive)throw Error("productivity");
  if(productive){S.productive++;if(H.some(([x])=>!(x>>target&1)))S.nonforced++;for(let [x,b] of H){if(!D.has(b))throw Error("reopen");S.repairs++}}
  S.sources++;S.profiles+=P.size;S.work+=z.work;
  if(t%5===0){let r=L.liveFold(n,C,z.work-1,{profile:{boundary:B,target},maxStates:65536,order:"natural"});if(r.status!=="UNKNOWN")throw Error("short");S.short++}
 }
 // Genuine exterior interface with both payments possible.
 let C=[3n,9n,6n,12n,19n,25n],z=L.liveFold(5,C,100000,{profile:{boundary:16n,target:2}});
 // Both boundary signatures can be supplied with target 2 only if
 // the two straight alternatives at the other owner differ by row 4.
 if(!z.productive||z.parent.length!==2||z.child.length!==2)throw Error("open seam");
 return S
}


function contextualProfileCampaign(){
 const {exteriorRefutes}=require("./check_pnp_collective_activation_boundary_20261213.js");
 let seed=593669,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,assignments:0,inhabited:0,plain:0,guarded:0,guardedInhabited:0,newNonforced:0,excluded:0,work:0};
 for(let t=0;t<2200;t++){
  let n=2+rnd(7),m=3+rnd(9),C=Array.from({length:m},()=>{let z=1+rnd((1<<n)-1);return Array.from({length:n},(_,i)=>i).filter(i=>z>>i&1)}),D=new Set(),E=new Set();for(let i=0;i<m;i++)(rnd(2)?D:E).add(i);if(!D.size||!E.size)continue;
  let target=[...D][rnd(D.size)],p=Array.from({length:n},()=>[]);C.forEach((a,i)=>a.forEach(r=>p[r].push(i)));let inside=new Set([...D].flatMap(i=>C[i])),outside=new Set([...E].flatMap(i=>C[i])),B=[...inside].filter(r=>outside.has(r)),I=[...inside].filter(r=>!outside.has(r)),BM=B.reduce((s,r)=>s|1<<r,0),IM=I.reduce((s,r)=>s|1<<r,0),all=(1<<n)-1,M=C.map(a=>a.reduce((s,r)=>s|1<<r,0));
  if((M.reduce((a,b)=>a|b,0))!==all)continue;
  let P=new Set(),Q=new Set(),H=[];
  for(let x=0;x<2**m;x++){S.assignments++;let s=0,ok=true,isLocal=true;for(let i=0;i<m;i++)if(x>>i&1){if(s&M[i]){ok=false;break}s|=M[i];if(!D.has(i))isLocal=false}if(!ok)continue;if(s===all)H.push(x);if(isLocal&&(s&IM)===IM){P.add(s&BM);if(x>>target&1)Q.add(s&BM)}}
  if(!P.size||!Q.size)continue;
  let missing=[...P].filter(k=>!Q.has(k));let w=0,allExcluded=true;
  for(let k of missing){let req=new Set(Array.from({length:n},(_,r)=>r).filter(r=>!((IM|k)>>r&1)));if(!exteriorRefutes(n,C,{post:p},E,req,(v=1)=>w+=v)){allExcluded=false;break}S.excluded++}
  S.sources++;S.inhabited+=!!H.length;S.plain+=!missing.length;S.work+=w;
  if(missing.length&&allExcluded){S.guarded++;S.guardedInhabited+=!!H.length;if(H.length&&!H.some(x=>x>>target&1))throw Error("false guarded selector");if(H.some(x=>!(x>>target&1)))S.newNonforced++}
 }return S
}


function symbolicCampaign(){
 const L=require("./check_pnp_ndim_boundary_fabric_20261210.js");
 let seed=693369,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let S={sources:0,assignments:0,profiles:0,productive:0,witness:0,queries:0,work:0,short:0},T={sources:0,assignments:0,inhabited:0,productive:0,guarded:0,guardedInhabited:0,witnesses:0,short:0,work:0};
 for(let t=0;t<1300;t++){
  let n=1+rnd(8),m=1+rnd(11),C=Array.from({length:m},()=>BigInt(1+rnd((1<<n)-1))),all=(1n<<BigInt(n))-1n;if(C.reduce((a,b)=>a|b,0n)!==all)continue;let B=BigInt(rnd(1<<n)),target=rnd(m),q=BigInt(rnd(1<<n))&B,P=new Set(),Q=new Set(),H=new Set();
  for(let x=0;x<2**m;x++){S.assignments++;let s=0n,ok=true;for(let i=0;i<m;i++)if(x>>i&1){if(s&C[i]){ok=false;break}s|=C[i]}if(!ok)continue;if(s===all)H.add(x);if((s&~B)!==(all&~B))continue;P.add(String(s&B));if(x>>target&1)Q.add(String(s&B))}
  let opts={symbolicProfile:{boundary:B,target,query:q,count:true},diagramNodes:65536},z=L.liveFold(n,C,1e7,opts);
  if(z.status!=="SYMBOLIC_PROFILE"||Number(z.sizes[0])!==P.size||Number(z.sizes[1])!==Q.size||z.productive!==(P.size===Q.size)||!!z.answer!==P.has(String(q))||!!z.childAnswer!==Q.has(String(q)))throw Error("symbolic profile");
  for(const [a,pin] of [[z.answer,false],[z.childAnswer,true]])if(a){let w=BigInt(a.witness),s=0n;for(let i=0;i<m;i++)if(w>>BigInt(i)&1n){if(s&C[i])throw Error("replay overlap");s|=C[i]}if(s!==(all&~B|q)||pin&&!(w>>BigInt(target)&1n))throw Error("replay");S.queries++}
  let x=L.liveFold(n,C,1e7,{symbolic:true}),y=L.liveFold(n,C,1e7,{symbolicContext:{first:true}});for(let a of [x,y])if((a.status==="WITNESS")!==!!H.size||a.status==="WITNESS"&&!H.has(Number(a.witness)))throw Error("closed truth");
  if(t%5===0){let a=L.liveFold(n,C,z.work-1,opts);if(a.status!=="UNKNOWN")throw Error("cap");S.short++}
  S.sources++;S.profiles+=P.size;S.productive+=z.productive;S.witness+=!!H.size;S.work+=z.work+x.work
 }
 seed=39651;
 for(let t=0;t<1800;t++){
  let n=1+rnd(8),m=2+rnd(10),C=Array.from({length:m},()=>BigInt(1+rnd((1<<n)-1))),all=(1n<<BigInt(n))-1n,D=[];for(let i=0;i<m;i++)if(rnd(2))D.push(i);if(!D.length||D.length===m||C.reduce((a,b)=>a|b,0n)!==all)continue;
  let target=D[rnd(D.length)],dmask=D.reduce((a,i)=>a|1<<i,0),inside=D.reduce((a,i)=>a|C[i],0n),outside=C.reduce((a,c,i)=>dmask>>i&1?a:a|c,0n),B=inside&outside,IB=inside&~B;
  let P=new Set(),Q=new Set(),G=new Set(),J=new Set(),H=new Set(),K=new Set();
  for(let x=0;x<2**m;x++){T.assignments++;let s=0n,a=0n,ok=true;for(let i=0;i<m;i++)if(x>>i&1){if(s&C[i]){ok=false;break}s|=C[i];if(dmask>>i&1)a|=C[i]}if(!ok)continue;if((x&~dmask)===0&&(s&IB)===IB){P.add(String(s&B));if(x>>target&1)Q.add(String(s&B))}if(s===all){H.add(x);G.add(String(a&B));if(x>>target&1){K.add(x);J.add(String(a&B))}}}
  let opts={symbolicContext:{interior:D,target,witness:true},diagramNodes:65536},z=L.liveFold(n,C,1e7,opts);
  if(z.status!=="SYMBOLIC_CONTEXT"||z.productive!==(G.size===J.size)||z.unconditional!==(P.size===Q.size)||z.inhabited!==!!H.size||z.childInhabited!==!!K.size||!!z.answer!==!!H.size||!!z.childAnswer!==!!K.size)throw Error("context mismatch");
  if(z.answer&&!H.has(Number(z.answer.witness))||z.childAnswer&&!K.has(Number(z.childAnswer.witness)))throw Error("context replay");
  if(t%6===0){let a=L.liveFold(n,C,z.work-1,opts);if(a.status!=="UNKNOWN")throw Error("short");T.short++}
  T.sources++;T.inhabited+=z.inhabited;T.productive+=z.productive;T.guarded+=z.productive&&!z.unconditional;T.guardedInhabited+=z.productive&&!z.unconditional&&z.inhabited;T.witnesses+=!!z.answer+!!z.childAnswer;T.work+=z.work;
 }
 let family=[],context=[];
 for(let n of [8,16,32,64,128]){
  let C=Array.from({length:n},(_,i)=>1n<<BigInt(i)),B=(1n<<BigInt(n))-1n,rr=[];
  for(let order of ["natural","reverse-retire"]){let z=L.liveFold(n,C,2e6,{symbolicProfile:{boundary:B,target:0,query:B,count:true},diagramOrder:order});if(z.status!=="SYMBOLIC_PROFILE"||BigInt(z.sizes[0])!==1n<<BigInt(n)||BigInt(z.sizes[1])!==1n<<BigInt(n-1))throw Error("wide independent relation");rr.push({order,work:z.work,nodes:z.diagramNodes})}
  family.push({n,results:rr});
  let bit=i=>1n<<BigInt(i),D=[bit(n),bit(n)|1n];for(let i=1;i<n;i++)D.push(bit(i));let E=[1n|bit(n+1),bit(n+1)|bit(n+2)];for(let i=1;i<n;i++)E.push(bit(i));
  let z=L.liveFold(n+3,D.concat(E),5000000,{symbolicContext:{interior:D.map((_,i)=>i),target:1,witness:true}});
  if(z.status!=="SYMBOLIC_CONTEXT"||!z.productive||z.unconditional||!z.childAnswer)throw Error("wide contextual family");context.push({n,work:z.work,nodes:z.diagramNodes})
 }
 return {S,T,family,context}
}

function campaign(){
let seed=369123,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function make(k,parallel){let T=[],initial=[],next=Array(k).fill(-1);
 for(let a=0;a+1<k;){let len=Math.min(k-a,2+rnd(4));if(len<2)break;for(let j=0;j<len;j++)next[a+j]=a+(j+1)%len;a+=len}
 for(let a=0;a<k;a++){initial.push(T.length);T.push([a,a,rnd(k)]);if(next[a]>=0)T.push([a,next[a],rnd(k)]);if(parallel)for(let c=0;c<k;c++){if(rnd(7)===0)T.push([a,a,c]);if(next[a]>=0&&rnd(7)===0)T.push([a,next[a],c])}}
 return {k,T,initial,A:T.map((_,i)=>i)}
}
function exact(a){let {k,T}=a,adj=Array.from({length:k},()=>[]);for(const t of T)adj[t[0]].push(t);let visits=0;
 function go(i,b,c){visits++;if(i===k)return true;for(const t of adj[i])if(!(b>>t[1]&1)&&!(c>>t[2]&1)&&go(i+1,b|1<<t[1],c|1<<t[2]))return true;return false}
 return [go(0,0,0),visits]
}
function run(a,opt,limit=1e8){let w=0,z,stop=Symbol();try{z=solve(a.k,a.T,a.A,0,1,a.initial,(v=1)=>{if(w+v>limit)throw stop;w+=v},opt)}catch(e){if(e!==stop)throw e;z={status:"UNKNOWN",reason:"cap"}}
 if(z.status==="WITNESS"){let C=Array.from({length:3},()=>Array(a.k).fill(0));for(const j of z.chosen){if(!a.A.includes(j))throw Error("source");for(let t=0;t<3;t++)C[t][a.T[j][t]]++}if(!C.every(c=>c.every(v=>v===1)))throw Error("external replay")}
 return {...z,work:w}
}
const opts=[{}, {collision:true,hallMaster:true},{collision:true,hallMaster:true,seedHall:true},{collision:true,hallMaster:true,seedHall:true,affineHall:true},{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true},{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,normalHall:true}];
function totals(){return opts.map(()=>({witness:0,work:0,cuts:0,higher:0,branches:0,caps:0,seed:0,projection:0,projectionNodes:0,normalWindows:0,normalForced:0,normalWork:0,normalDead:0}))}
function record(R,z){R.witness+=z.status==="WITNESS";R.work+=z.work;R.cuts+=z.hallCuts||0;R.higher+=z.hallHigher||0;R.branches+=z.hallBranches||0;R.caps+=z.reason==="cap";R.seed+=z.seedCuts||0;R.projection+=z.projectionWork||0;R.projectionNodes+=z.projectionNodes||0;R.normalWindows+=z.normalHallWindows||0;R.normalForced+=z.normalHallForced||0;R.normalWork+=z.normalHallWork||0;R.normalDead+=z.normalHallDead||0}
let directJoint={sources:0,inhabited:0,baseline:{witness:0,work:0},joint:{witness:0,work:0,windows:0,forced:0,dead:0},carry:{witness:0,work:0,derived:0}};let S={sources:[0,0],inhabited:[0,0],visits:0,results:[totals(),totals()],cap:0};
for(let i=0;i<2400;i++){let p=Number(i>=1200),a=make(2+rnd(8),p),[sat,v]=exact(a);S.sources[p]++;S.inhabited[p]+=sat;S.visits+=v;
 let Z=opts.map(o=>run(a,o));for(let j=0;j<Z.length;j++){if((Z[j].status==="WITNESS")!==sat)throw Error("truth "+i);record(S.results[p][j],Z[j])}
 if(p){let a0=Z[2],j=run(a,{collision:true,hallMaster:true,seedHall:true,normalHall:true}),c=run(a,{collision:true,hallMaster:true,seedHall:true,normalHall:true,carryNormal:true});
  if((j.status==="WITNESS")!==sat||(c.status==="WITNESS")!==sat)throw Error("direct joint source truth");
  directJoint.sources++;directJoint.inhabited+=sat;directJoint.baseline.witness+=a0.status==="WITNESS";directJoint.baseline.work+=a0.work;
  directJoint.joint.witness+=j.status==="WITNESS";directJoint.joint.work+=j.work;directJoint.joint.windows+=j.normalHallWindows||0;directJoint.joint.forced+=j.normalHallForced||0;directJoint.joint.dead+=!!j.normalHallDead;
  directJoint.carry.witness+=c.status==="WITNESS";directJoint.carry.work+=c.work;directJoint.carry.derived+=!!c.carryDivisor;
 }
 if(i%8===0){for(let j=1;j<opts.length;j++){let z=run(a,opts[j],Z[j].work-1);if(z.reason!=="cap")throw Error("cap");S.cap++}}
}
let grow=[];for(let n of [1,16,256,4096]){let a=rail(n),z=run(a,opts[1]);if(z.status!=="WITNESS")throw Error("rail");grow.push([n,z.work,z.collisionClauses])}
// Rank-zero: every cycle is colour-invariant. A final duplicate can
// make an arbitrarily large nullity chart impossible, no affine scan.
for(let n of [1,16,256,4096])for(let bad of [false,true]){
 let T=[],initial=[],k=2*n;for(let a=0;a<k;a++){let c=bad&&a===k-1?0:a;initial.push(T.length);T.push([a,a,c],[a,a^1,c])}
 let z=run({k,T,initial,A:T.map((_,i)=>i)},opts[1]);if((z.status==="WITNESS")===bad)throw Error("rank zero");grow.push(["zero",n,bad,z.work])
}
function x3c(n,sets){let k=3*sets.length+n,T=[],initial=[],occ=Array.from({length:n},()=>[]);for(let j=0;j<sets.length;j++)for(let b=0;b<3;b++){let a=3*j+b,e=sets[j][b];initial.push(T.length);T.push([a,a,a],[a,3*j+(b+1)%3,3*sets.length+e]);occ[e].push(a)}
 for(let e=0;e<n;e++){let a=3*sets.length+e;if(!occ[e].length)return null;initial.push(T.length);for(const p of occ[e])T.push([a,a,p])}return {k,T,initial,A:T.map((_,i)=>i)}}
let X={sources:0,inhabited:0,results:totals()};
for(let i=0;i<500;i++){let n=6+3*rnd(3),m=3+rnd(11),sets=[];for(let j=0;j<m;j++){let s=new Set;while(s.size<3)s.add(rnd(n));sets.push([...s])}let a=x3c(n,sets);if(!a)continue;
 let sat=false;for(let mask=0;mask<2**m&&!sat;mask++){let c=Array(n).fill(0);for(let j=0;j<m;j++)if(mask>>j&1)for(const e of sets[j])c[e]++;sat=c.every(x=>x===1)}
 X.sources++;X.inhabited+=sat;for(let j=0;j<opts.length;j++){let z=run(a,opts[j],2e6);if((z.status==="WITNESS")!==sat)throw Error("X3C truth");record(X.results[j],z)}
}
// Growing connected, planted instances; no proof of uniformity.
// A shuffled partition is planted among random 3-sets.
let planted=[];for(let n of [24,48,96,192]){let R=totals();for(let t=0;t<5;t++){
 let order=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}
 let sets=[];for(let i=0;i<n;i+=3)sets.push(order.slice(i,i+3));for(let i=0;i<n;i++){let s=new Set;while(s.size<3)s.add(rnd(n));sets.push([...s])}
 for(let i=sets.length-1;i>0;i--){let j=rnd(i+1);[sets[i],sets[j]]=[sets[j],sets[i]]}
 let a=x3c(n,sets);for(let j=0;j<opts.length;j++)record(R[j],run(a,opts[j],2e6))
 }planted.push({n,results:R})
}

// No degree-one shortcuts: shuffled union of three complete partitions
// gives three-regular original rows, with a known planted exact cover.
let regular=[];
for(let n of [24,48,96,192]){let R=totals(),ranks=[];
 for(let t=0;t<5;t++){let sets=[];for(let phase=0;phase<3;phase++){let order=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}for(let i=0;i<n;i+=3)sets.push(order.slice(i,i+3))}
  for(let i=sets.length-1;i>0;i--){let j=rnd(i+1);[sets[i],sets[j]]=[sets[j],sets[i]]}
  let a=x3c(n,sets);for(let j=0;j<opts.length;j++){let z=run(a,opts[j],2e6);record(R[j],z);if(j===3)ranks.push([z.rank??null,z.nullity??null,z.affineTrials??null])}
 }regular.push({n,results:R,ranks})
}
// Independent exhaustive non-planted regular source campaign; no claim
// of hardness from any observed bounded refusal.
let unplanted={sources:0,inhabited:0,results:totals()};
for(let t=0;t<300;t++){let n=6+3*rnd(3),sets=null;
 for(let trial=0;trial<100;trial++){let a=Array.from({length:3*n},(_,i)=>i%n);for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}
  let b=[];for(let i=0;i<a.length;i+=3)b.push(a.slice(i,i+3));if(b.every(s=>new Set(s).size===3)){sets=b;break}
 }if(!sets)continue;let sat=false;for(let m=0;m<2**n&&!sat;m++){let c=Array(n).fill(0);for(let i=0;i<n;i++)if(m>>i&1)for(const e of sets[i])c[e]++;sat=c.every(x=>x===1)}
 let a=x3c(n,sets);unplanted.sources++;unplanted.inhabited+=sat;for(let j=0;j<opts.length;j++){let z=run(a,opts[j],2e6);if((z.status==="WITNESS")!==sat)throw Error("regular truth");record(unplanted.results[j],z)}
}

// Connected high-nullity regular chart: >=6 distinct sets per element
// before conditioning, no singleton row, no duplicate triple.
let wide=[];let carryWide=[];let transportWide=[];let regionalWide=[];let contextualWide=[];let symbolicWide=[];let rankedWide=[];let collectiveFactorWide=[];let contractionWide=[];let bidiWide=[];let bidiExtended=[];let bidiJointWide=[];let trialecticWide=[];let cubeWide=[];
for(let n of [24,48,96,192])for(let degree of [6,9]){
 let R=totals(),diag=[];
 for(let t=0;t<4;t++){let sets=[],keys=new Set;
  for(let phase=0;phase<degree;phase++){let block=null;for(let trial=0;trial<1000&&!block;trial++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let b=[];for(let i=0;i<n;i+=3)b.push(a.slice(i,i+3).sort((u,v)=>u-v));if(b.every(s=>!keys.has(s.join(","))))block=b}if(!block)throw Error("regular generator");for(const s of block){keys.add(s.join(","));sets.push(s)}}
  let adj=Array.from({length:n},()=>[]);for(const [a,b,c] of sets){adj[a].push(b,c);adj[b].push(a,c);adj[c].push(a,b)}
  let seen=new Set([0]),Q=[0];for(let i=0;i<Q.length;i++)for(const v of adj[Q[i]])if(!seen.has(v)){seen.add(v);Q.push(v)}if(seen.size!==n)throw Error("disconnected");
  for(let i=sets.length-1;i>0;i--){let j=rnd(i+1);[sets[i],sets[j]]=[sets[j],sets[i]]}
  let a=x3c(n,sets);
  let bz=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,bidiPartition:true},2e6),base=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true},2e6);
  bidiWide.push({n,degree,t,status:bz.status,work:bz.work,direct:bz.bidiPartitionStatus??null,best:bz.bidiPartitionBest??null,baseline:base.status,baselineWork:base.work});
  let bj=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,bidiPartition:true,bidiPartitionCap:600000,bidiPartitionOptions:{seed:371}},2e6);
  bidiJointWide.push({n,degree,t,status:bj.status,work:bj.work,direct:bj.bidiPartitionStatus??null,best:bj.bidiPartitionBest??null,baseline:base.status,baselineWork:base.work});
  let trial=[];
  for(let [mode,options] of [["costed",{pants:true,pantsPeriod:256,pantsCap:30000}],["directed",{directedMeet:true,directedPeriod:256,directedExtra:8,directedCap:30000}],["affine-bank",{affineBank:true,meetBank:true,meetPropagate:true,affineBankCap:30000}]]){
   let w=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,bidiPartition:true,bidiPartitionCap:600000,bidiPartitionOptions:{seed:371,...options}},2e6);trial.push({mode,status:w.status,work:w.work,direct:w.bidiPartitionStatus??null,best:w.bidiPartitionBest??null})
  }trialecticWide.push({n,degree,t,baseline:bj.status,baselineWork:bj.work,trial});
  let cube=[];
  for(let [mode,options] of [["face",{cubeBank:true,cubeCap:120000}],["three-origin",{cubeBank:true,cubeAffine:true,cubeParents:3,cubeCap:30000}],["three-column",{compactMeet:true,compactParents:1,compactOutside:3,compactCube:true,compactCap:50000}],["rank-bank",{cubeBank:true,cubeRank:true,cubeParents:3,cubeCap:50000}]]){
   let w=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,bidiPartition:true,bidiPartitionCap:600000,bidiPartitionOptions:{seed:371,...options}},2e6);cube.push({mode,status:w.status,work:w.work,direct:w.bidiPartitionStatus??null,best:w.bidiPartitionBest??null,route:w.bidiPartitionRoute??null})
  }cubeWide.push({n,degree,t,baseline:bj.status,baselineWork:bj.work,cube});
  if(n>=96){let routes=[369,371].map(seed=>{let w=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,bidiPartition:true,bidiPartitionCap:1600000,bidiPartitionOptions:{seed}},2e6);return {seed,status:w.status,work:w.work,direct:w.bidiPartitionStatus??null,best:w.bidiPartitionBest??null}});bidiExtended.push({n,degree,t,routes,baseline:base.status})}
  let ct=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,collectiveContraction:true},2e6);
  contractionWide.push({n,degree,t,status:ct.status,work:ct.work,direct:ct.collectiveContractionStatus??null,route:ct.collectiveContractionRoute??null,local:ct.collectiveContractionWork??null});
  let cf=[];for(let mode of ["signed","adaptive"]){let z=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,collectiveFactorPull:mode},2e6);cf.push({mode,status:z.status,work:z.work,direct:z.collectiveFactorStatus??null,local:z.collectiveFactorWork??null,bad:z.collectiveFactorBestBad??null})}
  collectiveFactorWide.push({n,degree,t,cf});
  let rk=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,rankedPull:true},2e6);rankedWide.push({n,degree,t,status:rk.status,work:rk.work,direct:rk.rankedPullStatus??null,local:rk.rankedPullWork??null});
  let L=require("./check_pnp_ndim_boundary_fabric_20261210.js"),C=sets.map(s=>s.reduce((a,r)=>a|1n<<BigInt(r),0n)),sd=[];
  for(let [order,diagramOrder,split] of [["natural","natural",false],["natural","reverse-retire",false],["greedy","reverse-retire",false],["natural","natural",true],["natural","reverse-retire",true]]){
   let z=L.liveFold(n,C,1000000,{...(split?{symbolicContext:{first:true}}:{symbolic:true}),order,diagramOrder,diagramNodes:100000});sd.push([z.status,z.work,z.diagramNodes??null,z.reason??null])
  }
  let s=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,symbolicProjection:true},2e6);
  symbolicWide.push({n,degree,t,sd,status:s.status,work:s.work,symbolicStatus:s.symbolicStatus??null});
  let cx=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,regionalTransport:true,regionalGuard:true},2e6);contextualWide.push({n,degree,t,status:cx.status,work:cx.work,pins:cx.regionalPins??null,guarded:cx.regionalGuarded??null,excluded:cx.regionalExcluded??null});let rg=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,regionalTransport:true},2e6);regionalWide.push({n,degree,t,status:rg.status,work:rg.work,pins:rg.regionalPins??null,probes:rg.regionalProbes??null,peak:rg.regionalPeak??null,local:rg.regionalWork??null});let tr=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,sectionTransport:true},2e6);transportWide.push({n,degree,t,status:tr.status,work:tr.work,pins:tr.transportPins??null,trials:tr.transportTrials??null,local:tr.transportWork??null});let c=run(a,{collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,normalHall:true,carryNormal:true},2e6);carryWide.push({n,degree,t,status:c.status,work:c.work,rank:c.rank??null,nullity:c.nullity??null,divisor:c.carryDivisor??null});for(let j=2;j<opts.length;j++){let z=run(a,opts[j],2e6);record(R[j],z);if(j===opts.length-1)diag.push([z.rank??null,z.nullity??null,z.hallBranches??null,z.reason??"witness"])}
 }wide.push({n,degree,results:R.slice(2),diag})
}

let transportControls=[];
let op={collision:true,hallMaster:true,seedHall:true,affineHall:true,coverProjection:true,sectionTransport:true};
for(let blocks of [1,4,16,32]){
 let n=6*blocks,sets=[];for(let b=0;b<blocks;b++)for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++)sets.push([6*b+i,6*b+j,6*b+k]);
 let a=x3c(n,sets),z=run(a,{...op,transportCap:1000000},2e6);
 if(z.status!=="WITNESS")throw Error("trade source");transportControls.push({n,pins:z.transportPins,work:z.work,local:z.transportWork,patterns:z.transportPatterns})
}
// A forced partial prefix plus a nontrivial residual with a refused
// transport: the original handoff must retain the selected prefix.
let splitSets=[[0,1,2],[3,4,5],[6,7,8],[3,6,7],[4,5,8],[3,4,6]];
let a=x3c(9,splitSets),transportPartial=null;
for(let cap=80;cap<=1000;cap+=10){let z=run(a,{...op,transportCap:cap},2e6);if(z.status!=="WITNESS")throw Error("partial transport cap handoff");
 if(z.transportPins>0&&z.transportPins<3){if(![1,3,5].every(j=>z.chosen.includes(j)))throw Error("productive prefix not retained");transportPartial={status:z.status,pins:z.transportPins,work:z.work,cap};break}}
if(!transportPartial)throw Error("partial productive control absent");
// Connected complete matching family, triples (a,b,c_b), no forced modes.
// Every target has a two-column swap into any original section.
for(let b of [2,4,8,16]){let n=3*b,sets=[];for(let i=0;i<b;i++)for(let j=0;j<b;j++)sets.push([i,b+j,2*b+j]);let a=x3c(n,sets),z=run(a,{...op,transportCap:1000000},2e6);if(z.status!=="WITNESS"||z.transportPins!==b)throw Error("connected transport");
 transportControls.push({n,connected:true,pins:z.transportPins,work:z.work,local:z.transportWork,patterns:z.transportPatterns})}

let regionalRings=[];
for(let n of [4,16,64,192]){
 let sets=[];for(let i=0;i<n;i++){sets.push([3*i,3*i+1,3*i+2],[3*i,3*((i+1)%n)+1,3*((i+1)%n)+2])}
 let a=x3c(3*n,sets),direct=run(a,{...op,affineHall:false,coverProjection:false,hallMaster:true,masterNodes:1,hallRounds:1},2e6);
 let z=run(a,{collision:true,hallMaster:true,seedHall:true,regionalTransport:true,regionalCap:1500000},2e6);
 if(z.status!=="WITNESS"||z.regionalPins!==n)throw Error("regional ring "+JSON.stringify(z));
 regionalRings.push({n,immediatePins:direct.transportPins,regionalPins:z.regionalPins,work:z.work,peak:z.regionalPeak,probes:z.regionalProbes,closed:z.regionalClosed})
}

let guardedSource=[];
let cs=[[0,1,2],[3,4,5],[6,7,8],[4,6,0],[2,1,6],[7,8,2],[3,4,8],[4,3,2],[8,3,6],[7,1,4],[8,4,2],[1,6,5],[5,1,6],[8,1,0],[8,5,7]];
for(let g of [false,true]){let z=run(x3c(9,cs),{collision:true,hallMaster:true,seedHall:true,regionalTransport:true,regionalGuard:g},2e6);if(z.status!=="WITNESS"||g&&!z.regionalGuarded)throw Error("actual contextual attachment");guardedSource.push({guard:g,work:z.work,local:z.regionalWork,guarded:z.regionalGuarded,excluded:z.regionalExcluded,pins:z.regionalPins})}

let symbolicSource=[];
for(let g of [false,true]){let z=run(x3c(9,cs),{collision:true,hallMaster:true,seedHall:true,regionalTransport:true,symbolicRegional:true,symbolicRegionalContext:g},2e6);
 if(z.status!=="WITNESS"||!z.regionalSymbolicHits&&!z.regionalContextHits)throw Error("symbolic regional original attachment");symbolicSource.push({guard:g,work:z.work,hits:z.regionalSymbolicHits,contextHits:z.regionalContextHits,probes:z.regionalProbes})}
return {cubeWide,trialecticWide,bidiJointWide,bidiExtended,bidiWide,contractionWide,collectiveFactorWide,rankedWide,symbolic:symbolicCampaign(),symbolicWide,symbolicSource,guardedSource,contextualProfile:contextualProfileCampaign(),contextualWide,regionalProfile:regionalProfileCampaign(),regionalRings,regionalWide,transport:transportCampaign(),transportControls,transportPartial,transportWide,joint:jointWindowCampaign(),carry:carryCampaign(),directJoint,S,grow,X,planted,regular,unplanted,wide,carryWide};
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
