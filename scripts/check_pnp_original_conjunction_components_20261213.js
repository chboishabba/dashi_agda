"use strict";
// Original root-conjunction incidence components; canonical seam local,
// original unmodified cover replay global. No arbitrary distributivity.
const ck=(b,m)=>{if(!b)throw Error(m)};
function solve(Q,C,S,P,cap=8,donor=null){
 if(donor&&(!Number.isSafeInteger(donor.cap)||donor.cap<0))throw RangeError('donor cap');
 const A=P.analyze(Q),N=Q.p.nodes,parts=[],x=new Map(A.pins);
 let visited=0,incidences=0,localBits=0,work=0,maxWidth=0;
 function reduce(i,labels){visited++;if(A.cuts.has(i))return [3+A.cuts.get(i)];let n=N[i];if(n.t===2){if(x.has(n.label))return [3+x.get(n.label)];labels.add(n.label);return [2,n.label]}return [n.t,...n.kids.map(j=>reduce(j,labels))]}
 function flatten(i){if(!A.cuts.has(i)&&N[i].t===6){for(let j of N[i].kids)flatten(j);return;}let labels=new Set(),f=reduce(i,labels);parts.push({f,labels});}
 flatten(Q.p.root);
 let parent=parts.map((_,i)=>i),size=parent.map(()=>1),first=new Map();
 function find(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
 function join(i,j){i=find(i);j=find(j);if(i===j)return;if(size[i]<size[j])[i,j]=[j,i];parent[j]=i;size[i]+=size[j]}
 for(let i=0;i<parts.length;i++)for(let v of parts[i].labels){incidences++;if(first.has(v))join(i,first.get(v));else first.set(v,i)}
 let groups=new Map();for(let i=0;i<parts.length;i++){let g=find(i),q=groups.get(g)||[];q.push(parts[i].f);groups.set(g,q)}
 let unknown=false,solved=0,affineWork=0,affineCalls=0,affineJoins=0;function tree(fs){if(fs.length===1)return fs[0];let m=fs.length>>1;return [6,tree(fs.slice(0,m)),tree(fs.slice(m))]}
 for(let fs of groups.values()){let w=C.encode(tree(fs));localBits+=w.length;let L=C.lower(w),z=S.solve(L,C,cap,P.policy);work+=z.work;if(z.status==="UNKNOWN"&&donor&&affineWork<donor.cap){let a=coverFallback(L,C,donor.K,donor.H,donor.cap-affineWork,donor.width??3,true,donor.policy??'recursive');affineWork+=a.work;affineCalls++;affineJoins+=a.affine?.joined??0;if(a.status==="WITNESS")z={...z,...a};}maxWidth=Math.max(maxWidth,z.joinWidth,z.width);
 if(z.status==="EMPTY")return {status:"EMPTY",components:groups.size,solved,visited,incidences,localBits,work,affineWork,affineCalls,affineJoins,maxWidth};
 if(z.status==="UNKNOWN"){unknown=true;continue;}solved++;for(let [v,b] of z.x){ck(!x.has(v)||x.get(v)===b,"component consistency");x.set(v,b)}}
 if(unknown)return {status:"UNKNOWN",components:groups.size,solved,visited,incidences,localBits,work,affineWork,affineCalls,affineJoins,maxWidth};
 for(let v of Q.p.occ)if(!x.has(v))x.set(v,0);
 ck(C.lift(Q,x)!==null,"original full lift");
 return {status:"WITNESS",components:groups.size,solved,visited,incidences,localBits,work,affineWork,affineCalls,affineJoins,maxWidth,x};
}
function campaign(C,S,P){
 let seed=190341,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},cases=0,assignments=0,positive=0,empty=0,unknown=0,refused=0,controls=[];
 function test(f,brute=true){let Q=C.lower(C.encode(f)),a=S.solve(Q,C,8,P.policy),b=solve(Q,C,S,P,8),vs=[...new Set(Q.p.occ)];
 if(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN")ck(a.status===b.status,"baseline");
 if(brute){let sat=false;for(let k=0;k<2**vs.length;k++){let v=new Map(vs.map((q,i)=>[q,(k>>i)&1]));assignments++;if(C.lift(Q,v)!==null)sat=true}if(b.status!=="UNKNOWN")ck(sat===(b.status==="WITNESS"),"original exhaustive")}
 if(b.status==="WITNESS")ck(C.lift(Q,b.x)!==null,"full replay");
 cases++;positive+=b.status==="WITNESS";empty+=b.status==="EMPTY";unknown+=b.status==="UNKNOWN";refused+=a.status==="UNKNOWN"&&b.status!=="UNKNOWN";return {old:a.status,oldWidth:a.joinWidth,...b,x:undefined};}
 function f(d){if(!d||rnd(4)===0)return rnd(5)===0?[3+rnd(2)]:[2,rnd(7)];let t=5+rnd(3);return t===5?[5,f(d-1)]:[t,f(d-1),f(d-1)]}
 for(let i=0;i<400;i++)test(f(5));
 const and=(a,b)=>[6,a,b],or=(a,b)=>[7,a,b],not=a=>[5,a],v=i=>[2,i];
 for(let n of [2,4,8,16,32,64,128])for(let bad of [false,true]){
 let left=[],right=[];for(let i=0;i<n;i++){let a=v(2*i),b=v(2*i+1);left.push(or(not(a),b));right.push(or(a,not(b)));}
 // One contradictory local component, without a direct constant subtree.
 if(bad)right.push(v(0),not(v(1)));
 let root=and(left.reduce(and),right.reduce(and)),z=test(root,n<=4);ck(z.status===(bad?"EMPTY":"WITNESS"),"interleaved source");ck(z.maxWidth<=2,"bounded actual components");controls.push({n,bad,...z});
 }
 return {cases,assignments,positive,empty,unknown,refused,controls};
}
function coverFallback(Q,C,K,H,cap,width=3,sparse=true,policy='recursive',rankContract=false){
 const policies={recursive:{},parent:{coverF3ParentChart:true},early:{coverF3Global:true,coverF3GlobalEarlyCut:true},matroid:{coverF3Global:true,coverF3GlobalEarlyCut:true,coverF3MatroidDiscovery:300000},conditioned:{coverF3Global:true,coverF3GlobalEarlyCut:true,coverF3MatroidDiscovery:300000,coverF3Conditioned:1000000,coverF3ConditionedSlice:100000,coverLongSupportRow:true,coverF3ConditionedReuse:true,coverF3ComponentTargets:true,coverF3ParallelPositive:true}};
 if(!Object.hasOwn(policies,policy))throw RangeError('affine policy');
 const B=new K.Work(cap),done=(status,extra={})=>({status,work:cap-B.left,...extra});
 try{
 const n=Q.cols.length,R=Q.rows,rows=Array.from({length:R},()=>[]);B.pay(1+n+R);
 if(sparse){
 // Reopen sparse incidence from original Cook owner and port provenance.
 for(let v=0;v<n;v++){
  const m=Q.meta[v],o=Q.N[m.node];let mask=0n;
  const add=j=>{B.pay(1+Math.ceil(R/32));if(j<0||j>=R||mask>>BigInt(j)&1n)throw Error("Cook incidence");mask|=1n<<BigInt(j);rows[j].push(v+1)};
  add(o.id);for(const q of o.ports){const bit=q.side?m.out:m.args[q.port];add(q.r+(q.side?bit:1-bit))}
  if(mask!==Q.cols[v])throw Error("Cook sparse provenance");
 }
 }else for(let v=0;v<n;v++){let m=Q.cols[v];for(let j=0;j<R;j++){B.pay();if(m>>BigInt(j)&1n)rows[j].push(v+1)}}
 let columns=Array.from({length:n},(_,i)=>i+1),required=Array.from({length:R},(_,i)=>i),selected=[],rankReceipt=null;
 if(rankContract){
  const original={};for(let v=1;v<=n;v++)original[v]=[];
  for(let j=0;j<R;j++)for(let v of rows[j]){B.pay();original[v].push(j)}
  const M=require('./check_pnp_matroid_discovery_20261209.js');
  const cut=new Set(columns.filter((_,i)=>i%2===0));
  const q=M.productiveRankReduction(columns,original,cut,Math.min(rankContract==="plain"||rankContract==="phase"||rankContract==="pivot"?50000:1000000,Math.floor(B.left/(rankContract==="plain"||rankContract==="phase"||rankContract==="pivot"?16:4))),rankContract==="pivot"?"pivot":rankContract==="phase"?"phase":rankContract==="plain"?"plain":rankContract==="fast");
  B.pay(q.work);rankReceipt={status:q.status,work:q.work,steps:q.steps,strictDrops:q.totalRankDrop??q.steps.filter(e=>e.rankDrop>0).length,rankBefore:q.rankBefore,rankAfter:q.rankAfter};
  if(q.status==="EMPTY")return done("UNKNOWN",{rankReceipt,reason:"source-covered row conflict"});
  if(q.status!=="UNKNOWN"){columns=q.active;required=q.remainingRows;selected=q.chosen}
 }
 const F=[],local=new Map(columns.map((v,i)=>[v,i+1]));
 for(const j of required){
  const a=rows[j].filter(v=>local.has(v)).map(v=>local.get(v));
  B.pay(1+a.length*a.length);if(!a.length)return done("UNKNOWN",{rankReceipt,reason:"uncovered residual row"});
  F.push(a);for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)F.push([-a[i],-a[j]])
 }
 const replay=1+n+R+Q.p.nodes.length+Q.p.occ.length;B.pay(replay);
 let z;
 if(!required.length)z={status:"WITNESS",witness:"0",work:0,stats:{}};
 else{
  z=H.hyperTrade(K,columns.length,{F},B.left,{quotient:true,cover:true,coverCore:true,coverFirst:true,coverMinCore:true,coverTie:true,coverReplay:true,coverScalarScore:true,coverOwnedForces:true,coverDeltaCore:true,coverPublicationWindow:64,coverDeferredProof:true,coverSparseCore:true,coverPackedDegrees:true,coverPackedAdjacency:true,coverRecycle:true,coverMemo:64,coverCellCompose:true,coverWidthGate:true,coverCoreWidth:3,coverF3Algebraic:Math.min(2000000,B.left),coverF3AlgebraicWidth:width,coverF3Recursive:8,...policies[policy]});B.pay(z.work)
 }
 const a=z.stats.coverF3Algebraic;let affine=a?{charts:a.charts,labels:a.labels,joined:a.joined,best:a.best,work:a.work,chartHits:a.chartHits,globalCompleted:a.globalCompleted,globalReason:a.globalReason,earlyRelations:a.globalEarlyRelations,discovery:a.matroidDiscovery,conditionedPositive:z.stats.coverF3Conditioned?.positive}:null;
 if(z.status!=="WITNESS")return done("UNKNOWN",{affine,reason:z.reason});
 let bits=BigInt(z.witness),paid=0n,x=new Map(),full=0n;for(const v of selected)full|=1n<<BigInt(v-1);for(let v=0;v<columns.length;v++)if(bits>>BigInt(v)&1n)full|=1n<<BigInt(columns[v]-1);for(let v=0;v<n;v++)if(full>>BigInt(v)&1n){if(paid&Q.cols[v])throw Error("cover overlap");paid|=Q.cols[v];let m=Q.meta[v],o=Q.N[m.node];if(o.t===8)x.set(o.label,m.out)}
 if(paid!==((1n<<BigInt(R))-1n)||C.lift(Q,x)!==full)throw Error("original cover replay");
 return done("WITNESS",{x,affine,rankReceipt});
 }catch(e){if(e instanceof K.Refusal)return done("UNKNOWN",{reason:"budget"});throw e}
}
function affineCampaign(C,S,P,K,H,A){
 let seed=369211,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},stats={cases:0,assignments:0,inhabited:0,baseUnknown:0,newWitness:0,newUnknown:0,extra:0,joins:0,calls:0,work:0};
 for(let t=0;t<180;t++){let n=3+rnd(5),fs=[];for(let j=0;j<5+rnd(5);j++){let a=[2,rnd(n)],b=[2,rnd(n)];fs.push([7,rnd(2)?a:[5,a],rnd(2)?b:[5,b]])}let Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b]))),vs=[...new Set(Q.p.occ)],sat=false;for(let j=0;j<2**vs.length;j++){if(C.lift(Q,new Map(vs.map((v,i)=>[v,j>>i&1])))!==null)sat=true;stats.assignments++}let base=A.solve(Q,C,S,P,1),z=A.solve(Q,C,S,P,1,{K,H,cap:500000,width:3});if(z.status!=="UNKNOWN"&&(z.status==="WITNESS")!==sat)throw Error("source truth");if(z.status==="WITNESS"&&C.lift(Q,z.x)===null)throw Error("source replay");if(z.affineWork>500000)throw Error("shared donor cap");stats.cases++;stats.inhabited+=sat;stats.baseUnknown+=base.status==="UNKNOWN";stats.newWitness+=z.status==="WITNESS";stats.newUnknown+=z.status==="UNKNOWN";stats.extra+=base.status==="UNKNOWN"&&z.status==="WITNESS";stats.joins+=z.affineJoins;stats.calls+=z.affineCalls;stats.work+=z.affineWork}
 return stats
}
function sparseCampaign(C,K,H,A){let out=[];for(let n of [4,8,16,32]){let fs=[];for(let i=0;i<n;i++){let a=[2,i],b=[2,(i+1)%n];fs.push([7,[5,a],b],[7,a,[5,b]])}let Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b])));let old=A.coverFallback(Q,C,K,H,8000000,3,false),z=A.coverFallback(Q,C,K,H,8000000,3,true);if(old.status!=="WITNESS"||z.status!=="WITNESS"||C.lift(Q,z.x)===null||z.work>=old.work)throw Error("sparse regression");out.push({n,rows:Q.rows,columns:Q.cols.length,old:old.work,new:z.work,joins:z.affine?.joined})}return out}
function policyCampaign(C,K,H,A){let out=[];for(let n of [4,8,16,32]){let fs=[];for(let i=0;i<n;i++){let a=[2,i],b=[2,(i+1)%n];fs.push([7,[5,a],b],[7,a,[5,b]])}let Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b]))),arms={};for(let p of ['recursive','parent','early','matroid','conditioned']){let z=A.coverFallback(Q,C,K,H,8000000,3,true,p);if(z.status!=="WITNESS"||C.lift(Q,z.x)===null||z.work>8000000)throw Error("policy replay");arms[p]={work:z.work,affine:z.affine}}if(arms.early.work>=arms.recursive.work)throw Error("early regression");out.push({n,arms})}return out}

function rankContractCampaign(C,K,H,A){
 let seed=318,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let stats={cases:0,inhabited:0,baselineWitnesses:0,contractWitnesses:0,rankSteps:0,strictDrops:0,baselineWork:0,contractWork:0,plainWork:0,plainWitnesses:0,fastWork:0,fastRankDrops:0,allowance:1500000,refusals:0};
 for(let t=0;t<80;t++){
  let n=2+rand(6),fs=[];for(let j=0;j<3+rand(7);j++){
   let a=[2,rand(n)],b=[2,rand(n)];fs.push([7,rand(2)?a:[5,a],rand(2)?b:[5,b]])
  }
  let Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b]))),vs=[...new Set(Q.p.occ)],sat=false;
  for(let i=0;i<2**vs.length;i++)if(C.lift(Q,new Map(vs.map((v,j)=>[v,i>>j&1])))!==null)sat=true;
  const old=A.coverFallback(Q,C,K,H,1500000,3,true,"early",false),
    next=A.coverFallback(Q,C,K,H,1500000,3,true,"early",true),
    plain=A.coverFallback(Q,C,K,H,1500000,3,true,"early","plain"),
    fast=A.coverFallback(Q,C,K,H,1500000,3,true,"early","fast");
  for(const z of [old,next,plain,fast]){
   if(z.work>1500000)throw Error("cap");
   if(z.status==="WITNESS"&&(C.lift(Q,z.x)===null||!sat))throw Error("original replay");
  }
  if(old.status==="WITNESS"&&[next,plain,fast].some(z=>z.status!=="WITNESS"))throw Error("qualified witness regression");
  stats.cases++;stats.inhabited+=sat;stats.baselineWitnesses+=old.status==="WITNESS";
  stats.contractWitnesses+=next.status==="WITNESS";stats.rankSteps+=next.rankReceipt?.steps.length??0;
  stats.strictDrops+=next.rankReceipt?.strictDrops??0;stats.baselineWork+=old.work;stats.contractWork+=next.work;stats.plainWork+=plain.work;stats.plainWitnesses+=plain.status==="WITNESS";stats.fastWork+=fast.work;stats.fastRankDrops+=fast.rankReceipt?.strictDrops??0;
 }
 if(stats.strictDrops<1||stats.contractWork<=stats.baselineWork||stats.plainWork>=stats.baselineWork||stats.plainWitnesses!==stats.baselineWitnesses)throw Error("negative performance control");
 return stats
}

function postingLedgerCampaign(C,K,H,A){
 const rows=[];for(const n of [4,8,16,32]){
  let fs=[];for(let i=0;i<n;i++){let a=[2,i],b=[2,(i+1)%n];fs.push([7,[5,a],b],[7,a,[5,b]])}
  let Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b]))),cases={n,columns:Q.cols.length,rows:Q.rows};
  for(const [name,mode] of [["baseline",false],["posting","plain"],["endpoint","fast"]]){
   const z=A.coverFallback(Q,C,K,H,8000000,3,true,"early",mode);
   if(z.status!=="WITNESS"||C.lift(Q,z.x)===null||z.work>8000000)throw Error("posting original replay");
   cases[name]={work:z.work,steps:z.rankReceipt?.steps.length??0,rankDrop:z.rankReceipt?.strictDrops??0}
  }
  if(cases.posting.work>=cases.baseline.work)throw Error("posting cycle regression");
  rows.push(cases)
 }
 return rows
}


function phaseConnectedCampaign(C,K,H,A){
 let seed=318,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const stats={cases:0,inhabited:0,plainWitnesses:0,phaseWitnesses:0,plainWork:0,phaseWork:0,phaseSteps:0,cap:1500000};
 for(let t=0;t<80;t++){
  let n=2+rnd(6),fs=[];
  for(let j=0;j<3+rnd(7);j++){
   let a=[2,rnd(n)],b=[2,rnd(n)];
   fs.push([7,rnd(2)?a:[5,a],rnd(2)?b:[5,b]])
  }
  let Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b]))),vs=[...new Set(Q.p.occ)],sat=false;
  for(let x=0;x<2**vs.length;x++)if(C.lift(Q,new Map(vs.map((v,j)=>[v,x>>j&1])))!==null)sat=true;
  let p=A.coverFallback(Q,C,K,H,1500000,3,true,"early","plain"),
      q=A.coverFallback(Q,C,K,H,1500000,3,true,"early","phase");
  if(p.status!==q.status||q.work>1500000)throw Error("phase matched outcome/budget");
  for(const z of [p,q])if(z.status==="WITNESS"&&(!sat||C.lift(Q,z.x)===null))throw Error("original phase Cook replay");
  stats.cases++;stats.inhabited+=sat;stats.plainWitnesses+=p.status==="WITNESS";stats.phaseWitnesses+=q.status==="WITNESS";
  stats.plainWork+=p.work;stats.phaseWork+=q.work;stats.phaseSteps+=q.rankReceipt?.steps.filter(x=>x.kind==="phase").length??0;
 }
 return stats
}


function highDegreeCookCampaign(C,K,H,A){
 let seed=318,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const stats={cases:0,exhaustiveAssignments:0,inhabited:0,plainWitnesses:0,pivotWitnesses:0,plainWork:0,pivotWork:0,pivotSelections:0,cap:1500000};
 for(let t=0;t<80;t++){
  let n=2+rnd(6),fs=[];
  for(let j=0;j<3+rnd(7);j++){
   let a=[2,rnd(n)],b=[2,rnd(n)];fs.push([7,rnd(2)?a:[5,a],rnd(2)?b:[5,b]])
  }
  const Q=C.lower(C.encode(fs.reduce((a,b)=>[6,a,b]))),vs=[...new Set(Q.p.occ)];
  let sat=false;for(let k=0;k<2**vs.length;k++){
   if(C.lift(Q,new Map(vs.map((v,j)=>[v,k>>j&1])))!==null)sat=true;
   stats.exhaustiveAssignments++;
  }
  const base=A.coverFallback(Q,C,K,H,1500000,3,true,"early","plain"),
        pivot=A.coverFallback(Q,C,K,H,1500000,3,true,"early","pivot");
  if(base.status!==pivot.status||pivot.work>1500000)throw Error("Cook pivot matched outcome");
  for(const z of [base,pivot])if(z.status==="WITNESS"&&(!sat||C.lift(Q,z.x)===null))throw Error("Cook pivot original replay");
  stats.cases++;stats.inhabited+=sat;stats.plainWitnesses+=base.status==="WITNESS";
  stats.pivotWitnesses+=pivot.status==="WITNESS";stats.plainWork+=base.work;
  stats.pivotWork+=pivot.work;stats.pivotSelections+=pivot.rankReceipt?.steps.filter(x=>x.kind==="phase-pivot").length??0;
 }
 return stats
}

module.exports={solve,campaign,coverFallback,affineCampaign,sparseCampaign,policyCampaign,rankContractCampaign,postingLedgerCampaign,phaseConnectedCampaign,highDegreeCookCampaign};
if(require.main===module&&process.argv.includes("--pivot-connected"))console.log(JSON.stringify(highDegreeCookCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)));
else if(require.main===module&&process.argv.includes("--phase-connected"))console.log(JSON.stringify(phaseConnectedCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)));
else if(require.main===module&&process.argv.includes("--posting-ledger"))console.log(JSON.stringify({small:rankContractCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports),cycles:postingLedgerCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)}));
else if(require.main===module&&process.argv.includes("--rank-contract"))console.log(JSON.stringify(rankContractCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)));
else if(require.main===module&&process.argv.includes("--policies"))console.log(JSON.stringify(policyCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)));
else if(require.main===module&&process.argv.includes("--sparse"))console.log(JSON.stringify(sparseCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)));
else if(require.main===module&&process.argv.includes("--affine"))console.log(JSON.stringify(affineCampaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_canonical_syntax_seam_20261213.js"),require("./check_pnp_structural_complement_seam_20261213.js"),require("./check_pnp_mixed_source_certificate_20261129.js"),require("./check_pnp_rooted_hypergraph_trade_20261208.js"),module.exports)));
else if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_canonical_cook_cover_20261210.js"),require("./check_pnp_canonical_syntax_seam_20261213.js"),require("./check_pnp_structural_complement_seam_20261213.js"))));
