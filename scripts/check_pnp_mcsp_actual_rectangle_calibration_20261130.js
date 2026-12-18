// Section66: use actual Section65 owner/replay on correct finite MCSP machines.
function actualCampaign(K){
"use strict";
const {run,encode,verify,prepare}=K,seq=n=>Array.from({length:n},(_,i)=>i),ck=(b,m)=>{if(!b)throw Error(m)},A=-1,R=-2;
function family(n,s){let N=2**n,V=[0,(1<<N)-1,...seq(n).map(i=>seq(N).reduce((a,x)=>a|((x>>i&1)<<x),0))],F=new Set(V);function walk(v,d){if(!d)return;for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++)for(let op=0;op<16;op++){let z=0;for(let x=0;x<N;x++)z|=(op>>(2*(v[i]>>x&1)+(v[j]>>x&1))&1)<<x;F.add(z);walk([...v,z],d-1)}}walk(V,s);return F}
let stats={originalRuns:0,componentComparisons:0,correctnessChecks:0,positiveReplays:0,oracleSemanticPairs:0,ordinaryExtraSteps:0},rows=[];
for(let n=1;n<=3;n++){let N=2**n,U=2**N,T=36;for(let s=0;s<=2;s++){let F=family(n,s);let machines=[];
 for(let move of [0,1])for(let delay of [0,8]){
 let leaf=U-1,base=2*U-1;
 const M={read:q=>q<leaf,step:(q,v,x)=>{
 if(q<leaf){let j=2*q+1+x;if(j<leaf)return [j,v,move];let y=0,k=j;for(let t=N-1;t>=0;t--){let bit=(k-1)&1;y|=bit<<t;k=(k-1-bit)/2}let ok=F.has(y);return [delay?base+(ok?0:delay):ok?A:R,v,move]}
 let j=q-base,ok=j<delay;return [(j%delay===delay-1)?(ok?A:R):q+1,v,0]
 }};machines.push({move,delay,M})
 }
 let plain=machines[0],slow=machines[1];
 for(let x=0;x<U;x++){let a=run(plain.M,x,N,T),b=run(slow.M,x,N,T);ck(a.accept===b.accept&&b.rows.length-a.rows.length===8,"same local result differing step cost");stats.oracleSemanticPairs++;stats.ordinaryExtraSteps+=8}
 for(let {move,delay,M} of machines){let runs=seq(U).map(x=>run(M,x,N,T));stats.originalRuns+=U;for(let x=0;x<U;x++){ck(runs[x].accept===F.has(x),"actual finite correct MCSP");stats.correctnessChecks++}
 for(let b of [3,6,9]){let L=new Map();for(let r of runs){let a=encode(r,T,b);L.set(JSON.stringify(a),a)}
 let labels=[...L.values()],hits=Array(U).fill(0),yes=0,maxSize=0,maxOwners=0,acceptedSizes=[];
 for(let a of labels){let P=prepare(a,N,T,b);ck(P,"prepare");let owners=new Set(P.segments.filter(z=>z.v[2]>z.u[2]).map(z=>z.j));if(a.end[2]<N)owners.add(-1);let size=0;
 for(let x=0;x<U;x++){let r=verify(M,x,N,T,b,a);stats.componentComparisons++;let expected=JSON.stringify(encode(runs[x],T,b))===JSON.stringify(a);ck(Boolean(r)===expected,"actual label");if(r){hits[x]++;stats.positiveReplays++;size++;ck(r.accept===F.has(x),"rectangle soundness")}}
 if(a.end[3]===A){yes++;acceptedSizes.push(size);maxSize=Math.max(maxSize,size);maxOwners=Math.max(maxOwners,owners.size)}
 }
 ck(hits.every(x=>x===1)&&acceptedSizes.reduce((a,b)=>a+b,0)===F.size,"partition exact");
 if(!move&&F.size<U)ck(yes===1&&maxOwners===1&&maxSize===F.size,"one block countercontrol");
 rows.push({N,s,move,delay,b,observedLabels:labels.length,acceptingLabels:yes,maxAcceptingRectangle:maxSize,maxInputOwners:maxOwners,acceptedSizes})
 }
 }
 }}
return {status:"PASS",scope:"actual Section65 canonical run and replay; correct length-specialized finite-control lookup machines; delay pair is cost-blind geometry control, not MMW oracle implementation",stats,rows}}
const kernel=require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true);
if(require.main===module)console.log(JSON.stringify(actualCampaign(kernel),null,2));
module.exports=()=>actualCampaign(kernel);
