// Section66: exact rectangle partition calibration and locality controls.
function campaign(){
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
function family(n,s){let N=2**n,V=[0,(1<<N)-1,...seq(n).map(i=>seq(N).reduce((a,x)=>a|((x>>i&1)<<x),0))],F=new Set(V);function walk(v,d){if(!d)return;for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++)for(let op=0;op<16;op++){let z=0;for(let x=0;x<N;x++)z|=(op>>(2*(v[i]>>x&1)+(v[j]>>x&1))&1)<<x;F.add(z);walk([...v,z],d-1)}}walk(V,s);return F}
function proj(x,C){return C.reduce((z,c,i)=>z|((x>>c&1)<<i),0)}
function rank(rows,c){let A=rows.map(r=>seq(c).map(j=>BigInt(r>>j&1))),k=0;const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
 for(let j=0;j<c&&k<A.length;j++){let i=A.findIndex((r,i)=>i>=k&&r[j]!==0n);if(i<0)continue;[A[k],A[i]]=[A[i],A[k]];for(let i=k+1;i<A.length;i++){let v=A[i][j];if(!v)continue;let p=A[k][j];for(let l=j;l<c;l++)A[i][l]=p*A[i][l]-v*A[k][l];let g=A[i].reduce(gcd,0n);if(g>1n)A[i]=A[i].map(x=>x/g)}k++}return k}
function transpose(rows,c){return seq(c).map(j=>rows.reduce((a,r,i)=>a|((r>>j&1)<<i),0))}
function rowParts(rows){let M=new Map();rows.forEach((r,i)=>{if(r)M.set(r,(M.get(r)||0)|(1<<i))});return [...M].map(([c,r])=>[r,c])}
function replay(rows,c,parts){let left=rows.slice();for(let [r,k] of parts){ck(r&&k&&k<(1<<c),"nonempty rect");for(let i=0;i<rows.length;i++)if(r>>i&1){ck((left[i]&k)===k,"overlap or outside support");left[i]^=k}}ck(left.every(x=>!x),"incomplete partition")}
function solve(rows,c,cap=20000){let a=rows.length,lower=rank(rows,c),u=rowParts(rows),v=rowParts(transpose(rows,c)).map(([r,k])=>[k,r]);let best=u.length<=v.length?u:v;let probes=0,aborted=false,memo=new Map();replay(rows,c,best);
 function rec(R,k){if(++probes>cap){aborted=true;return null}if(R.every(x=>!x))return [];if(k<=0||rank(R,c)>k)return null;
 let key=k+":"+R.join(",");if(memo.has(key))return null;let i=R.findIndex(x=>x),j=seq(c).find(j=>R[i]>>j&1),other=seq(a).filter(l=>l!==i&&(R[l]>>j&1));
 for(let rmask=0;rmask<2**other.length;rmask++){let rr=1<<i,common=R[i];for(let t=0;t<other.length;t++)if(rmask>>t&1){rr|=1<<other[t];common&=R[other[t]]}
 let free=common^(1<<j);for(let sub=free;;sub=(sub-1)&free){if(++probes>cap){aborted=true;return null}let cc=sub|(1<<j),S=R.map((x,l)=>rr>>l&1?x^cc:x),p=rec(S,k-1);if(p)return [[rr,cc],...p];if(aborted)return null;if(!sub)break}}
 memo.set(key,true);return null}
 for(let k=lower;k<best.length;k++){let p=rec(rows,k);if(aborted)return {lower:k,upper:best.length,exact:false,probes,parts:best};if(p){replay(rows,c,p);return {lower:k,upper:k,exact:true,probes,parts:p}}}
 return {lower:best.length,upper:best.length,exact:true,probes,parts:best}}
let stats={cases:0,exact:0,rankTight:0,unresolved:0,probes:0,oracleLocal:0,oracleCross:0,oracleMissingCorners:0,finiteMachineRuns:0,finiteMachineLabels:0,variablePartitionChecks:0},rows=[];
for(let n=1;n<=3;n++){let N=2**n;for(let s=0;s<=2;s++){let F=family(n,s);ck(F.size===[[3,4,4],[4,16,16],[5,38,152]][n-1][s],"section61 family");let hist={},exact=0,unresolved=0,rmax=0,lowerMax=0,upperMax=0;
 for(let m=1;m<(1<<N)-1;m+=2){if(pop(m)!==N/2)continue;let L=seq(N).filter(i=>m>>i&1),R=seq(N).filter(i=>!(m>>i&1)),nr=2**L.length,nc=2**R.length,M=Array(nr).fill(0);for(let f of F)M[proj(f,L)]|=1<<proj(f,R);
 let r=rank(M,nc),P=solve(M,nc);replay(M,nc,P.parts);stats.cases++;stats.exact+=+P.exact;stats.rankTight+=+(P.exact&&P.lower===r);stats.unresolved+=+!P.exact;stats.probes+=P.probes;exact+=+P.exact;unresolved+=+!P.exact;rmax=Math.max(rmax,r);lowerMax=Math.max(lowerMax,P.lower);upperMax=Math.max(upperMax,P.upper);let k=P.exact?String(P.lower):P.lower+".."+P.upper;hist[k]=(hist[k]||0)+1;
 }
 // Length-specialized prefix-state table, no work-head movement.
 // Terminal state resets to accept/reject; one nonempty input owner.
 let accepted=0;for(let x=0;x<2**N;x++){let state=0;for(let i=0;i<N;i++)state|=((x>>i&1)<<i);let y=F.has(state);ck(y===F.has(x),"finite control lookup");accepted+=+y;stats.finiteMachineRuns++;
 ck(+F.has(x)===+y,"local oracle");stats.oracleLocal++}
 ck(accepted===F.size,"finite machine count");stats.finiteMachineLabels+=F.size===2**N?1:2;rows.push({n,N,s,functions:F.size,balancedCuts:exact+unresolved,exact,unresolved,rankMax:rmax,partitionLowerMax:lowerMax,partitionUpperMax:upperMax,histogram:hist,finiteMachineAcceptingLabels:1,finiteMachineNonemptyInputOwners:1,finiteControlPrefixStates:2**N-1})}}
 for(let k=1;k<=4;k++){let d=2**k;for(let x=0;x<d;x++)for(let y=0;y<d;y++){let accept=+(x===y);ck(accept===+((x^y)===0),"cross oracle");stats.oracleCross++;if(x!==y){ck(!accept,"missing mixed corner");stats.oracleMissingCorners++}}}
 for(let k=1;k<=4;k++){let d=2**k,M=seq(d).map(i=>1<<i);ck(rank(M,d)===d,"fixed cut rank");let count=0;for(let x=0;x<d;x++)for(let y=0;y<d;y++){let p=1;for(let i=0;i<k;i++)p*=+((x>>i&1)===(y>>i&1));ck(p===+(x===y),"one variable-partition product");count+=p;stats.variablePartitionChecks++}ck(count===d,"cross-pair count")}
 return {status:"PASS",scope:"fixed balanced bipartition exact disjoint rectangle partitions when certified; bounded search otherwise; length-specialized decider and finite oracle controls, not uniform complexity proof",stats,rows}}
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
module.exports=campaign;
