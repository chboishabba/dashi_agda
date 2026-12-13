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
function originalCampaign(){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,projections:0,stalls:0,inhabited:0,recovered:0,partial:0,work:0,caps:0,pairedRecovered:0,newOnly:0,oldOnly:0};
 for(let t=0;t<1300;t++){let k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[],m=t<1000?4:5;
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(m)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),sat=false;function rec(a,B,C){if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);S.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;S.projections++;
   let d=D.defectExchange(k,T,A,p,q,z.chosen,()=>{});if(!d.debt)continue;S.stalls++;S.inhabited+=sat;
   let work=0,v=acquire(k,T,A,p,q,d.chosen,(n=1)=>work+=n),b=B.compose(k,T,A,p,q,d.chosen,()=>{},{shortest:true});ck(v.debt<=d.debt&&(!v.debt?sat:true),"original");
   S.recovered+=!v.debt;S.partial+=v.debt>0&&v.debt<d.debt;S.work+=work;S.pairedRecovered+=!b.debt;S.newOnly+=!v.debt&&!!b.debt;S.oldOnly+=!!v.debt&&!b.debt;
   let stop=Symbol(),used=0,refused=false;try{acquire(k,T,A,p,q,d.chosen,(n=1)=>{if(used+n>work-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"cap");S.caps++;
  }
 }return S;
}
module.exports={reversePath,acquire,chain,chainCampaign,flowCampaign,originalCampaign};
if(require.main===module)console.log(JSON.stringify({chain:chainCampaign(),flow:flowCampaign(),original:originalCampaign()},null,2));
