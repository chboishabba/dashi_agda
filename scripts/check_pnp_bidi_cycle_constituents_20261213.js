// BIDI signed residual composition over original alternating owner cycles.
// Donors: defectExchange/exchange, original constituent transport, LILA alias.
// Optional bounded witness producer; no global EMPTY authority.
"use strict";
const D=require("./check_pnp_joint_matching_dual_20261212.js");
const ck=(x,m)=>{if(!x)throw Error(m)},bit=i=>1n<<BigInt(i);
function compose(k,T,A,p,q,initial,pay,options={}){
 const r=3-p-q,limit=options.bank??128,maxLen=options.length??6;
 ck(Number.isSafeInteger(limit)&&limit>=1&&limit<=1024&&Number.isSafeInteger(maxLen)&&maxLen>=1&&maxLen<=8,"bank cap");
 const match=Array(k).fill(-1),owner=Array(k).fill(-1),counts=Array(k).fill(0),adj=Array.from({length:k},()=>[]),active=new Set(A);pay(4*k+A.length);
 for(const j of initial){pay();let t=T[j];ck(active.has(j)&&match[t[p]]<0&&owner[t[q]]<0,"initial pair");match[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 ck(!match.includes(-1)&&!owner.includes(-1),"pair completeness");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 function debt(){pay(k);return counts.reduce((s,c)=>s+Math.max(0,c-1),0)}
 let d=debt(),initialDebt=d,moves=0,paired=0,bankPeak=0,paths=0,pairs=0,bankDrops=0,nonPositivePairs=0,uniqueCycles=0,first=null;
 function record(path,bank,seen){
  let m=0n,delta=new Map();pay(1+path.length);
  for(const j of path){pay(4);let t=T[j],old=T[match[t[p]]][r];m|=bit(t[p]);delta.set(old,(delta.get(old)||0)-1);delta.set(t[r],(delta.get(t[r])||0)+1)}
  let changes=[...delta].filter(([,n])=>n).sort((a,b)=>{pay();return a[0]-b[0]});pay(changes.length);
  if(!changes.length)return; // No effect on any compatible disjoint residual.
  let key=String(m)+":"+changes.map(x=>x.join(",")).join(";");pay(changes.length+1);
  if(seen.has(key))return;
  if(bank.length>=limit){bankDrops++;return}
  seen.add(key);let gain=0;for(const [c,n] of changes){pay();gain+=Math.max(0,counts[c]-1)-Math.max(0,counts[c]+n-1)}
  let pos=0n,neg=0n;for(const [c,n] of changes){pay();if(n>0)pos|=bit(c);else neg|=bit(c)}
  bank.push({path:path.slice(),m,changes,gain,pos,neg});paths++;
 }
 function build(){
  let bank=[],seen=new Set();
  if(options.shortest){
   const skip=new Set();
   if(options.unique!==false){
    // A cycle of vertices with exactly ONE nonmatching original edge
    // has the same unique closure from every anchor. Acquire once.
    const single=Array(k).fill(-1),done=new Uint8Array(k);pay(2*k);
    for(let a=0;a<k;a++){let n=0,j0=-1;for(const j of adj[a]){pay();if(j!==match[a]){n++;j0=j}}if(n===1)single[a]=j0}
    for(let a=0;a<k;a++){pay();if(done[a]||single[a]<0)continue;let stack=[],at=new Map(),v=a;
     while(single[v]>=0&&!done[v]&&!at.has(v)){pay();at.set(v,stack.length);stack.push(v);v=owner[T[single[v]][q]]}
     if(at.has(v)){let cyc=stack.slice(at.get(v));pay(cyc.length);record(cyc.map(x=>single[x]),bank,seen);uniqueCycles++;for(const x of cyc){pay();skip.add(x)}}
     for(const x of stack){pay();done[x]=1}
    }
   }
   // One shortest original owner closure per anchored alternative.
   // The anchor and exact source edge identities survive the BFS.
   for(let a=0;a<k;a++)for(const j of adj[a]){
    pay();if(j===match[a]||skip.has(a))continue;
    const start=owner[T[j][q]],Q=[start],prev=new Map([[start,null]]);
    for(let h=0;h<Q.length&&!prev.has(a);h++)for(const v of adj[Q[h]]){
     pay();const next=owner[T[v][q]];if(prev.has(next))continue;prev.set(next,[Q[h],v]);Q.push(next);if(next===a)break;
    }
    if(!prev.has(a))continue;
    const back=[];for(let x=a;x!==start;){pay();const [u,v]=prev.get(x);back.push(v);x=u}
    record([j,...back.reverse()],bank,seen);
   }
   bankPeak=Math.max(bankPeak,bank.length);return bank;
  }
  for(let start=0;start<k;start++){pay();
   function walk(a,path,mask){
    for(const j of adj[a]){pay();if(j===match[a])continue;let next=owner[T[j][q]];
     if(next===start){record([...path,j],bank,seen);continue}
     if(path.length+1<maxLen&&next>start&&!(mask&bit(next)))walk(next,[...path,j],mask|bit(next))
    }
   }walk(start,[],bit(start))
  }bankPeak=Math.max(bankPeak,bank.length);return bank;
 }
 function gainPair(a,b){
  // BIDI residual join: sum deltas FIRST, evaluate nonlinear debt once.
  let i=0,j=0,g=0;while(i<a.changes.length||j<b.changes.length){pay();let x=a.changes[i],y=b.changes[j],c,n;
   if(!y||x&&x[0]<y[0]){[c,n]=x;i++}else if(!x||y[0]<x[0]){[c,n]=y;j++}else{c=x[0];n=x[1]+y[1];i++;j++}
   g+=Math.max(0,counts[c]-1)-Math.max(0,counts[c]+n-1)
  }return g
 }
 function apply(path){
  let left=new Set(),old=new Set(),next=new Set();for(const j of path){pay();let t=T[j];ck(active.has(j)&&!left.has(t[p]),"unique owner");left.add(t[p]);old.add(T[match[t[p]]][q]);next.add(t[q])}
  ck(next.size===left.size&&[...next].every(x=>old.has(x)),"closed operation");pay(left.size);
  for(const j of path){pay();counts[T[match[T[j][p]]][r]]--}
  for(const j of path){pay();let t=T[j];match[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 }
 while(d){
  let bank=build(),best=null,g=0;
  for(const a of bank){pay();if(a.gain>g){best=[a];g=a.gain}}
  // Prefer single productive moves; only compose on a strict stall.
  if(!best)for(let i=0;i<bank.length;i++)for(let j=i+1;j<bank.length;j++){
   pay();let a=bank[i],b=bank[j];if(a.m&b.m)continue;if(options.prune!==false&&!((a.pos&b.neg)|(a.neg&b.pos)))continue;pairs++;let v=gainPair(a,b);if(v>g){g=v;best=[a,b]}
  }
  if(!best)break;
  if(best.length===2){paired++;if(best.every(x=>x.gain<=0))nonPositivePairs++;if(!first)first={before:match.slice(),counts:counts.slice(),a:best[0].path,b:best[1].path,ga:best[0].gain,gb:best[1].gain,g}}
  apply(best.flatMap(x=>x.path));let next=debt();ck(next===d-g&&next<d,"strict debt");d=next;moves++;
 }
 let replay=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);for(const j of match)for(let a=0;a<3;a++){pay();replay[a][T[j][a]]++}
 ck(replay[p].every(x=>x===1)&&replay[q].every(x=>x===1)&&replay[r].every((x,i)=>x===counts[i]),"original replay");
 return {chosen:match,debt:d,initialDebt,moves,paired,bankPeak,paths,pairs,bankDrops,nonPositivePairs,uniqueCycles,first};
}
function campaign(options={}){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,projections:0,stalls:0,inhabitedStalls:0,recovered:0,partial:0,paired:0,work:0,capChecks:0,baselineRecovered:0,baselineWork:0,both:0,newOnly:0,oldOnly:0},example=null;
 for(let t=0;t<1300;t++){let k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[],m=t<1000?4:5;
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(m)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),sat=false;function rec(a,B,C){if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);S.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;S.projections++;let base=D.defectExchange(k,T,A,p,q,z.chosen,()=>{});if(!base.debt)continue;S.stalls++;S.inhabitedStalls+=sat;
   let w=0,v=compose(k,T,A,p,q,base.chosen,(n=1)=>w+=n,options);ck(v.debt<=base.debt&&v.moves<=base.debt&&(!v.debt?sat:true),"witness/debt");
   S.recovered+=!v.debt;S.partial+=v.debt>0&&v.debt<base.debt;S.paired+=v.paired;S.work+=w;
   let bwork=0,b=D.exchange(k,T,A,p,q,base.chosen,(n=1)=>bwork+=n,4,64);S.baselineRecovered+=!b.debt;S.baselineWork+=bwork;S.both+=!v.debt&&!b.debt;S.newOnly+=!v.debt&&!!b.debt;S.oldOnly+=!!v.debt&&!b.debt;
   if(v.first&&!example)example={k,T,p,q,...v.first,endDebt:v.debt};
   let used=0,refused=false,stop=Symbol();try{compose(k,T,A,p,q,base.chosen,(n=1)=>{if(used+n>w-1)throw stop;used+=n},options)}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"one-short cap");S.capChecks++;
  }
 }return {S,example}
}
// A pair of long independent owner cycles. Both alone merely move a
// colour defect; jointly they transport one excess to the missing colour.
function longPair(m){
 let k=2*m,T=[],initial=[];for(let a=0;a<k;a++){
  let c=a===k-1?0:a,group=a<m?0:m,next=group+(a-group+1)%m;
  initial.push(T.length);T.push([a,a,c]);T.push([a,next,a===0?m:a===m?k-1:c]);
 }return {k,T,initial,A:T.map((_,i)=>i)}
}
function longCampaign(){
 let rows=[];for(let m of [5,8,16,32,64]){
  let {k,T,A,initial}=longPair(m),work=0,defectWork=0,oldWork=0;
  let d=D.defectExchange(k,T,A,0,1,initial,(n=1)=>defectWork+=n),o=D.exchange(k,T,A,0,1,initial,(n=1)=>oldWork+=n,4,64);
  let z=compose(k,T,A,0,1,d.chosen,(n=1)=>work+=n,{shortest:true});
  let naiveWork=0,v=compose(k,T,A,0,1,d.chosen,(n=1)=>naiveWork+=n,{shortest:true,unique:false});ck(v.debt===z.debt,"unique owner equivalence");
  ck(d.debt===1&&o.debt===1&&!z.debt&&z.moves===1&&z.paired===1&&z.first.ga===0&&z.first.gb===0&&z.first.a.length===m&&z.first.b.length===m,"long paired closure");
  let used=0,refused=false,stop=Symbol();try{compose(k,T,A,0,1,d.chosen,(n=1)=>{if(used+n>work-1)throw stop;used+=n},{shortest:true})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"long cap");
  rows.push({k,m,defectWork,oldWork,work,naiveWork,uniqueCycles:z.uniqueCycles,bank:z.bankPeak,pairs:z.pairs,oldDebt:o.debt,defectDebt:d.debt,newDebt:z.debt})
 }return rows;
}
function hingeCampaign(){
 let checks=0,synergies=0;
 for(let c=0;c<=12;c++)for(let a=-c;a<=12;a++)for(let b=-c;b<=12;b++){
  if(c+a+b<0)continue;let f=x=>Math.max(0,x-1),g=f(c)-f(c+a+b),g1=f(c)-f(c+a),g2=f(c)-f(c+b);
  if(a*b>=0)ck(g<=g1+g2,"same-sign hinge");
  if(g>g1+g2){ck(a*b<0,"opposite sign necessary");synergies++}checks++;
 }return {checks,synergies};
}
function rootCampaign(O,L){
 const dense=[],long=[];
 function check(n,F){let row={};for(const bidi of [false,true]){
   const z=O.originalWitness(n,F,80000000,L,{rootAfter:1,rootExchange:{cap:200000,length:4,plateau:64,defect:true,bidi},maxRows:0,period:1,probes:1,retain:0});
   ck(z.status==="WITNESS"&&F.every(c=>c.some(l=>z.witness[Math.abs(l)-1]===Number(l>0))),"original CNF replay");
   row[bidi?"bidi":"base"]={work:z.work,nodes:z.nodes??null};
  }return row}
 for(const a of O.fixtureSources()){let r=check(a.n,a.F);ck(r.base.nodes===1&&r.bidi.nodes===1,"dense root");dense.push({k:a.k,t:a.t,...r})}
 for(const m of [5,8,16,32,64]){const a=longPair(m),n=a.T.length+1,rs=Array.from({length:3*a.k},()=>[]);
  for(let j=0;j<a.T.length;j++)for(let q=0;q<3;q++)rs[q*a.k+a.T[j][q]].push(j+2);
  let F=[[1]];for(const R of rs){let c=[-1,...R];F.push(c);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-c[i],-c[j]])}
  long.push({m,...check(n,F)})
 }return {dense,long}
}
module.exports={compose,campaign,longPair,longCampaign,hingeCampaign,rootCampaign};
if(require.main===module)console.log(JSON.stringify({short:campaign(),shortest:campaign({shortest:true}),unpruned:campaign({prune:false}),long:longCampaign(),hinge:hingeCampaign(),root:rootCampaign(require("./check_pnp_owner_partition_repair_20261210.js"),require("./check_pnp_ndim_boundary_fabric_20261210.js"))},null,2));
