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
 let d=debt(),initialDebt=d,moves=0,paired=0,bankPeak=0,paths=0,pairs=0,bankDrops=0,nonPositivePairs=0,first=null;
 function record(path,bank,seen){
  let m=0n,delta=new Map();pay(1+path.length);
  for(const j of path){pay(4);let t=T[j],old=T[match[t[p]]][r];m|=bit(t[p]);delta.set(old,(delta.get(old)||0)-1);delta.set(t[r],(delta.get(t[r])||0)+1)}
  let changes=[...delta].filter(([,n])=>n).sort((a,b)=>{pay();return a[0]-b[0]});pay(changes.length);
  if(!changes.length)return; // No effect on any compatible disjoint residual.
  let key=String(m)+":"+changes.map(x=>x.join(",")).join(";");pay(changes.length+1);
  if(seen.has(key))return;
  if(bank.length>=limit){bankDrops++;return}
  seen.add(key);let gain=0;for(const [c,n] of changes){pay();gain+=Math.max(0,counts[c]-1)-Math.max(0,counts[c]+n-1)}
  bank.push({path:path.slice(),m,changes,gain});paths++;
 }
 function build(){
  let bank=[],seen=new Set();for(let start=0;start<k;start++){pay();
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
   pay();let a=bank[i],b=bank[j];if(a.m&b.m)continue;pairs++;let v=gainPair(a,b);if(v>g){g=v;best=[a,b]}
  }
  if(!best)break;
  if(best.length===2){paired++;if(best.every(x=>x.gain<=0))nonPositivePairs++;if(!first)first={before:match.slice(),counts:counts.slice(),a:best[0].path,b:best[1].path,ga:best[0].gain,gb:best[1].gain,g}}
  apply(best.flatMap(x=>x.path));let next=debt();ck(next===d-g&&next<d,"strict debt");d=next;moves++;
 }
 let replay=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);for(const j of match)for(let a=0;a<3;a++){pay();replay[a][T[j][a]]++}
 ck(replay[p].every(x=>x===1)&&replay[q].every(x=>x===1)&&replay[r].every((x,i)=>x===counts[i]),"original replay");
 return {chosen:match,debt:d,initialDebt,moves,paired,bankPeak,paths,pairs,bankDrops,nonPositivePairs,first};
}
function campaign(){
 let seed=3691214,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},S={sources:0,projections:0,stalls:0,inhabitedStalls:0,recovered:0,partial:0,paired:0,work:0,capChecks:0,baselineRecovered:0,baselineWork:0,both:0,newOnly:0,oldOnly:0},example=null;
 for(let t=0;t<1300;t++){let k=t<256?2:t<1000?3+rnd(2):5+rnd(2),T=[],m=t<1000?4:5;
  for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rnd(m)===0)T.push([a,b,c]);
  let A=T.map((_,i)=>i),sat=false;function rec(a,B,C){if(a===k){sat=true;return}for(const j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1))rec(a+1,B|1<<y,C|1<<z)}}rec(0,0,0);S.sources++;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){let z=D.weighted(k,T,A,p,q,Array(k).fill(0),()=>{});if(!z)continue;S.projections++;let base=D.defectExchange(k,T,A,p,q,z.chosen,()=>{});if(!base.debt)continue;S.stalls++;S.inhabitedStalls+=sat;
   let w=0,v=compose(k,T,A,p,q,base.chosen,(n=1)=>w+=n);ck(v.debt<=base.debt&&v.moves<=base.debt&&(!v.debt?sat:true),"witness/debt");
   S.recovered+=!v.debt;S.partial+=v.debt>0&&v.debt<base.debt;S.paired+=v.paired;S.work+=w;
   let bwork=0,b=D.exchange(k,T,A,p,q,base.chosen,(n=1)=>bwork+=n,4,64);S.baselineRecovered+=!b.debt;S.baselineWork+=bwork;S.both+=!v.debt&&!b.debt;S.newOnly+=!v.debt&&!!b.debt;S.oldOnly+=!!v.debt&&!b.debt;
   if(v.first&&!example)example={k,T,p,q,...v.first,endDebt:v.debt};
   let used=0,refused=false,stop=Symbol();try{compose(k,T,A,p,q,base.chosen,(n=1)=>{if(used+n>w-1)throw stop;used+=n})}catch(e){if(e!==stop)throw e;refused=true}ck(refused,"one-short cap");S.capChecks++;
  }
 }return {S,example}
}
module.exports={compose,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(),null,2));
