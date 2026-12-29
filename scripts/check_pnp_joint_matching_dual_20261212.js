'use strict';
// Classical assignment duality and reduced-cost filtering; Johl Brown/DASHI research direction, agent-assisted. Original positive tripartite incidence only.
function weighted(k,T,A,p,q,w,pay,edgeCost=null){
 const cost=j=>edgeCost===null?w[T[j][3-p-q]]:edgeCost(j);
 const r=3-p-q,I=1e8,C=Array.from({length:k},()=>Array(k).fill(I)),id=Array.from({length:k},()=>Array(k).fill(-1));pay(2*k*k);
 for(const j of A){pay();let t=T[j],a=t[p],b=t[q];let c=cost(j);if(c<C[a][b]){C[a][b]=c;id[a][b]=j}}
 let u=Array(k+1).fill(0),v=u.slice(),m=u.slice(),way=u.slice();pay(4*(k+1));
 for(let i=1;i<=k;i++){m[0]=i;let j0=0,M=Array(k+1).fill(I),used=Array(k+1).fill(false);pay(2*(k+1));
 do{used[j0]=true;let a=m[j0],d=I,j1=0;for(let j=1;j<=k;j++){pay();if(used[j])continue;if(C[a-1][j-1]<I){let c=C[a-1][j-1]-u[a]-v[j];if(c<M[j]){M[j]=c;way[j]=j0}}if(M[j]<d){d=M[j];j1=j}}if(!j1)return null;
 for(let j=0;j<=k;j++){pay();if(used[j]){u[m[j]]+=d;v[j]-=d}else if(M[j]<I)M[j]-=d}j0=j1;
 }while(m[j0]);do{pay();let j=way[j0];m[j0]=m[j];j0=j}while(j0)}
 let chosen=[],counts=Array(k).fill(0),value=0,dual=0;for(let j=1;j<=k;j++){pay();let t=id[m[j]-1][j-1];if(t<0)throw Error("missing");chosen.push(t);counts[T[t][r]]++;value+=cost(t);dual+=u[j]+v[j]}if(value!==dual)throw Error("dual");
 let slack=new Map();for(let j of A){pay();let t=T[j],s=cost(j)-u[t[p]+1]-v[t[q]+1];if(s<0)throw Error("dual infeasible");slack.set(j,s)}
 return {chosen,counts,value,u:u.slice(1),v:v.slice(1),slack};
}
function solve(k,T,rounds=12,cap=8e7){
 let work=0,calls=0,drops=0,certs=[],A=T.map((_,i)=>i);
 const pay=(n=1)=>{if(work+n>cap)throw Error("cap");work+=n},out=(status,extra={})=>({status,work,calls,drops,active:A.length,certs,...extra});
 try{if(!Number.isSafeInteger(k)||k<1||T.some(t=>t.length!==3||t.some(x=>!Number.isInteger(x)||x<0||x>=k)))throw Error("input");pay(1+4*T.length);
 for(let pass=0;pass<rounds;pass++){let changed=false;for(const [p,q] of [[0,1],[0,2],[1,2]]){let w=Array(k).fill(0),seen=new Set();pay(k);
 for(let it=0;it<Math.min(k+3,12);it++){let key=w.join(",");pay(k);if(seen.has(key))break;seen.add(key);calls++;let z=weighted(k,T,A,p,q,w,pay);if(!z)return out("UNKNOWN",{reason:"pair matching failure; no published receipt"});
 let target=w.reduce((a,b)=>a+b,0);pay(k);if(z.value>target){certs.push({p,q,w:w.slice(),u:z.u,v:z.v,target,value:z.value,drop:[]});return out("EMPTY",{reason:"joint dual"})}
 if(z.counts.every(c=>c===1)){let cnt=Array.from({length:3},()=>Array(k).fill(0));for(let j of z.chosen)for(let a=0;a<3;a++){pay();cnt[a][T[j][a]]++}if(cnt.some(a=>a.some(c=>c!==1)))throw Error("replay");return out("WITNESS",{witness:z.chosen})}
 if(z.value===target){let drop=A.filter(j=>{pay();return z.slack.get(j)>0});if(drop.length){let bad=new Set(drop);certs.push({p,q,w:w.slice(),u:z.u,v:z.v,target,value:z.value,drop});A=A.filter(j=>{pay();return !bad.has(j)});drops+=drop.length;changed=true}}
 w=w.map((x,i)=>{pay();return x+z.counts[i]-1});
 }}if(!changed)break}return out("UNKNOWN");
 }catch(e){if(["input","cap"].includes(e.message))return out("UNKNOWN",{reason:e.message});throw e}
}
function campaign(){
 let seed=369167;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)},ck=(x,m)=>{if(!x)throw Error(m)};
 let probes=0,solutions=0,strict=0,empty=0,witness=0,unknown=0,control=null;
 for(let t=0;t<1000;t++){let k=t<256?2:3+rng(2),T=[];for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(t<256?(t>>(a*4+b*2+c))&1:rng(5)===0)T.push([a,b,c]);
 let A=T.map((_,i)=>i),all=[];function rec(a,B,C,S){if(a===k){all.push(S.slice());return}for(let j of A){let [x,y,z]=T[j];if(x===a&&!(B>>y&1)&&!(C>>z&1)){S.push(j);rec(a+1,B|1<<y,C|1<<z,S);S.pop()}}}rec(0,0,0,[]);solutions+=all.length;
 for(let p=0;p<2;p++)for(let q=p+1;q<3;q++){let r=3-p-q,w=Array.from({length:k},()=>rng(7)-3),min=Infinity;function f(a,B,v){if(a===k){min=Math.min(min,v);return}for(let x of T)if(x[p]===a&&!(B>>x[q]&1))f(a+1,B|1<<x[q],v+w[x[r]])}f(0,0,0);let z=weighted(k,T,A,p,q,w,()=>{});ck((z?z.value:Infinity)===min,"weighted differential");probes++}
 let z=solve(k,T);ck(z.status!=="EMPTY"||!all.length,"false empty");ck(z.status!=="WITNESS"||all.length,"false witness");
 let live=new Set(A);for(let c of z.certs){let r=3-c.p-c.q;ck(c.u.reduce((a,b)=>a+b,0)+c.v.reduce((a,b)=>a+b,0)===c.value,"dual");ck(c.w.reduce((a,b)=>a+b,0)===c.target,"target");for(let j of live)ck(c.w[T[j][r]]>=c.u[T[j][c.p]]+c.v[T[j][c.q]],"original dual");if(c.drop.length)ck(c.value===c.target,"tight");else ck(c.value>c.target,"contradiction");for(let j of c.drop){ck(live.has(j)&&c.w[T[j][r]]>c.u[T[j][c.p]]+c.v[T[j][c.q]],"drop");ck(all.every(a=>!a.includes(j)),"lost witness");live.delete(j)}}
 if(z.drops)strict++;if(z.status==="EMPTY")empty++;else if(z.status==="WITNESS")witness++;else unknown++;
 // Independent fixed-point of exact pair projection support on small source.
 if(!control&&z.status==="EMPTY"){let live=A.slice(),change=true;while(change){let drop=new Set();for(let p=0;p<2;p++)for(let q=p+1;q<3;q++){let sup=new Set();function f(a,B,S){if(a===k){for(let j of S)sup.add(j);return}for(let j of live)if(T[j][p]===a&&!(B>>T[j][q]&1)){S.push(j);f(a+1,B|1<<T[j][q],S);S.pop()}}f(0,0,[]);for(let j of live)if(!sup.has(j))drop.add(j)}change=drop.size>0;live=live.filter(j=>!drop.has(j))}
 if(live.length){let R=live.map(j=>T[j]),y=solve(k,R);if(y.status==="EMPTY")control={k,T:R,result:y}}
 }
 }
 let dense=[];seed=1342026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 for(let k of [40,48,64])for(let t=0;t<2;t++){let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};for(let i=0;i<k;i++)add([i,i,i]);while(T.length<6*k)add([rnd(k),rnd(k),rnd(k)]);for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}let z=solve(k,T);dense.push({k,t,status:z.status,work:z.work,calls:z.calls,drops:z.drops,active:z.active})}
 return {small:1000,probes,solutions,strict,empty,witness,unknown,control,dense};
}
function denseAudit(weighted,solve){
 let seed=1342026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};const sources=[];
 for(let k of [40,48,64])for(let t=0;t<2;t++){let T=[],seen=new Set(),add=c=>{let key=c.join(",");if(!seen.has(key)){seen.add(key);T.push(c)}};for(let i=0;i<k;i++)add([i,k+i,2*k+i]);while(T.length<6*k)add([rnd(k),k+rnd(k),2*k+rnd(k)]);for(let i=T.length-1;i>0;i--){let j=rnd(i+1);[T[i],T[j]]=[T[j],T[i]]}sources.push({k,t,T})}
 let gseed=36912026;const g=n=>{gseed=(Math.imul(gseed,1664525)+1013904223)>>>0;return Math.floor(gseed/4294967296*n)};
 const results=[];let replays=0,baseWins=0,weightedWins=0,originalBase=0,originalJoint=0;
 for(const {k,t,T} of sources){
  const C=Array.from({length:3*k},()=>[]);for(let j=0;j<T.length;j++)for(let r of T[j])C[r].push(j+1);
  // Same original positive exact-one CNF (selector forced true).
  const F=[[1]];for(let row of C){F.push([-1,...row.map(v=>v+1)]);for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++)F.push([-1,-row[i]-1,-row[j]-1])}
  function verify(w){const selected=new Set([1,...w.map(j=>j+2)]);if(w.length!==k||new Set(w).size!==k||!F.every(c=>c.some(l=>l>0?selected.has(l):!selected.has(-l))))throw Error("original CNF replay");replays++}
  for(let gauge=0;gauge<=12;gauge++){
   const perms=Array.from({length:3},()=>Array.from({length:k},(_,i)=>i));
   if(gauge)for(let P of perms)for(let i=k-1;i>0;i--){let j=g(i+1);[P[i],P[j]]=[P[j],P[i]]}
   const U=T.map(c=>c.map((r,i)=>perms[i][r-i*k]));
   let bw=null,work=0;for(let [p,q] of [[0,1],[0,2],[1,2]]){let z=weighted(k,U,U.map((_,j)=>j),p,q,Array(k).fill(0),n=>{work+=n??1});if(z&&z.counts.every(x=>x===1)){bw=z.chosen;verify(bw);break}}
   const z=solve(k,U);if(z.status==="WITNESS")verify(z.witness);if(bw&&z.status!=="WITNESS")throw Error("lost baseline");
   if(gauge){baseWins+=Number(!!bw);weightedWins+=Number(z.status==="WITNESS")}else{originalBase+=Number(!!bw);originalJoint+=Number(z.status==="WITNESS")}
   results.push({k,t,gauge,base:!!bw,baseWork:work,joint:z.status,jointWork:z.work,calls:z.calls,drops:z.drops,clauses:F.length});
  }
 }
 return {results,baseWins,weightedWins,originalBase,originalJoint,replays};
}
function capacity(k,T,cap=8e7){
 let work=0,calls=0,A=T.map((_,i)=>i),certs=[];
 const pay=(n=1)=>{if(work+n>cap)throw Error("cap");work+=n},out=(status,extra={})=>({status,work,calls,certs,...extra});
 try{
  if(!Number.isSafeInteger(k)||k<1||T.some(t=>t.length!==3||t.some(x=>!Number.isInteger(x)||x<0||x>=k)))return out("UNKNOWN",{reason:"input"});
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   const r=3-p-q,post=Array.from({length:k},()=>new Set()),groups=new Map();
   for(const j of A){pay();let t=T[j];post[t[r]].add(t[p]*k+t[q])}
   for(let c=0;c<k;c++){let s=[...post[c]].sort((a,b)=>{pay();return a-b});pay(1+s.length);let key=s.join(",");if(!groups.has(key))groups.set(key,[]);groups.get(key).push(c)}
   for(const G of groups.values()){
    // A repeated source posting signature, not a supplied special subset.
    if(G.length<2||G.length===k)continue;
    for(let sign of [-1,1]){const w=Array(k).fill(0);pay(k);for(let c of G)w[c]=sign;calls++;const z=weighted(k,T,A,p,q,w,pay);if(!z)return out("UNKNOWN",{reason:"pair matching; no receipt"});
     const target=sign*G.length;
     if(z.value>target){const c={p,q,w,u:z.u,v:z.v,target,value:z.value,drop:[]};certs.push(c);return out("EMPTY",{reason:"joint capacity",group:G})}
     if(z.value===target){const drop=A.filter(j=>{pay();return z.slack.get(j)>0});if(drop.length){certs.push({p,q,w,u:z.u,v:z.v,target,value:z.value,drop});const bad=new Set(drop);A=A.filter(j=>{pay();return !bad.has(j)})}}
    }
   }
  }
  return out("RESIDUAL",{active:A});
 }catch(e){if(e.message==="cap")return out("UNKNOWN",{reason:"cap"});throw e}
}
function capacityCampaign(weighted,capacity){
 const results=[];let seed=369850;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let k of [5,8,12,16]){const s=Math.floor((k-1)/2);for(let gauge=0;gauge<4;gauge++){
  const P=Array.from({length:3},()=>Array.from({length:k},(_,i)=>i));
  if(gauge)for(let p of P)for(let i=k-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]]}
  const T=[];for(let a=0;a<k;a++)for(let b=0;b<k;b++)for(let c=0;c<k;c++)if(Number(a<s)+Number(b<s)+Number(c<s)<=1)T.push([P[0][a],P[1][b],P[2][c]]);
  // Independently force every distinct projected pair and find a matching.
  let pairChecks=0;
  for(const [p,q] of [[0,1],[0,2],[1,2]]){
   const E=new Map();for(let j=0;j<T.length;j++){let t=T[j];E.set(t[p]*k+t[q],j)}
   for(const j of E.values()){
    let t=T[j],r=3-p-q,remaining=T.filter(x=>x[p]!==t[p]&&x[q]!==t[q]).map(x=>x.map((v,i)=>i===p?v-Number(v>t[p]):i===q?v-Number(v>t[q]):Math.min(v,k-2)));
    // Third coordinate irrelevant to zero-weight pair matching.
    let z=weighted(k-1,remaining,remaining.map((_,i)=>i),p,q,Array(k-1).fill(0),()=>{});if(!z)throw Error("pair support");pairChecks++;
   }
  }
  const z=capacity(k,T);if(z.status!=="EMPTY")throw Error("capacity "+JSON.stringify(z));
  let live=T.map((_,i)=>i);
  for(const c of z.certs){const r=3-c.p-c.q;if(c.u.reduce((a,b)=>a+b,0)+c.v.reduce((a,b)=>a+b,0)!==c.value||c.w.reduce((a,b)=>a+b,0)!==c.target)throw Error("dual sum");for(let j of live){let t=T[j];if(c.w[t[r]]<c.u[t[c.p]]+c.v[t[c.q]])throw Error("dual");}if(c.drop.length){if(c.value!==c.target)throw Error("tight");for(let j of c.drop){let t=T[j];if(c.w[t[r]]<=c.u[t[c.p]]+c.v[t[c.q]])throw Error("slack");}let D=new Set(c.drop);live=live.filter(j=>!D.has(j));}else if(c.value<=c.target)throw Error("not empty")}
  results.push({k,s,gauge,columns:T.length,pairChecks,work:z.work,calls:z.calls,target:z.certs.at(-1).target,value:z.certs.at(-1).value});
 }}
 return results;
}
if(require.main===module)console.log(JSON.stringify({...campaign(),audit:denseAudit(weighted,solve),capacity:capacityCampaign(weighted,capacity)},null,2));

// Classical alternating-cycle exchange on a retained bipartite matching.
// Strict third-colour excess descent; no universal improving-cycle claim.
function exchange(k,T,A,p,q,initial,pay,maxLen=4,plateauLimit=0){
 if(!Number.isSafeInteger(maxLen)||maxLen<1||maxLen>4)throw RangeError("exchange length");
 if(!Number.isSafeInteger(plateauLimit)||plateauLimit<0||plateauLimit>64)throw RangeError("plateau limit");
 const r=3-p-q,match=Array(k).fill(-1),owner=Array(k).fill(-1),counts=Array(k).fill(0),adj=Array.from({length:k},()=>[]);pay(4*k);
 for(const j of initial){pay();let t=T[j];if(match[t[p]]!==-1||owner[t[q]]!==-1)throw Error("initial matching");match[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 if(match.includes(-1)||owner.includes(-1))throw Error("incomplete matching");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 const debt=()=>counts.reduce((a,c)=>a+Math.max(0,c-1),0);
 let D=debt(),moves=0,tries=0,neutralMoves=0,neutralProbes=0;pay(k);
 const initialDebt=D;
 function search(collect=false){
  let best=null,bestGain=0,neutral=[];
  function consider(path){
   let delta=new Map();pay(1+path.length*3);
   for(const j of path){let t=T[j],old=T[match[t[p]]][r],z=t[r];delta.set(old,(delta.get(old)||0)-1);delta.set(z,(delta.get(z)||0)+1)}
   let gain=0;for(const [v,d] of delta){pay();gain+=Math.max(0,counts[v]-1)-Math.max(0,counts[v]+d-1)}
   tries++;if(gain>bestGain){bestGain=gain;best=path.slice()}
   if(collect&&gain===0&&neutral.length<plateauLimit){pay(path.length);neutral.push(path.slice())}
  }
  // Only improving cycles can have an old excess colour. Each path
  // transports the original right owner of its next left vertex.
  for(let start=0;start<k;start++){
   pay();if(!collect&&counts[T[match[start]][r]]<=1)continue;
   function walk(a,path,seen){
    for(const j of adj[a]){
     pay();if(j===match[a])continue;
     let next=owner[T[j][q]];if(next===start){consider([...path,j]);continue}
     if(path.length+1<maxLen&&!seen.has(next)&&(!collect||next>=start)){seen.add(next);walk(next,[...path,j],seen);seen.delete(next)}
    }
   }
   walk(start,[],new Set([start]));
  }
  return {best,gain:bestGain,neutral};
 }
 function apply(path){
  let old=[];for(const j of path){pay();let v=match[T[j][p]];old.push(v);counts[T[v][r]]--}
  for(const j of path){pay();const t=T[j];match[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
  return old
 }
 while(D){
  let z=search();
  if(!z.best&&plateauLimit){
   const options=search(true).neutral;
   for(const neutral of options){
    neutralProbes++;const inverse=apply(neutral);
    pay(k);if(debt()!==D)throw Error("neutral exchange debt");
    z=search();
    if(z.best){neutralMoves++;break}
    apply(inverse);pay(k);if(debt()!==D)throw Error("neutral rollback debt")
   }
  }
  if(!z.best)break;
  apply(z.best);D-=z.gain;moves++;pay(k);if(D!==debt())throw Error("debt");
 }
 const check=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);
 for(const j of match)for(let a=0;a<3;a++){pay();check[a][T[j][a]]++}
 if(check[p].some(x=>x!==1)||check[q].some(x=>x!==1)||check[r].some((x,i)=>x!==counts[i]))throw Error("exchange replay");
 return {chosen:match,counts,debt:D,initialDebt,moves,tries,neutralMoves,neutralProbes};
}
function defectExchange(k,T,A,p,q,initial,pay){
 const r=3-p-q,match=Array(k).fill(-1),owner=Array(k).fill(-1),counts=Array(k).fill(0),adj=Array.from({length:k},()=>[]);pay(4*k);
 for(const j of initial){pay();const t=T[j];if(match[t[p]]>=0||owner[t[q]]>=0)throw Error("initial pair");match[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 if(match.includes(-1)||owner.includes(-1))throw Error("incomplete pair");
 for(const j of A){pay();adj[T[j][p]].push(j)}
 const debt=()=>{pay(k);return counts.reduce((s,c)=>s+Math.max(0,c-1),0)};
 let D=debt(),initialDebt=D,moves=0,recolourMoves=0,longMoves=0,maxLength=0,probes=0,fixedPairBarrier=null;
 function apply(path){
  pay(1+path.length);const left=new Set(),oldRight=new Set(),newRight=new Set();
  for(const j of path){pay();const t=T[j],a=t[p];if(left.has(a))throw Error("duplicate left");left.add(a);oldRight.add(T[match[a]][q]);newRight.add(t[q]);}
  if(newRight.size!==left.size||[...newRight].some(v=>!oldRight.has(v)))throw Error("pair closure");
  for(const j of path){pay();counts[T[match[T[j][p]]][r]]--}
  for(const j of path){pay();const t=T[j];match[t[p]]=j;owner[t[q]]=t[p];counts[t[r]]++}
 }
 while(D){
  // Collapse the exact fixed-pair colour relation into a directed
  // transfer graph. A simple colour path uses distinct original slots
  // because its departing colours are distinct.
  const arcs=Array.from({length:k},()=>[]);pay(k);
  for(let a=0;a<k;a++){pay();const t=T[match[a]];for(const j of adj[a]){pay();const u=T[j];if(u[q]===t[q]&&u[r]!==t[r])arcs[t[r]].push(j)}}
  const queue=[],prev=new Map();for(let c=0;c<k;c++){pay();if(counts[c]>1){queue.push(c);prev.set(c,null)}}
  let end=-1;
  for(let h=0;h<queue.length&&end<0;h++)for(const j of arcs[queue[h]]){pay();const c=T[j][r];if(prev.has(c))continue;prev.set(c,[queue[h],j]);if(!counts[c]){end=c;break}queue.push(c)}
  let path=null;
  if(end>=0){path=[];while(prev.get(end)!==null){pay();const [c,j]=prev.get(end);path.push(j);end=c}path.reverse();recolourMoves++}
  else{
   // No transfer reaches a missing colour. The reachable colour set
   // is a Hall obstruction for THIS fixed pair matching, not the source.
   const colours=[...prev.keys()],slots=[];pay(1+colours.length);
   for(let a=0;a<k;a++){pay();const t=T[match[a]];if(!prev.has(t[r]))continue;slots.push(a);for(const j of adj[a]){pay();if(T[j][q]===t[q]&&!prev.has(T[j][r]))throw Error('fixed pair closure')}}
   if(slots.length<=colours.length||colours.some(c=>!counts[c]))throw Error('fixed pair Hall deficiency');
   fixedPairBarrier={colours,slots,pairs:slots.map(a=>[a,T[match[a]][q]])};pay(1+3*slots.length);
   // For an original edge whose old colour is excessive or new
   // colour missing, seek a shortest owner-cycle closure. Exact gain
   // is evaluated only after the complete original cycle is assembled.
   let bestGain=0;
   for(let a=0;a<k;a++){pay();for(const j of adj[a]){
    pay();const t=T[j],old=T[match[a]];if(j===match[a]||(counts[old[r]]<=1&&counts[t[r]]!==0))continue;
    const start=owner[t[q]],queue=[start],prev=new Map([[start,null]]);probes++;
    for(let h=0;h<queue.length&&!prev.has(a);h++)for(const v of adj[queue[h]]){pay();const next=owner[T[v][q]];if(prev.has(next))continue;prev.set(next,[queue[h],v]);queue.push(next);if(next===a)break}
    if(!prev.has(a))continue;
    let cycle=[j],back=[],x=a;while(x!==start){pay();const [from,v]=prev.get(x);back.push(v);x=from}cycle.push(...back.reverse());
    const delta=new Map();for(const v of cycle){pay(3);let u=T[v],old=T[match[u[p]]][r];delta.set(old,(delta.get(old)||0)-1);delta.set(u[r],(delta.get(u[r])||0)+1)}
    let gain=0;for(const [c,d] of delta){pay();gain+=Math.max(0,counts[c]-1)-Math.max(0,counts[c]+d-1)}
    if(gain>bestGain){bestGain=gain;path=cycle}
   }}
   if(path)longMoves++;
  }
  if(!path)break;fixedPairBarrier=null;apply(path);maxLength=Math.max(maxLength,path.length);let next=debt();if(next>=D)throw Error("defect descent");D=next;moves++;
 }
 const check=Array.from({length:3},()=>Array(k).fill(0));pay(3*k);for(const j of match)for(let a=0;a<3;a++){pay();check[a][T[j][a]]++}
 if(check[p].some(c=>c!==1)||check[q].some(c=>c!==1)||check[r].some((c,i)=>c!==counts[i]))throw Error("defect replay");
 return {chosen:match,counts,debt:D,initialDebt,moves,recolourMoves,longMoves,maxLength,probes,fixedPairBarrier}
}
function hallCutExchange(k,T,A,p,q,initial,pay,rounds=8){
 if(!Number.isSafeInteger(rounds)||rounds<0||rounds>32)throw RangeError("Hall rounds");
 const r=3-p-q,bank=[],keys=new Set(),seen=new Set();let cur=initial,calls=0,duplicates=0;
 for(let step=0;;step++){
  const z=defectExchange(k,T,A,p,q,cur,pay);
  if(!z.debt)return {...z,calls,cutCount:bank.length,cutStatus:"WITNESS",duplicates};
  const h=z.fixedPairBarrier;if(!h||step===rounds)return {...z,calls,cutCount:bank.length,cutStatus:"UNKNOWN",duplicates};
  const X=new Set(h.slots),Y=new Set(h.colours),key=[...X].sort((a,b)=>a-b).join(",")+"|"+[...Y].sort((a,b)=>a-b).join(",");pay(1+X.size+Y.size);
  if(keys.has(key)){duplicates++;return {...z,calls,cutCount:bank.length,cutStatus:"UNKNOWN",duplicates}}
  keys.add(key);bank.push({X,Y});
  // A complete original cover pays at most |Y| triples in X x Y,
  // irrespective of its chosen pair matching. Aggregate nonnegative cuts.
  const cost=new Map();let target=0;for(const cut of bank){pay();target+=cut.Y.size}
  for(const j of A){let c=0;for(const cut of bank){pay();if(cut.X.has(T[j][p])&&cut.Y.has(T[j][r]))c++}cost.set(j,c)}
  calls++;const w=weighted(k,T,A,p,q,[],pay,j=>cost.get(j));
  if(!w)return {...z,calls,cutCount:bank.length,cutStatus:"UNKNOWN",duplicates};
  if(w.value>target)return {...z,calls,cutCount:bank.length,cutStatus:"BARRIER",duplicates,cutCertificate:{p,q,cuts:bank.map(c=>({X:[...c.X],Y:[...c.Y]})),u:w.u,v:w.v,value:w.value,target}};
  const pair=Array(k);for(const j of w.chosen){pay();pair[T[j][p]]=T[j][q]}
  const pk=pair.join(",");pay(k);
  if(seen.has(pk)){duplicates++;return {...z,calls,cutCount:bank.length,cutStatus:"UNKNOWN",duplicates}}
  seen.add(pk);cur=w.chosen
 }
}
function hallCrossingExchange(k,T,A,p,q,initial,pay,limit=64){
 const r=3-p-q,z=hallCutExchange(k,T,A,p,q,initial,pay),h=z.fixedPairBarrier;
 if(!z.debt||z.cutStatus==="BARRIER"||!h)return {...z,crossingProbes:0};
 const X=new Set(h.slots),Y=new Set(h.colours);let probes=0;
 // Every full source cover contains a crossing alternative. Condition
 // on each such original edge in turn, at most limit alternatives.
 // Keep its original identity and exact pair; no branch refusal is EMPTY.
 for(const j of A){
  pay();const t=T[j];if(!X.has(t[p])||Y.has(t[r]))continue;
  if(probes===limit)break;probes++;
  const live=[];for(const v of A){pay();const u=T[v];if(v===j||u[p]!==t[p]&&u[q]!==t[q]&&u[r]!==t[r])live.push(v)}
  const w=weighted(k,T,live,p,q,Array(k).fill(0),pay);if(!w)continue;
  const a=hallCutExchange(k,T,live,p,q,w.chosen,pay,4);
  if(!a.debt)return {...a,crossingProbes:probes,cutStatus:"WITNESS"};
 }
 return {...z,crossingProbes:probes};
}
function pairHallExchange(k,T,A,p,q,initial,pay,rounds=16){
 if(!Number.isSafeInteger(rounds)||rounds<0||rounds>64)throw RangeError("pair Hall rounds");
 const r=3-p-q, support=new Map(),bank=[],byKey=new Map();let cur=initial,calls=0,repeats=0;
 // Whole original pair support, not a selected representative colour.
 for(const j of A){pay();const t=T[j],key=t[p]*k+t[q];if(!support.has(key))support.set(key,new Set());support.get(key).add(t[r])}
 for(let step=0;;step++){
  const z=defectExchange(k,T,A,p,q,cur,pay);
  const out=(status,extra={})=>({...z,cutStatus:status,calls,cutCount:bank.length,repeats,...extra});
  if(!z.debt)return out("WITNESS");
  const h=z.fixedPairBarrier;if(!h||step===rounds)return out("UNKNOWN");
  const Y=new Set(h.colours),key=[...Y].sort((a,b)=>a-b).join(",");pay(1+Y.size);
  let cut=byKey.get(key);
  if(!cut){
   const trapped=new Set();
   for(const [pair,colours] of support){let inside=true;pay();for(const c of colours){pay();if(!Y.has(c)){inside=false;break}}if(inside)trapped.add(pair)}
   cut={Y,trapped,weight:0};bank.push(cut);byKey.set(key,cut);
  }else repeats++;
  // The current failed pair matching violates this stronger cut.
  let n=0;for(const j of z.chosen){pay();const t=T[j];if(cut.trapped.has(t[p]*k+t[q]))n++}
  if(n<=Y.size)throw Error("pair Hall cut did not separate");
  cut.weight++;
  const costs=new Map();let target=0;
  for(const c of bank){pay();target+=c.weight*c.Y.size}
  for(const pair of support.keys()){let c=0;for(const h of bank){pay();if(h.trapped.has(pair))c+=h.weight}costs.set(pair,c)}
  calls++;const w=weighted(k,T,A,p,q,[],pay,j=>costs.get(T[j][p]*k+T[j][q]));
  if(!w)return out("UNKNOWN");
  if(w.value>target)return out("BARRIER",{pairCertificate:{p,q,cuts:bank.map(c=>({Y:[...c.Y],weight:c.weight})),u:w.u,v:w.v,value:w.value,target}});
  cur=w.chosen
 }
}
function replayPairHall(k,T,A,certificate,pay=()=>{}){
 const {p,q,cuts,u,v,value,target}=certificate,r=3-p-q;
 if(![0,1,2].includes(p)||![0,1,2].includes(q)||p===q||u.length!==k||v.length!==k||!u.every(Number.isSafeInteger)||!v.every(Number.isSafeInteger))return false;
 let support=new Map();
 for(const j of A){pay();const t=T[j],key=t[p]*k+t[q];if(!support.has(key))support.set(key,new Set());support.get(key).add(t[r])}
 let cost=new Map([...support.keys()].map(key=>[key,0])),upper=0;pay(support.size);
 for(const cut of cuts){
  let Y=new Set(cut.Y);pay(1+Y.size);
  if(Y.size!==cut.Y.length||[...Y].some(c=>!Number.isInteger(c)||c<0||c>=k)||!Number.isSafeInteger(cut.weight)||cut.weight<=0)return false;
  upper+=cut.weight*Y.size;if(!Number.isSafeInteger(upper))return false;
  for(const [key,cs] of support){let inside=true;pay();for(const c of cs){pay();if(!Y.has(c)){inside=false;break}}if(inside)cost.set(key,cost.get(key)+cut.weight)}
 }
 let lower=0;for(let i=0;i<k;i++){pay();lower+=u[i]+v[i]}
 if(!Number.isSafeInteger(lower)||lower!==value||upper!==target||lower<=upper)return false;
 for(const j of A){pay();const t=T[j];if(cost.get(t[p]*k+t[q])<u[t[p]]+v[t[q]])return false}
 return true
}
function combinedHall(k,T,A,p,q,initial,pay){
 const old=hallCrossingExchange(k,T,A,p,q,initial,pay);
 if(!old.debt||old.cutStatus==="BARRIER")return {...old,pairFallback:false};
 const z=pairHallExchange(k,T,A,p,q,old.chosen,pay);
 if(z.cutStatus==="BARRIER"&&!replayPairHall(k,T,A,z.pairCertificate,pay))throw Error("pair Hall replay");
 return {...z,pairFallback:true,crossingProbes:old.crossingProbes};
}
function integralFibre(k,T,A,pay,maxScope=12,maxCells=262144,chart='full'){
 if(!['full','local'].includes(chart))throw RangeError('chart');
 if(!Number.isSafeInteger(k)||k<1||!Number.isSafeInteger(maxScope)||maxScope<0||maxScope>16||!Number.isSafeInteger(maxCells)||maxCells<0)throw RangeError("integral fibre bounds");
 const n=A.length,R=3*k,word=1+Math.ceil((n+R+1)/32),rows=Array.from({length:R},()=>[]),bits=[],index=new Map(),pivot=new Map();
 pay(1+R+n);let mask=1n;
 for(let j=0;j<n;j++){pay(word);bits.push(mask);index.set(mask,j);mask<<=1n;const t=T[A[j]];for(let d=0;d<3;d++){pay();if(!Number.isSafeInteger(t[d])||t[d]<0||t[d]>=k)throw Error("original triple");rows[d*k+t[d]].push(j)}}
 let stats={rank:0,free:0,peakScope:0,cells:0,factors:0,merges:0,aliasRows:0,eliminated:0};
 const out=(status,extra={})=>({status,...stats,...extra});
 function list(m){let a=[];while(m){pay(word);const l=m&-m;a.push(index.get(l));m^=l}return a}
 // Forward binary chart with exact original-row provenance.
 for(let i=0;i<R;i++){
  pay();if(chart==='local'&&rows[i].length>2)continue;
  let a=0n,y=1n<<BigInt(i),c=1;
  for(let j of rows[i]){pay(word);a^=bits[j]}
  while(a){pay(word);const l=a&-a,z=pivot.get(l);if(!z){pivot.set(l,{a,y,c});break}a^=z.a;y^=z.y;c^=z.c}
  if(!a&&c){
   // Independent original row replay, not a claimed Boolean witness.
   let q=0n,h=0;for(let u=0;u<R;u++){pay(word);if((y>>BigInt(u))&1n){h^=1;for(let j of rows[u]){pay(word);q^=bits[j]}}}
   if(q||h!==1)throw Error("modular provenance");
   return out("EMPTY",{method:"mod2",covector:y.toString(16)})
  }
 }
 stats.rank=pivot.size;stats.free=n-pivot.size;
 const E=Array(n);
 for(let j=n-1;j>=0;j--){
  pay(word);const z=pivot.get(bits[j]);if(!z){E[j]={m:bits[j],c:0};continue}
  let m=0n,c=z.c;for(let v of list(z.a^bits[j])){pay(word);m^=E[v].m;c^=E[v].c}
  E[j]={m,c};stats.aliasRows++;
 }
 // Every original row is now a factor on its ORIGINAL free owners.
 // No copied dependent selection variable survives.
 const bank=new Map(),trace=[];
 function alloc(size){if(size>maxCells-stats.cells)return false;pay(size);stats.cells+=size;return true}
 function put(S,t){
  const key=S.join(",");pay(1+S.length);
  if(!t.some(x=>x))return false;
  if(t.every(x=>x))return true;
  if(bank.has(key)){let old=bank.get(key);pay(t.length);for(let i=0;i<t.length;i++)old.t[i]&=t[i];stats.merges++;return old.t.some(x=>x)}
  bank.set(key,{S,t});stats.factors++;return true
 }
 const parity=x=>{x^=x>>>8;x^=x>>>4;x&=15;return (0x6996>>>x)&1};
 function localMasks(S,ids){return ids.map(j=>{let m=0;for(let i=0;i<S.length;i++){pay(word);if(E[j].m&bits[S[i]])m|=1<<i}return [m,E[j].c]})}
 for(const ids of rows){
  pay(1+ids.length);
  // Odd parity already implies exactly one at degree 1 or 2.
  if(ids.length<=2)continue;
  let m=0n;for(const j of ids){pay(word);m|=E[j].m}
  const S=list(m);stats.peakScope=Math.max(stats.peakScope,S.length);
  if(S.length>maxScope)return out("UNKNOWN",{reason:"local scope"});
  const size=2**S.length;if(!alloc(size))return out("UNKNOWN",{reason:"cells"});
  const e=localMasks(S,ids),t=new Uint8Array(size);
  for(let x=0;x<size;x++){let count=0;for(const [a,c] of e){pay();count+=c^parity(a&x)}t[x]=Number(count===1)}
  if(!put(S,t))return out("EMPTY",{method:"factor"})
 }
 // Existential elimination retains every compatible boundary row,
 // not only an early optimum. One backpointer per compatible row is
 // sufficient for the witness consumer.
 while(bank.size){
  let use=new Map();
  for(const [key,f] of bank)for(const v of f.S){pay();if(!use.has(v))use.set(v,[]);use.get(v).push(key)}
  if(!use.size)throw Error("constant factor");
  let best=null;
  for(const [v,keys] of use){let all=new Set();for(const key of keys)for(const u of bank.get(key).S){pay();all.add(u)}if(!best||all.size<best.all.size)best={v,keys,all}}
  const {v,keys,all}=best,S=[...all].filter(u=>u!==v).sort((a,b)=>a-b),width=S.length+1;stats.peakScope=Math.max(stats.peakScope,width);
  if(width>maxScope)return out("UNKNOWN",{reason:"join scope"});
  const size=2**S.length;if(!alloc(2*size))return out("UNKNOWN",{reason:"cells"});
  const pos=new Map(S.map((u,i)=>[u,i])),bucket=keys.map(key=>{let f=bank.get(key);bank.delete(key);pay(f.S.length);return {t:f.t,pos:f.S.map(u=>u===v?-1:pos.get(u))}});
  const t=new Uint8Array(size),choice=new Uint8Array(size);
  for(let x=0;x<size;x++)for(let b=0;b<2;b++){
   pay();let ok=true;
   for(const f of bucket){let y=0;for(let j=0;j<f.pos.length;j++){pay();let i=f.pos[j];y|=(i<0?b:(x>>>i)&1)<<j}if(!f.t[y]){ok=false;break}}
   if(ok){t[x]=1;choice[x]=b;break}
  }
  stats.eliminated++;trace.push({v,S,choice});if(!put(S,t))return out("EMPTY",{method:"factor"})
 }
 let free=Array(n).fill(0);pay(n);
 for(let i=trace.length-1;i>=0;i--){let {v,S,choice}=trace[i],x=0;for(let j=0;j<S.length;j++){pay();x|=free[S[j]]<<j}free[v]=choice[x]}
 let chosen=[],count=Array(R).fill(0);pay(R);
 for(let j=0;j<n;j++){let b=E[j].c;for(let v of list(E[j].m)){pay();b^=free[v]}if(b){chosen.push(A[j]);for(let d=0;d<3;d++){pay();count[d*k+T[A[j]][d]]++}}}
 if(count.some(x=>x!==1))throw Error("original integral witness replay");
 return out("WITNESS",{chosen,method:"factor"})
}
module.exports={integralFibre,combinedHall,replayPairHall,pairHallExchange,hallCrossingExchange,hallCutExchange,defectExchange,exchange,weighted,solve,campaign,denseAudit,capacity,capacityCampaign};
