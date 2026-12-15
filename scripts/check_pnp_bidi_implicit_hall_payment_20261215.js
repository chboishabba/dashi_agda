"use strict";
// Johl Brown / DASHI, agent-assisted. Classical capacitated Hall and original row charge; generalizes existing pair-projection Hall geometry.
function engine(){
 const ck=(v,m)=>{if(!v)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
 function demand(C,n,c){
  const S=new Set(c.S),T=new Set(c.T);
  ck(S.size===c.S.length&&T.size===c.T.length&&[...S,...T].every(r=>Number.isInteger(r)&&r>=0&&r<n)&&[...S].every(r=>!T.has(r))&&2*S.size>T.size,"Hall charge");
  return C.flatMap((a,j)=>2*a.filter(r=>S.has(r)).length>a.filter(r=>T.has(r)).length?[j]:[]);
 }
 function acquire(C,n,pins,bank,opt={}){
  const T={work:0,charts:0,slots:0,augments:0,arcScans:0,deficits:0,chargeChecks:0,twinCharts:0},cap=opt.work??1000000,stop=Symbol(),pay=(a=1)=>{if(a>cap-T.work)throw stop;T.work+=a;};
  const certs=[],seen=new Set(),out=(status,extra={})=>({status,certs,T,...extra});
  try{
   pay(n+3*C.length+bank.length+pins.length);const P=new Set(pins.flatMap(j=>C[j])),U=range(n).filter(r=>!P.has(r)),A=bank.filter(j=>C[j].every(r=>!P.has(r))),post=Array.from({length:n},()=>[]),adj=Array.from({length:n},()=>new Set());
   for(const j of A)for(const r of C[j]){pay(3);post[r].push(j);for(const q of C[j])if(q!==r)adj[r].add(q);}
   const V=new Set([...pins,...A]);
   // Kuhn augmentations on explicit duplicated left slots. On failure the
   // alternating closure is an exact capacitated Hall cut, not a witness.
   function match(L,neighbors,k){
    const slots=L.flatMap(r=>Array.from({length:k},()=>r)),owner=new Map(),left=Array(slots.length).fill(-1);T.slots+=slots.length;
    for(let i=0;i<slots.length;i++){
     const q=[i],reach=new Set(q),prev=new Map();let free=-1;
     for(let h=0;h<q.length&&free<0;h++)for(const v of neighbors.get(slots[q[h]])){pay();T.arcScans++;if(prev.has(v))continue;prev.set(v,q[h]);if(!owner.has(v)){free=v;break;}const a=owner.get(v);if(!reach.has(a)){reach.add(a);q.push(a);}}
     if(free<0){return {S:[...new Set(q.map(a=>slots[a]))],T:[...prev.keys()]};}
     while(free>=0){pay();const a=prev.get(free),old=left[a];left[a]=free;owner.set(free,a);free=old;}T.augments++;
    }return {left,slots};
   }
   function publish(S,N){
    const c={S:S.slice().sort((a,b)=>a-b),T:N.slice().sort((a,b)=>a-b)};pay(3*C.length);T.chargeChecks+=C.length;
    const E=demand(C,n,c);ck(E.every(j=>!V.has(j)),"live Hall demand");const key=E.join(",");
    if(!seen.has(key)){seen.add(key);certs.push(c);T.deficits++;}return out("REFUSED",{demand:E});
   }
   // Exact twin-row quotient, detected from original live incidence.
   // Empty rows are handled by the general Hall chart below.
   const groups=new Map();
   for(const r of U){pay(1+post[r].length);if(!post[r].length)continue;const key=post[r].join(",");if(!groups.has(key))groups.set(key,[]);groups.get(key).push(r);}
   const twins=[...groups.values()],one=twins.filter(a=>a.length===1).map(a=>a[0]),two=twins.filter(a=>a.length===2),twinId=new Map(two.flatMap((a,i)=>a.map(r=>[r,i]))),single=new Set(one);
   if(twins.every(a=>a.length<=2)&&one.length+2*two.length===U.length&&A.every(j=>C[j].filter(r=>single.has(r)).length===1&&C[j].filter(r=>twinId.has(r)).length===2&&new Set(C[j].filter(r=>twinId.has(r)).map(r=>twinId.get(r))).size===1)){
    T.twinCharts++;const nb=new Map(one.map(r=>[r,[...new Set(post[r].map(j=>twinId.get(C[j].find(q=>q!==r))))]]));
    const z=match(one,nb,1);
    if(z.S)return publish(z.S,z.T.flatMap(i=>two[i]));
    const W=pins.concat(z.slots.map((r,i)=>post[r].find(j=>C[j].some(q=>twinId.get(q)===z.left[i]))));
    if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)return out("WITNESS",{W});
   }
   // Greedy independent left row charts; no arbitrary tripartition assumed.
   // Every live column intersects L at most once. For each left row, its
   // two other rows must be distinct resources. Hall is necessary only.
   const orderings=[U.slice().sort((a,b)=>adj[a].size-adj[b].size||a-b),U.slice().sort((a,b)=>post[a].length-post[b].length||a-b),U.slice()];
   for(let t=3;t<(opt.charts??8);t++){const h=r=>Math.imul((r+1)^(t*369),0x9e3779b1)>>>0;orderings.push(U.slice().sort((a,b)=>h(a)-h(b)));}
   for(const order of orderings.slice(0,opt.charts??8)){
    T.charts++;const L=[],blocked=new Set();
    for(const r of order){pay(1+adj[r].size);if(blocked.has(r))continue;L.push(r);blocked.add(r);for(const q of adj[r])blocked.add(q);}
    const nb=new Map(L.map(r=>[r,[...adj[r]]])),z=match(L,nb,2);
    if(z.S)return publish(z.S,z.T);
    // A positive slot trace is admitted only if each pair of resources
    // really occurs in the same original triple and all rows are paid.
    const K=[];let exact=true;
    for(let i=0;i<z.slots.length;i+=2){const r=z.slots[i],a=z.left[i],b=z.left[i+1];let j=-1;for(const h of post[r]){pay();if(C[h].includes(a)&&C[h].includes(b)){j=h;break;}}if(j<0){exact=false;break;}K.push(j);}
    if(exact){const W=pins.concat(K);if(W.length===n/3&&new Set(W.flatMap(j=>C[j])).size===n)return out("WITNESS",{W});}
   }
   return out("UNKNOWN");
  }catch(e){if(e===stop)return out("UNKNOWN",{reason:"cap"});throw e;}
 }
 return {demand,acquire};
}
module.exports=engine();
