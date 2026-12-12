'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Classical bipartite perfect matching, alternating cycles; source exact-one recognition §119, Hall and focused incidence walk owners reused.
function exchange(K,n,Q,cap,opts={}){
 const B=new K.Work(cap),ck=(b,m)=>{if(!b)throw Error(m)},stats={scopes:0,edges:0,cycles:0,changed:0,probes:0,best:null,deltaChecks:0,visits:0,restarts:0},done=(status,extra={})=>({status,work:cap-B.left,stats,...extra});
 try{
 const F=Q.F.slice(),fix=new Int8Array(n+1).fill(-1);
 B.pay(n+1+F.length);
 if(opts.interval){let {x,A,S}=opts.interval,all=(1n<<BigInt(n))-1n;ck([x,A,S].every(v=>typeof v==="bigint"&&v>=0n&&v<=all)&&(A&S)===A,"interval");for(let v=1;v<=n;v++){B.pay(n+1);let b=1n<<BigInt(v-1);if((A&b)||!(S&b))F.push([(x^A)&b?v:-v])}}
 let H=[];for(let c of F){B.pay(1+c.length*c.length);ck(c.every(l=>Number.isSafeInteger(l)&&l&&Math.abs(l)<=n),"literal");let a=[...new Set(c)];if(!a.some(l=>a.includes(-l)))H.push(a)}
 for(;;){let changed=false,G=[];for(let c of H){B.pay(1+c.length);let a=[],pass=false;for(let l of c){let f=fix[Math.abs(l)];if(f<0)a.push(l);else if(f===Number(l>0))pass=true}if(pass)continue;if(!a.length)return done("UNKNOWN",{reason:"unit conflict"});if(a.length===1){let l=a[0],v=Math.abs(l);if(fix[v]<0){fix[v]=Number(l>0);changed=true}else if(fix[v]!==Number(l>0))return done("UNKNOWN",{reason:"unit conflict"})}G.push(a)}H=G;if(!changed)break}
 const key=c=>c.slice().sort((a,b)=>a-b).join(","),D=new Map();for(let c of H){B.pay(1+c.length*c.length);D.set(key(c),c)}
 const scopes=[],inc=Array.from({length:n+1},()=>[]),phase=new Int8Array(n+1).fill(-1),cert=new Set();
 for(let [k,c] of D){B.pay(1+c.length*c.length);if(c.length<2||c.length>8)continue;let ok=true,keys=[k];for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){let p=key([-c[i],-c[j]]);B.pay(1);if(!D.has(p))ok=false;keys.push(p)}if(!ok)continue;let j=scopes.length;scopes.push(c);for(let p of keys){B.pay();cert.add(p)}for(let l of c){let v=Math.abs(l),p=Number(l>0);B.pay();if(phase[v]>=0&&phase[v]!==p)return done("UNKNOWN",{reason:"inconsistent scope polarity"});phase[v]=p;inc[v].push(j)}}
 stats.scopes=scopes.length;
 let adj=scopes.map(()=>[]),edges=[],L=[],color=new Int8Array(scopes.length).fill(-1);
 for(let v=1;v<=n;v++){B.pay(1);if(fix[v]>=0)continue;if(inc[v].length!==2)return done("UNKNOWN",{reason:"not degree two"});let [a,b]=inc[v];adj[a].push([b,v]);adj[b].push([a,v]);edges.push(v)}
 if(opts.sourceOrder)for(let i=0;i<scopes.length;i++){let rank=new Map(scopes[i].map((l,j)=>[Math.abs(l),j]));B.pay(1+scopes[i].length);adj[i].sort((a,b)=>{B.pay();return rank.get(a[1])-rank.get(b[1])})}
 stats.edges=edges.length;if(!edges.length)return done("UNKNOWN",{reason:"empty chart"});
 for(let i=0;i<scopes.length;i++){B.pay(1);if(color[i]>=0)continue;color[i]=0;let q=[i],cnt=[0,0];for(let j=0;j<q.length;j++){let a=q[j];cnt[color[a]]++;for(let [b] of adj[a]){B.pay();if(color[b]<0){color[b]=color[a]^1;q.push(b)}else if(color[b]===color[a])return done("UNKNOWN",{reason:"not bipartite"})}}if(cnt[0]!==cnt[1])return done("UNKNOWN",{reason:"unbalanced chart"})}
 let left=new Int32Array(n+1),right=new Int32Array(n+1);for(let v of edges){B.pay();let [a,b]=inc[v];if(color[a])[a,b]=[b,a];left[v]=a;right[v]=b}
 for(let i=0;i<scopes.length;i++)if(!color[i])L.push(i);
 const cross=H.filter(c=>{B.pay(1+c.length*c.length);return !cert.has(key(c))}),occ=Array.from({length:n+1},()=>[]);
 for(let j=0;j<cross.length;j++)for(let l of cross[j]){B.pay();let v=Math.abs(l);occ[v].push([j,Number(l>0)===phase[v]])}
 let state=440369;for(let c of F)for(let l of c){B.pay();state=(Math.imul(state^l,1664525)+1013904223)>>>0}
 const rnd=k=>{B.pay();state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*k)};
 const mate=new Int32Array(scopes.length),selected=new Uint8Array(n+1);
 function setEdge(v){mate[left[v]]=v;mate[right[v]]=v;selected[v]=1}
 function clearEdge(v){mate[left[v]]=0;mate[right[v]]=0;selected[v]=0}
 // Alternating augmenting paths on original edge identities. All searches
 // charge scanned edges and initialization; parallel edges are distinct.
 function matching(r){
  B.pay(n+scopes.length+1);mate.fill(0);selected.fill(0);
  for(let root of L){let q=[root],pred=new Map(),seen=new Set([root]),end=0;for(let j=0;j<q.length&&!end;j++){let a=q[j],E=adj[a],off=r?rnd(E.length):0;for(let k=0;k<E.length;k++){let [b,v]=E[(k+off)%E.length];B.pay();stats.visits++;if(selected[v]||pred.has(b))continue;pred.set(b,v);if(!mate[b]){end=v;break}let t=left[mate[b]];if(!seen.has(t)){seen.add(t);q.push(t)}}}if(!end)return false;let v=end;while(v){B.pay();let old=mate[left[v]];if(old)clearEdge(old);setEdge(v);v=old?pred.get(right[old]):0}}
  return true
 }
 // Force an unselected edge by closing a directed alternating cycle.
 // Orient each unmatched edge u->left(mate[right(edge)]).
 function cycle(v){
  B.pay();if(selected[v])return null;let target=left[v],start=left[mate[right[v]]],q=[start],pred=new Map([[start,0]]);
  for(let i=0;i<q.length&&!pred.has(target);i++){let a=q[i],E=adj[a],off=rnd(E.length);for(let j=0;j<E.length;j++){let [b,w]=E[(j+off)%E.length];B.pay();stats.visits++;if(selected[w])continue;let t=left[mate[b]];if(pred.has(t))continue;pred.set(t,w);q.push(t);if(t===target)break}}
  if(!pred.has(target))return null;let add=[v],a=target;while(a!==start){B.pay();let w=pred.get(a);ck(w>0,"cycle predecessor");add.push(w);a=left[w]}
  let remove=add.map(w=>mate[left[w]]);B.pay(add.length);return {add,remove}
 }
 function score(z,counts){let change=new Map();for(let [list,d] of [[z.add,1],[z.remove,-1]])for(let v of list)for(let [j,pos] of occ[v]){B.pay();change.set(j,(change.get(j)??0)+(pos?d:-d))}let delta=0;for(let [j,d] of change){B.pay();delta+=Number(counts[j]+d===0)-Number(counts[j]===0)}return {z,change,delta}}
 for(let r=0;r<8;r++){stats.restarts++;if(!matching(r))return done("UNKNOWN",{reason:"no initial matching"});
  let counts=new Int32Array(cross.length),bad=[],idx=new Int32Array(cross.length).fill(-1);const add=j=>{idx[j]=bad.length;bad.push(j)},del=j=>{let k=idx[j],t=bad.pop();if(k<bad.length){bad[k]=t;idx[t]=k}idx[j]=-1};
  for(let j=0;j<cross.length;j++){B.pay(1+cross[j].length);counts[j]=cross[j].filter(l=>Number(l>0)===Number(Boolean(selected[Math.abs(l)])===Boolean(phase[Math.abs(l)]))).length;if(!counts[j])add(j)}
  const limit=16*(L.length+cross.length+1);
  for(let t=0;t<=limit;t++){B.pay();stats.best=Math.min(stats.best??bad.length,bad.length);
   if(!bad.length){let y=0n;for(let v=1;v<=n;v++){B.pay(n+1);let b=fix[v]>=0?fix[v]:Number(Boolean(selected[v])===Boolean(phase[v]));if(b)y|=1n<<BigInt(v-1)}B.pay(1+n+F.reduce((a,c)=>a+1+c.length,0));ck(K.valid(F,y),"original replay");return done("WITNESS",{witness:String(y)})}
   if(t===limit)break;let choices=[],best=[],min=Infinity,used=new Set();
   for(let l of cross[bad[rnd(bad.length)]]){let v=Math.abs(l),positive=Number(l>0)===phase[v],E=positive?[v]:adj[left[v]].map(x=>x[1]);B.pay(1+E.length);for(let w of E){B.pay();if(used.has(w)||selected[w])continue;used.add(w);stats.probes++;let z=cycle(w);if(!z)continue;let p=score(z,counts);choices.push(p);if(p.delta<min){min=p.delta;best=[p]}else if(p.delta===min)best.push(p)}}
   if(!choices.length)break;let p=min>=0&&rnd(10)<4?choices[rnd(choices.length)]:best[rnd(best.length)],before=bad.length;
   for(let v of p.z.remove){B.pay();clearEdge(v)}for(let v of p.z.add){B.pay();setEdge(v)}for(let [j,d] of p.change){B.pay();let a=counts[j],b=a+d;ck(b>=0,"count");counts[j]=b;if(!a&&b)del(j);if(a&&!b)add(j)}
   ck(bad.length-before===p.delta,"delta");stats.cycles++;stats.changed+=p.z.add.length+p.z.remove.length;stats.deltaChecks++;
   if(opts.audit){for(let c of scopes){B.pay(1+c.length);ck(c.filter(l=>selected[Math.abs(l)]).length===1,"conservation audit")}for(let j=0;j<cross.length;j++){B.pay(1+cross[j].length);let k=cross[j].filter(l=>Number(l>0)===Number(Boolean(selected[Math.abs(l)])===Boolean(phase[Math.abs(l)]))).length;ck(k===counts[j]&&(idx[j]>=0)===(k===0),"cross audit")}}
  }
 }return done("UNKNOWN",{reason:"walk exhausted"})
 }catch(e){if(e instanceof K.Refusal||e instanceof RangeError)return done("UNKNOWN",{reason:"budget"});throw e}
}

function fixture(k,seed,extra=4,sign=true){
 let rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},shuffle=a=>{for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a},ps=Array.from({length:3},()=>shuffle(Array.from({length:k},(_,i)=>i))),E=shuffle(Array.from({length:3*k},(_,i)=>i)),left=Array.from({length:k},()=>[]),right=Array.from({length:k},()=>[]),n=3*k+1,plant=1n,F=[];
 for(let i=0;i<3*k;i++){let p=Math.floor(i/k),a=i%k,b=ps[p][a],v=E[i]+2,l=sign&&rnd(2)?-v:v;left[a].push(l);right[b].push(l);if((l>0)===(p===0))plant|=1n<<BigInt(v-1)}
 for(let c of left.concat(right)){F.push([-1,...c]);for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)F.push([-1,-c[i],-c[j]])}
 const truth=c=>c.some(l=>Boolean(plant&(1n<<BigInt(Math.abs(l)-1)))===(l>0));
 for(let j=0;j<extra*k;j++){let c=[];while(c.length<3){let v=2+rnd(n-1);if(!c.some(l=>Math.abs(l)===v))c.push(rnd(2)?v:-v)}if(truth(c))F.push([-1,...c])}
 F.unshift([1]);return {n,F,plant}
}

function campaign(K,A,S){
 let rows=[],points=0,small=0,smallWitness=0,delta=0,ck=(b,m)=>{if(!b)throw Error(m)};
 for(let k of [2,3,4])for(let t=0;t<20;t++){let {n,F,plant}=fixture(k,129369+k*100+t,4),Q=K.productiveSource(n,F,0n,new K.Work(10000000)),z=exchange(K,n,Q,1000000,{audit:true});ck(Q.defect===1&&K.valid(F,plant),"plant");let truth=false;for(let y=0n;y<1n<<BigInt(n);y++){points++;truth||=K.valid(F,y)}ck(truth,"inhabited");if(z.status==="WITNESS"){ck(K.valid(F,BigInt(z.witness)),"small");smallWitness++}small++;delta+=z.stats.deltaChecks}
 for(let k of [16,32,64,96,128])for(let t=0;t<4;t++){let {n,F,plant}=fixture(k,129369+k*100+t,4),Q=K.productiveSource(n,F,0n,new K.Work(10000000)),z=exchange(K,n,Q,1000000),a=A.fibreWalk(K,n,Q,1000000),s=S.signedOneAcquire(n,Q.F,{work:1000000}),b=K.unitGeometrySolve(n,Q.F,1000000,"signed-original"),w=K.unitGeometrySolve(n,Q.F,1000000,"watched");ck(Q.defect===1&&K.valid(F,plant),"source");
 for(let u of [z,a,b,w])if(u.status==="WITNESS")ck(K.valid(F,BigInt(u.witness)),"witness");if(s.status==="WITNESS")ck(F.every(c=>c.some(l=>s.model[Math.abs(l)-1]===Number(l>0))),"modular witness");rows.push({k,t,n,F,plant:String(plant),exchange:z,fibre:{status:a.status,work:a.work},signed:{status:b.status,work:b.work},watched:{status:w.status,work:w.work},modular:{status:s.status,work:s.work}})
 }return {small,points,smallWitness,delta,rows}
}
module.exports={exchange,fixture,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(...["check_pnp_mixed_source_certificate_20261129.js","check_pnp_conservation_fibre_walk_20261208.js","check_pnp_signed_one_conservation_20261208.js"].map(n=>require('./'+n))),null,2));
