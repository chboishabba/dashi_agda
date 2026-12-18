'use strict';
// Portfolio76 extends the pinned donor using its exact optimal DAG. Original module copied with one insertion; keep donor attribution.
'use strict';
// Johl Brown / DASHI, agent-assisted. Original row payment population and complementary boundary meet.
// Classical parity graph and exact subset DP; conditional on supplied boundary and banks.
function jointBoundary(n,C,U,V,B,cap=10000000,mode='separate',probeRows=[]){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>cap-work)throw stop;work+=v},ck=(b,m)=>{if(!b)throw Error(m)},metrics={components:0,forwardProfiles:0,backwardProfiles:0,joins:0,peak:0};
 const bit=i=>1n<<BigInt(i);
 try{
  ck(Number.isSafeInteger(cap)&&cap>=0&&n%3===0,"parameters");
  const ui=[...new Set(U)],vi=[...new Set(V)],br=[...new Set(B)],us=new Set(ui),bi=new Map(br.map((r,i)=>[r,i])),m=ui.length,full=(1n<<BigInt(br.length))-1n;
  ck(ui.length===U.length&&vi.length===V.length&&br.length===B.length&&vi.every(j=>!us.has(j))&&br.every(r=>Number.isInteger(r)&&r>=0&&r<n),"original partitions");
  pay(n+ui.length+vi.length+br.length);
  let post=Array.from({length:n},()=>[]),masks=[],adj=Array.from({length:m+1},()=>[]);
  function read(j,exterior){ck(Number.isInteger(j)&&j>=0&&j<C.length,"original ID");let a=C[j];ck(a.length===3&&new Set(a).size===3,"triple");let mask=0n;for(let r of a){pay();ck(Number.isInteger(r)&&r>=0&&r<n,"row");if(bi.has(r))mask|=bit(bi.get(r));else ck(!exterior,"outside boundary")};return mask}
  for(let i=0;i<m;i++){masks.push(read(ui[i],false));for(let r of C[ui[i]]){pay();post[r].push(i)}}
  const vm=vi.map(j=>read(j,true));
  const result=(status,more={})=>({status,work,boundary:br.length,bank:ui.length,exterior:vi.length,...metrics,...more});
  for(let r=0;r<n;r++){pay();if(bi.has(r))continue;let a=post[r];if(a.length===0)return result("REFUSED",{reason:"empty interior",count:"0"});ck(a.length<=2,"nonbinary interior");let [x,y=m]=a;adj[x].push(y);adj[y].push(x);pay(2)}
  let phase=new Int8Array(m+1).fill(-1),factors=[];pay(m+1);
  for(let start of [m,...ui.map((_,i)=>i)]){
   pay();if(phase[start]>=0)continue;let Q=[start];phase[start]=0;
   for(let a=0;a<Q.length;a++){let x=Q[a];pay();for(let y of adj[x]){pay();if(phase[y]<0){phase[y]=phase[x]^1;Q.push(y)}else if(phase[y]===phase[x])return result("REFUSED",{reason:"interior parity",count:"0"})}}
   let opts=[];for(let z of start===m?[0]:[0,1]){let mask=0n,chosen=0n,ok=true;for(let i of Q){pay();if(i===m||!(phase[i]^z))continue;if(mask&masks[i]){ok=false;break}mask|=masks[i];chosen|=bit(i)}if(ok)opts.push({mask,chosen})}
   if(!opts.length)return result("REFUSED",{reason:"component boundary conflict",count:"0"});factors.push(opts)
  }
  metrics.components=factors.length;
  // Fold exactly over disjoint boundary payment masks; duplicate masks add populations.
  function fold(fs){
   let H=new Map([[0n,{count:1n,chosen:0n}]]);
   for(let f of fs){pay();let next=new Map();for(let [a,x] of H)for(let b of f){pay();metrics.joins++;if(a&b.mask)continue;let k=a|b.mask,y=next.get(k);if(y)y.count+=x.count;else next.set(k,{count:x.count,chosen:x.chosen|b.chosen})}H=next;metrics.peak=Math.max(metrics.peak,H.size);if(!H.size)break}return H
  }
  if(mode==="minimum"){
   const fs=factors.concat(vm.map((mask,i)=>[{mask:0n,chosen:0n},{mask,chosen:bit(m+i)}])).map(opts=>({opts,support:opts.reduce((a,b)=>a|b.mask,0n)}));
   const counts=new Int32Array(br.length);pay(br.length);
   function bits(v){let a=[];for(;v;v&=v-1n){pay();let b=v&-v;a.push(b.toString(2).length-1)}return a}
   for(let f of fs){f.rows=bits(f.support);for(let r of f.rows){pay();counts[r]++}}
   let unsupported=0n;for(let i=0;i<br.length;i++){pay();if(!counts[i])unsupported|=bit(i)}
   let H=new Map([[0n,{cost:bits(unsupported).length,count:1n,chosen:0n,missing:unsupported}]]),active=0n,frontierWidth=0,layers=[];
   while(fs.length){
    let pick=-1,best=Infinity;
    for(let i=0;i<fs.length;i++){pay();let score=0;for(let r of fs[i].rows){pay();if(counts[r]===1)score-=Number((active&bit(r))!==0n);else if(!(active&bit(r)))score++}if(score<best){best=score;pick=i}}
    let f=fs.splice(pick,1)[0],retire=0n;for(let r of f.rows){pay();if(--counts[r]===0)retire|=bit(r)}
    active=(active|f.support)&~retire;frontierWidth=Math.max(frontierWidth,bits(active).length);
    let next=new Map();
    for(let [a,x] of H)for(let b of f.opts){pay();metrics.joins++;if(a&b.mask)continue;let k=a|b.mask,holes=retire&~k,cost=x.cost+bits(holes).length;k&=~retire;let y=next.get(k);
     if(!y||cost<y.cost)next.set(k,{cost,count:x.count,chosen:x.chosen|b.chosen,missing:x.missing|holes});
     else if(cost===y.cost)y.count+=x.count
    }
    layers.push({H,f,retire});H=next;metrics.peak=Math.max(metrics.peak,H.size);if(!H.size)return result("REFUSED",{reason:"empty minimum frontier",count:"0",frontierWidth})
   }
   ck(H.size===1&&H.has(0n),"minimum frontier terminal");let h=H.get(0n),chosen=[];
   for(let i=0;i<m+vi.length;i++){pay();if(h.chosen&bit(i))chosen.push(i<m?ui[i]:vi[i-m])}
   let rows=new Int32Array(n);pay(n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}let missing=[];for(let r=0;r<n;r++){pay();ck(rows[r]<=1&&(bi.has(r)||rows[r]===1),"minimum replay");if(!rows[r])missing.push(r)}ck(missing.length===h.cost&&3*chosen.length===n-h.cost,"minimum rank replay");
   let suffix=new Map([[0n,1n]]),end=H,optimalLayers=[],marginal=Array(br.length).fill(0n);pay(br.length);
   for(let r of bits(unsupported))marginal[r]=h.count;
   for(let i=layers.length-1;i>=0;i--){let {H:prev,f,retire}=layers[i],back=new Map(),edges=[];
    for(let [a,x] of prev)for(let b of f.opts){pay();if(a&b.mask)continue;let k=a|b.mask,holes=retire&~k;k&=~retire;let t=suffix.get(k);if(t===undefined)continue;let y=end.get(k);if(x.cost+bits(holes).length!==y.cost)continue;
     back.set(a,(back.get(a)??0n)+t);edges.push({a,k,holes,chosen:b.chosen});let mass=x.count*t;for(let r of bits(holes)){pay();marginal[r]+=mass}
    }
    optimalLayers.push({edges,retire});suffix=back;end=prev
   }
   ck(suffix.get(0n)===h.count,"optimal DAG count");let sum=0n;for(let v of marginal){pay();sum+=v}ck(sum===BigInt(h.cost)*h.count,"marginal mass");
   // Each probe is an exact joint missing event on the optimal-path DAG.
   let probes=[],probeWitnesses=[];
   for(let R of probeRows){let mask=0n;for(let r of R){pay();ck(bi.has(r),"probe boundary");mask|=bit(bi.get(r))}
    let P=new Map([[0n,{count:1n,chosen:0n}]]);
    for(let i=optimalLayers.length-1;i>=0;i--){let {edges,retire}=optimalLayers[i],next=new Map(),want=mask&retire;for(let e of edges){pay();let q=P.get(e.a);if(q===undefined||(e.holes&want)!==want)continue;let z=next.get(e.k);if(z)z.count+=q.count;else next.set(e.k,{count:q.count,chosen:q.chosen|e.chosen})}P=next}
    let z=P.get(0n);probes.push((z?.count??0n).toString());let witness=null;if(z){witness=[];for(let i=0;i<m+vi.length;i++){pay();if(z.chosen&bit(i))witness.push(i<m?ui[i]:vi[i-m])}let rr=new Uint8Array(n);pay(n);for(let j of witness)for(let r of C[j]){pay();rr[r]++}for(let r=0;r<n;r++){pay();ck(rr[r]<=1&&(bi.has(r)||rr[r]===1),'probe original replay')}ck(witness.length===chosen.length&&R.every(r=>rr[r]===0),'probe rank and joint holes')}probeWitnesses.push(witness)
   }
   let histogram=null;
   if(mode==="minimum"&&probeRows.fullHistogram===true){
    let D=new Map([[0n,new Map([[unsupported,{count:1n,chosen:0n}]])]]);
    for(let i=optimalLayers.length-1;i>=0;i--){let next=new Map();for(let e of optimalLayers[i].edges){pay();let P=D.get(e.a);if(!P)continue;let Q=next.get(e.k);if(!Q){Q=new Map();next.set(e.k,Q)}for(let [mask,x] of P){pay();let k=mask|e.holes,y=Q.get(k);if(y)y.count+=x.count;else Q.set(k,{count:x.count,chosen:x.chosen|e.chosen})}}D=next}
    histogram=[];let total=0n,mm=Array(br.length).fill(0n);for(let [mask,z] of D.get(0n)??[]){pay();let holes=bits(mask).map(i=>br[i]),witness=[];for(let i=0;i<m+vi.length;i++){pay();if(z.chosen&bit(i))witness.push(i<m?ui[i]:vi[i-m])}let rr=new Uint8Array(n);pay(n);for(let j of witness)for(let r of C[j]){pay();rr[r]++}for(let r=0;r<n;r++){pay();ck(rr[r]<=1&&Boolean(rr[r])!==holes.includes(r),"full defect original replay")}ck(holes.length===h.cost&&witness.length===chosen.length,"defect rank");total+=z.count;for(let j of bits(mask)){pay();mm[j]+=z.count}histogram.push({holes,count:z.count.toString(),chosen:witness})}
    ck(total===h.count&&mm.every((v,i)=>v===marginal[i]),"histogram mass");
   }
   return result(h.cost===0?"WITNESS":"PACKING",{count:h.count.toString(),defect:h.cost,rank:chosen.length,chosen,missing,marginal:marginal.map(v=>v.toString()),probes,probeWitnesses,frontierWidth,histogram})
  }
  if(mode==="fused"){
   // Retain original IDs in a common bit address space. A boundary row
   // is retired only after its final possible contributing factor.
   let fs=factors.concat(vm.map((mask,i)=>[{mask:0n,chosen:0n},{mask,chosen:bit(m+i)}])).map(opts=>({opts,support:opts.reduce((a,b)=>a|b.mask,0n)}));
   let counts=new Int32Array(br.length);pay(br.length);
   function bits(v){let a=[];for(let i=0;i<br.length;i++){pay();if(v&bit(i))a.push(i)}return a}
   for(let f of fs){f.rows=bits(f.support);for(let r of f.rows){pay();counts[r]++}}
   if(counts.some(c=>c===0))return result("REFUSED",{reason:"missing joint support",count:"0"});
   let H=new Map([[0n,{count:1n,chosen:0n}]]),active=0n,frontierWidth=0,retired=0;
   while(fs.length){
    let pick=-1,best=Infinity;
    for(let i=0;i<fs.length;i++){
     pay();let score=0;for(let r of fs[i].rows){pay();if(counts[r]===1)score-=Number((active&bit(r))!==0n);else if(!(active&bit(r)))score++}
     if(score<best){best=score;pick=i}
    }
    let f=fs.splice(pick,1)[0],retire=0n;
    for(let r of f.rows){pay();if(--counts[r]===0){retire|=bit(r);retired++}}
    active=(active|f.support)&~retire;frontierWidth=Math.max(frontierWidth,bits(active).length);
    let next=new Map();
    for(let [a,x] of H)for(let b of f.opts){pay();metrics.joins++;if(a&b.mask)continue;let k=a|b.mask;if((k&retire)!==retire)continue;k&=~retire;let y=next.get(k);if(y)y.count+=x.count;else next.set(k,{count:x.count,chosen:x.chosen|b.chosen})}
    H=next;metrics.peak=Math.max(metrics.peak,H.size);if(!H.size)return result("REFUSED",{reason:"empty joint frontier",count:"0",frontierWidth,retired});
   }
   ck(retired===br.length&&H.size===1&&H.has(0n),"complete frontier retirement");
   let h=H.get(0n),chosen=[];for(let i=0;i<m+vi.length;i++){pay();if(h.chosen&bit(i))chosen.push(i<m?ui[i]:vi[i-m])}
   let rows=new Int32Array(n);pay(n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}ck(chosen.length===n/3&&rows.every(v=>v===1),"fused original replay");
   return result("WITNESS",{count:h.count.toString(),chosen,frontierWidth,retired})
  }
  // Pinned / single-option and large boundary masks first, deterministic.
  factors.sort((a,b)=>a.length-b.length);
  const H=fold(factors);metrics.forwardProfiles=H.size;
  if(!H.size)return result("REFUSED",{reason:"empty forward population",count:"0"});
  const G=fold(vm.map((mask,i)=>[{mask:0n,chosen:0n},{mask,chosen:bit(i)}]));metrics.backwardProfiles=G.size;
  let N=0n,chosen=null,matched=0;
  for(let [b,h] of H){pay();let g=G.get(full^b);if(!g)continue;N+=h.count*g.count;matched++;if(chosen===null){chosen=[];for(let i=0;i<m;i++){pay();if(h.chosen&bit(i))chosen.push(ui[i])}for(let i=0;i<vi.length;i++){pay();if(g.chosen&bit(i))chosen.push(vi[i])}}}
  if(chosen){const rows=new Int32Array(n);pay(n);for(let j of chosen)for(let r of C[j]){pay();rows[r]++}ck(chosen.length===n/3&&rows.every(v=>v===1),"original witness replay")}
  return result(N?"WITNESS":"REFUSED",{count:N.toString(),matched,chosen});
 }catch(e){if(e===stop)return {status:"UNKNOWN",work,...metrics};throw e}
}
function campaign(){
 let seed=369117,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let T={fixtures:0,subsets:0,queries:0,capChecks:0,witnesses:0,refusals:0,multiple:0,peak:0,fusedPeak:0,fusedQueries:0,fusedCaps:0};
 for(let t=0;t<600;t++){
  let n=3*(2+rnd(3)),C=[],U=[],V=[],k=n/3;
  for(let a=0;a<2;a++){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]]}for(let i=0;i<k;i++){U.push(C.length);C.push(p.slice(3*i,3*i+3))}if(t%3!==0)C[U[a*k]][0]=C[U[a*k+1]][0]}
  let B=new Set();for(let r=0;r<n;r++)if(U.filter(j=>C[j].includes(r)).length!==2||rnd(4)===0)B.add(r);
  for(let j=0;j<3;j++){let s=new Set();while(s.size<3)s.add(rnd(n));V.push(C.length);C.push([...s]);for(let r of s)B.add(r)}
  for(let l=0;l<=V.length;l++){
   let v=V.slice(0,l),bank=U.concat(v),count=0;
   for(let mask=0;mask<2**bank.length;mask++){T.subsets++;let rows=new Int8Array(n),k2=0;for(let i=0;i<bank.length;i++)if(mask>>i&1){k2++;for(let r of C[bank[i]])rows[r]++}if(k2===k&&rows.every(x=>x===1))count++}
   let z=jointBoundary(n,C,U,v,[...B],1e7);if(z.count!==String(count)||z.status!==(count?"WITNESS":"REFUSED"))throw Error("oracle "+JSON.stringify({t,l,z,count}));if(jointBoundary(n,C,U,v,[...B],z.work-1).status!=="UNKNOWN")throw Error("cap");let g=jointBoundary(n,C,U,v,[...B],1e7,'fused');if(g.count!==String(count)||g.status!==z.status)throw Error('fused oracle');if(jointBoundary(n,C,U,v,[...B],g.work-1,'fused').status!=='UNKNOWN')throw Error('fused cap');T.fusedQueries++;T.fusedCaps++;T.fusedPeak=Math.max(T.fusedPeak,g.peak);T.queries++;T.capChecks++;T.witnesses+=Number(count>0);T.refusals+=Number(count===0);T.multiple+=Number(count>1);T.peak=Math.max(T.peak,z.peak)
  }T.fixtures++
 }
 return T
}
function minimumCampaign(){
 let seed=369179,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};let T={fixtures:0,queries:0,subsets:0,capChecks:0,empty:0,packing:0,witnesses:0,multiple:0,probeChecks:0,marginalChecks:0,peak:0};
 for(let t=0;t<500;t++){let n=3*(2+rnd(3)),C=[],U=[],V=[],k=n/3;
  for(let a=0;a<2;a++){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[p[i],p[j]]=[p[j],p[i]]}for(let i=0;i<k;i++){U.push(C.length);C.push(p.slice(3*i,3*i+3))}if(t%3!==0)C[U[a*k]][0]=C[U[a*k+1]][0]}
  let B=new Set();for(let r=0;r<n;r++)if(U.filter(j=>C[j].includes(r)).length!==2||rnd(4)===0)B.add(r);
  for(let j=0;j<3;j++){let a=new Set();while(a.size<3)a.add(rnd(n));V.push(C.length);C.push([...a]);for(let r of a)B.add(r)}
  let br=[...B],probes=[[],br.slice(0,1),br.slice(0,2),br.slice(-3),br.slice(0,3)];
  for(let l=0;l<=V.length;l++){let v=V.slice(0,l),bank=U.concat(v),d=Infinity,count=0,marg=br.map(()=>0),pr=probes.map(()=>0);
   for(let mask=0;mask<2**bank.length;mask++){T.subsets++;let rows=new Uint8Array(n);for(let i=0;i<bank.length;i++)if(mask>>i&1)for(let r of C[bank[i]])rows[r]++;
    if(rows.some((x,r)=>x>1||(!B.has(r)&&x!==1)))continue;let h=rows.filter(x=>x===0).length;if(h>d)continue;if(h<d){d=h;count=0;marg.fill(0);pr.fill(0)}count++;br.forEach((r,i)=>marg[i]+=Number(!rows[r]));probes.forEach((R,i)=>pr[i]+=Number(R.every(r=>!rows[r])))
   }
   let z=jointBoundary(n,C,U,v,br,1e7,"minimum",probes);if(!count){if(z.status!=="REFUSED")throw Error("empty")}else{if(z.defect!==d||z.count!==String(count)||z.status!==(d?"PACKING":"WITNESS")||z.marginal.join()!=marg.join()||z.probes.join()!=pr.join())throw Error("oracle "+JSON.stringify({t,l,z,d,count,marg,pr}));T.probeChecks+=probes.length;T.marginalChecks+=br.length}
   if(jointBoundary(n,C,U,v,br,z.work-1,"minimum",probes).status!=="UNKNOWN")throw Error("cap");
   T.queries++;T.capChecks++;T.empty+=Number(!count);T.packing+=Number(count>0&&d>0);T.witnesses+=Number(d===0);T.multiple+=Number(count>1);T.peak=Math.max(T.peak,z.peak)
  }T.fixtures++
 }return T
}
module.exports={jointBoundary,campaign,minimumCampaign};if(require.main===module)console.log(JSON.stringify(campaign()));
