'use strict';
// Johl Brown / DASHI, ChatGPT-assisted. Reuse generatorReverseAudit original difference components and signed original core session. Exact rooted parity/packing component identity; scoped union acquisition only, no universal C1 or clock claim.
const S=require('./check_pnp_bidi_signed_original_core_20261214.js');
function weld(n,C,packing,parity,pins=[],limit=1000000){
 let work=0,stop=Symbol(),pay=(v=1)=>{if(v>limit-work)throw stop;work+=v},ck=(v,s)=>{if(!v)throw Error(s)};
 try{
  let P=new Set(packing),Y=new Set(parity),K=new Set(pins),a=Array(n).fill(0),b=Array(n).fill(0),post=Array.from({length:n},()=>[]);pay(n+P.size+Y.size+K.size);
  ck(n%3===0&&P.size===packing.length&&Y.size===parity.length&&K.size===pins.length&&pins.every(j=>Y.has(j)),"source");
  function replay(ids,c){for(let j of ids){pay();ck(Number.isInteger(j)&&j>=0&&j<C.length&&C[j].length===3&&new Set(C[j]).size===3,"original ID");for(let r of C[j]){pay();ck(r>=0&&r<n,"row");c[r]++}}}
  replay(P,a);replay(Y,b);ck(a.every(v=>v===0||v===1)&&b.every(v=>v>=1&&v%2===1),"dual source");
  let diff=[...P].filter(j=>!Y.has(j)).concat([...Y].filter(j=>!P.has(j))),seen=new Set(),rowSeen=new Uint8Array(n),components=[],Z=new Set([...P].filter(j=>Y.has(j))),rootBank=new Set([...P].filter(j=>Y.has(j)));
  for(let j of diff)for(let r of C[j]){pay();post[r].push(j)}
  let neutralRemoved=0,rootExcess=0,rootCount=0;
  for(let j of diff){pay();if(seen.has(j))continue;let Q=[j],rows=[],removed=[],introduced=[];seen.add(j);
   for(let at=0;at<Q.length;at++){let x=Q[at];pay();(P.has(x)?removed:introduced).push(x);for(let r of C[x]){pay();if(rowSeen[r])continue;rowSeen[r]=1;rows.push(r);for(let h of post[r]){pay();if(!seen.has(h)){seen.add(h);Q.push(h)}}}}
   let holes=rows.filter(r=>a[r]===0),excess=rows.reduce((v,r)=>v+(b[r]-1)/2,0),pinRoot=introduced.some(j=>K.has(j)),delta=introduced.length-removed.length;
   pay(rows.length+introduced.length);ck(3*delta===holes.length+2*excess,"component signed payment");
   let root=holes.length>0||pinRoot;if(root){rootCount++;rootExcess+=excess;for(let j of introduced){pay();Z.add(j)}for(let j of Q){pay();rootBank.add(j)}}
   else{neutralRemoved+=delta;for(let j of removed){pay();Z.add(j);rootBank.add(j)}}
   components.push({removed,introduced,rows,holes,excess,delta,root,pinRoot});
  }
  let counts=Array(n).fill(0);pay(n);replay(Z,counts);ck(counts.every(v=>v>=1&&v%2===1)&&pins.every(j=>Z.has(j))&&Z.size===Y.size-neutralRemoved,"rooted parity replay");
  ck(counts.reduce((s,v)=>s+(v-1)/2,0)===rootExcess,"rooted overpayment replay");
  return {status:Z.size===n/3?"WITNESS":"POINT",work,chosen:[...Z],weight:Z.size,neutralRemoved,rootExcess,rootCount,components,rootBank:[...rootBank]};
 }catch(e){if(e===stop)return {status:"UNKNOWN",work};throw e}
}

function verify(n,C,P,Y,pins,z){
 if(z.status==="UNKNOWN")return true;
 let a=Array(n).fill(0),b=Array(n).fill(0),c=Array(n).fill(0);for(let j of P)for(let r of C[j])a[r]++;for(let j of Y)for(let r of C[j])b[r]++;for(let j of z.chosen)for(let r of C[j])c[r]++;
 return new Set(z.chosen).size===z.chosen.length&&z.chosen.every(j=>P.includes(j)||Y.includes(j))&&pins.every(j=>z.chosen.includes(j))&&c.every(v=>v>=1&&v%2===1)&&z.weight===z.chosen.length&&z.weight<=Y.length&&z.rootExcess===(3*z.weight-n)/2&&z.neutralRemoved===Y.length-z.weight&&((z.status==="WITNESS")===c.every(v=>v===1));
}

function campaign(K){
 let seed=369731,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n},T={sources:0,queries:0,points:0,witness:0,strict:0,components:0,capChecks:0},ck=(v,s)=>{if(!v)throw Error(s)};
 // One hole component and one neutral excess component (three
 // identical original columns are distinct source IDs).
 let C0=[[0,1,2],[3,4,5],[3,4,5],[3,4,5]],P0=[1],Y0=[0,1,2,3],z0=K.weld(6,C0,P0,Y0);
 ck(z0.status==="WITNESS"&&z0.weight===2&&z0.neutralRemoved===2&&K.verify(6,C0,P0,Y0,[],z0),"strict rooted control");
 let z1=K.weld(6,C0,P0,Y0,[2]);ck(z1.status==="POINT"&&z1.weight===4&&K.verify(6,C0,P0,Y0,[2],z1),"immutable pin root control");
 for(let t=0;t<500;t++){let n=3*(2+rnd(6)),C=[],Y=[],P=[];
  // Construct only synthetic parity points, not actual source labels:
  // a random exact cover plus pairs of identical original triples.
  let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}
  for(let i=0;i<n;i+=3){Y.push(C.length);C.push(a.slice(i,i+3))}
  for(let q=0;q<1+rnd(5);q++){let b=new Set();while(b.size<3)b.add(rnd(n));Y.push(C.length,C.length+1);C.push([...b],[...b])}
  let ids=C.map((_,j)=>j),occ=new Set();for(let j of ids){if(rnd(3)===0&&C[j].every(r=>!occ.has(r))){P.push(j);C[j].forEach(r=>occ.add(r))}}
  for(let k=0;k<2;k++){let pins=k?Y.filter(()=>rnd(8)===0):[],z=K.weld(n,C,P,Y,pins);ck(z.status!=="UNKNOWN"&&K.verify(n,C,P,Y,pins,z),"weld replay");T.queries++;T[z.status==="WITNESS"?"witness":"points"]++;T.strict+=Number(z.neutralRemoved>0);T.components+=z.components.length;ck(K.weld(n,C,P,Y,pins,z.work-1).status==="UNKNOWN","cap");T.capChecks++}
  T.sources++;
 }return {T,controls:{strict:z0,pinned:z1}};
}

function actualReplay(sources,ret,prior,refresh,K,cap=100000){
 let results=[],ck=(v,s)=>{if(!v)throw Error(s)};
 for(let {seed,n,C} of sources){let hash=2166136261;for(let a of C)for(let r of a)hash=Math.imul(hash^r,16777619)>>>0;ck(hash===[1802515415,2953556593][seed-369],"source fingerprint");
 let carriers=ret.find(x=>x.seed===seed).closure.queue.map(x=>x.P),p=prior.find(x=>x.seed===seed),initial=[...new Set(carriers.flat())],states=new Map(),index=0;
 for(let a of p.attempts){let pins=carriers[a.i].slice(),B=new Set(initial);for(let h of a.trail){if(h.status==="UNKNOWN")states.set(index,{pins:pins.slice(),bank:[...B],i:a.i});for(let x of h.actions){if(x.kind==="release")pins=pins.filter(j=>j!==x.j);else B.add(x.j)}index++}}
 let T={seed,fingerprint:hash,carriers:carriers.length,points:0,pairs:0,strict:0,strictConditioned:0,minWeight:null,minConditioned:null,components:0,weldWitness:0,unionQueries:0,unionCore:0,unionUnknown:0,unionWitness:0,unionWork:0,examples:[],unionResults:[]},seen=new Set();
 for(let schedule of refresh){let r=schedule.results.find(x=>x.seed===seed);for(let detail of r.details){let Y=detail.lift?.point?.chosen;if(!Y)continue;let state=states.get(detail.index),pin=state.pins,B=new Set(state.bank);ck(Y.every(j=>B.has(j))&&pin.every(j=>Y.includes(j)),"retained actual parity point");T.points++;
  for(let i=0;i<carriers.length;i++){let P=carriers[i],z=K.weld(n,C,P,Y,pin);ck(K.verify(n,C,P,Y,pin,z),"conditioned component weld");T.pairs++;T.components+=z.components.length;T.strictConditioned+=Number(z.neutralRemoved>0);T.minConditioned=T.minConditioned===null?z.weight:Math.min(T.minConditioned,z.weight);if(z.status==="WITNESS")T.weldWitness++;
   let u=K.weld(n,C,P,Y,[]);ck(K.verify(n,C,P,Y,[],u),"unrestricted component weld");T.strict+=Number(u.neutralRemoved>0);if(T.minWeight===null||u.weight<T.minWeight){T.minWeight=u.weight;T.examples.push({schedule:schedule.opt.name,index:detail.index,carrier:i,input:Y.length,weight:u.weight,chosen:u.chosen,rootExcess:u.rootExcess})}
   if(i!==state.i)continue;
   let bank=[...new Set(P.concat(Y))].sort((a,b)=>a-b),key=pin.slice().sort((a,b)=>a-b).join(",")+"|"+bank.join(",");if(seen.has(key))continue;seen.add(key);T.unionQueries++;let z0=null,w=cap;
   try{let session=S.mixedSession(n,C,cap);z0=session.solve(pin,bank,session.left);w=session.work}catch(e){if(typeof e!=="symbol")throw e}
   T.unionWork+=w;
   if(z0?.status==="WITNESS"){let a=Array(n).fill(0);for(let j of z0.chosen)for(let r of C[j])a[r]++;ck(a.every(v=>v===1)&&pin.every(j=>z0.chosen.includes(j))&&z0.chosen.every(j=>bank.includes(j)),"actual union original witness");T.unionWitness++}
   else if(z0?.status==="CORE")T.unionCore++;else T.unionUnknown++;
   T.unionResults.push({schedule:schedule.opt.name,index:detail.index,bank:bank.length,work:w,status:z0?.status??"UNKNOWN",...(z0?.status==="WITNESS"?{chosen:z0.chosen}:z0?.status==="CORE"?{plus:z0.plus,minus:z0.minus}:{})});
  }
 }}results.push(T)
 }return results;
}
function actual(cap=100000){const G=require('./check_pnp_bidi_partition_synthesis_20261214.js'),ret=require('./receipts/pnp_collective_retained_escape_20261214.json').results,prior=require('./receipts/pnp_bidi_signed_original_core_20261214.json').results,refresh=require('./receipts/pnp_bidi_binary_parity_refresh_20261214.json').results,sources=[];G.wideCampaign({},0,(n,C,_,o)=>{if(n===192&&C.length===576&&o.seed<=370)sources.push({n,C,seed:o.seed});return {}});return actualReplay(sources,ret,prior,refresh,{weld,verify},cap)}
module.exports={weld,verify,campaign,actualReplay,actual};if(require.main===module)console.log(JSON.stringify(process.argv.includes('--actual')?actual():campaign({weld,verify})));
