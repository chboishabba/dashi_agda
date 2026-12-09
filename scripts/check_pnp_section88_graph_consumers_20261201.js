// Section88: source-indexed graph-native defect and patch consumers.
// #1559 wire donor used for exact state-key support/sign packing, not its
// modular leaf schema. Local graph admission is scoped to one exact source.
// Logical work and actual key bytes; not a physical bit-clock theorem.
function kernel(Wire,Work,Refusal){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 const width=x=>x.toString(2).length+1,bit=i=>1n<<BigInt(i),seq=n=>Array.from({length:n},(_,i)=>i);
 function key(values,B,stats){
  let trits=[];
  for(let v of values){v=BigInt(v);ck(v>=0n);let w=width(v);B.pay(1+w*w);let a=Wire.digits(v);for(let _ of a)trits.push(1);trits.push(0,...a)}
  if(trits.length>1000000)throw new Refusal("wire trits");
  B.pay(1+3*trits.length);let bytes=Wire.pack(trits),s="";
  for(let v of bytes)s+=v.toString(16).padStart(2,"0");
  B.pay(1+bytes.length);stats.keyBytes+=bytes.length;return s;
 }
 function choose(n,d,B){let a=[1n];for(let i=1;i<=d;i++){let p=a[i-1];B.pay(1+width(p)*width(BigInt(n+1)));a.push(i>n?0n:p*BigInt(n-i+1)/BigInt(i))}return a}
 const add=(a,b,B)=>{B.pay(1+Math.max(width(a),width(b)));return a+b};
 const mul=(a,b,B)=>{B.pay(1+width(a)*width(b));return a*b};
 function convolve(a,b,d,B){let r=Array(d+1).fill(0n);for(let i=0;i<=d;i++)for(let j=0;j<=d-i&&j<b.length;j++)if(a[i]&&b[j])r[i+j]=add(r[i+j],mul(a[i],b[j],B),B);return r}
 // A forbidden event is conjunction of affine rows. Only exact syntactic
 // cofactor equality is merged (not a heuristic similarity). Conflicting
 // duplicate normals and constant rows resolved immediately.
 function cofactor(R,mask,b,B){
  let D=new Map();for(let [a,v] of R){B.pay(1+width(a));if(a&mask){a^=mask;v^=b}if(!a){if(v)return null;continue}if(D.has(a)&&D.get(a)!==v)return null;D.set(a,v)}
  return [...D].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)
 }
 const rowKey=R=>R.map(([a,b])=>a+":"+b).join(",");
 function reduce(events,pins,mask,b,B){
  let P=cofactor(pins,mask,b,B);if(P===null)return null;
  let D=new Map(),shift=0,dead=0;
  for(let [R,m] of events){let S=cofactor(R,mask,b,B);B.pay(1+width(BigInt(m)));if(S===null){dead+=m;continue}if(!S.length){shift+=m;continue}
   let k=rowKey(S),v=D.get(k);B.pay(1+k.length);D.set(k,[S,m+(v?.[1]??0)])}
  let E=[...D].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0).map(x=>x[1]);
  return {pins:P,events:E,shift,dead}
 }
 function normalMoments(flats,pins,coords,d,B){
  let stats={keyBytes:0,storedKeyBytes:0,nodes:0,edges:0,merges:0,zeroEdges:0,peak:0,foldReads:0,foldUpdates:0,complete:0};
  const seen=()=>new Map(),nodes=[],layers=[];
  function identify(time,S,M){
   // Native sparse normal key: encode support indices, not a dense
   // binary mask as a huge natural. Every row and list length explicit.
   let v=[time,S.pins.length];
   function row(a,b){let I=[];while(a){let c=a&-a;B.pay(1+width(a));I.push(c.toString(2).length-1);a^=c}v.push(b,I.length,...I)}
   for(let [a,b] of S.pins)row(a,b);
   v.push(S.events.length);
   for(let [R,m] of S.events){v.push(m,R.length);for(let [a,b] of R)row(a,b)}
   let k=key(v,B,stats);if(M.has(k)){stats.merges++;return M.get(k)}
   B.pay(1+v.length);let id=nodes.length;nodes.push({time,pins:S.pins,events:S.events,edges:[],key:k});M.set(k,id);stats.nodes++;stats.storedKeyBytes+=k.length/2;return id
  }
  // Common unstarted suffix is fixed by time, not copied into every key.
  // Original event occurrence IDs remain in the activation ledger.
  let pos=new Map(coords.map((x,i)=>[x,i])),schedule=seq(coords.length).map(()=>[]),activation=seq(coords.length).map(()=>[]),constant=[],vanished=[];
  ck(pos.size===coords.length,"unique coordinates");
  let rootS=reduce([],pins,0n,0,B);
  if(rootS===null)return {moments:Array(d+1).fill(0n),zeroCount:0n,witness:null,...stats};
  for(let j=0;j<flats.length;j++){
   let R=cofactor(flats[j],0n,0,B);
   if(R===null){rootS.dead++;vanished.push(j);continue}
   if(!R.length){rootS.shift++;constant.push(j);continue}
   let first=coords.length;for(let [a,b] of R)while(a){let u=a&-a,i=u.toString(2).length-1;B.pay(1+width(a));ck(pos.has(i),"normal coordinate");first=Math.min(first,pos.get(i));a^=u}
   ck(first<coords.length);schedule[first].push([R,1]);activation[first].push(j);
  }
  let M=seen(),root=identify(0,rootS,M);layers.push([...M.values()]);
  for(let t=0;t<coords.length;t++){
   let Q=seen(),mask=bit(coords[t]);for(let id of M.values())for(let b of [0,1]){
    let z=nodes[id],S=reduce(z.events.concat(schedule[t]),z.pins,mask,b,B);B.pay();
    if(S===null){z.edges.push({bit:b,to:null,shift:0,dead:0});stats.zeroEdges++;stats.edges++;continue}
    let to=identify(t+1,S,Q);z.edges.push({bit:b,to,shift:S.shift,dead:S.dead});stats.edges++;
   }M=Q;layers.push([...M.values()]);stats.peak=Math.max(stats.peak,M.size);stats.complete=t+1
  }
  let table=[],zero=[],choice=[];
  for(let i=nodes.length-1;i>=0;i--){let z=nodes[i],P=Array(d+1).fill(0n),count=0n,w=null;
   if(z.time===coords.length){ck(!z.events.length&&!z.pins.length,"closed source");P[0]=1n;count=1n}
   else for(let e of z.edges){B.pay();if(e.to===null)continue;stats.foldReads++;let Q=convolve(table[e.to],choose(e.shift,d,B),d,B);for(let j=0;j<=d;j++)P[j]=add(P[j],Q[j],B);
    if(e.shift===0&&zero[e.to]){count=add(count,zero[e.to],B);if(w===null)w=e.bit}}
   table[i]=P;zero[i]=count;choice[i]=w;stats.foldUpdates++;
  }
  let moments=convolve(table[root],choose(rootS.shift,d,B),d,B),zeroCount=rootS.shift?0n:zero[root],witness=null;
  if(zeroCount){witness=0n;for(let id=root;nodes[id].time<coords.length;){let z=nodes[id],e=z.edges.find(e=>e.bit===choice[id]);ck(e&&e.to!==null&&e.shift===0);if(e.bit)witness|=bit(coords[z.time]);id=e.to;B.pay(1+width(witness))}
   ck(pins.every(([a,b])=>par(a&witness)===b)&&flats.every(R=>!R.every(([a,b])=>par(a&witness)===b)),"flat witness")}
  // Preserve compact original paths: each edge gives original coordinate,
  // bit, number of newly completed/vanished original event occurrences.
  // Per-occurrence identity reconstructible by replay on original flats.
  const graph={coords,root,initialShift:rootS.shift,initialDead:rootS.dead,activation,constant,vanished,nodes:nodes.map(z=>({time:z.time,key:z.key,edges:z.edges})),layers};
  return {moments,zeroCount,witness,graph,...stats};
 }
 function par(a){let x=0;while(a){a&=a-1n;x^=1}return x}
 // Literal one-way input, one semi-infinite tape. Explicit finite table,
 // source-bound query graph. Horizon cone deletion is safe since unit head
 // movement cannot read that cell before the last allowed transition.
 function tapeGraph(table,N,T,anchor,allowed,r,B,trim=true){
  let stats={keyBytes:0,storedKeyBytes:0,nodes:0,edges:0,merges:0,zeroEdges:0,peak:1,dropped:0,complete:0};
  ck(Number.isSafeInteger(N)&&N>=0&&Number.isSafeInteger(T)&&T>=0&&Number.isSafeInteger(r)&&r>=0&&r<=N&&anchor.length===N&&allowed.length===N&&anchor.every(x=>x===0||x===1)&&allowed.every(x=>x===0||x===1));
  ck(Array.isArray(table)&&table.length>0);
  for(let z of table){ck(typeof z.read==="boolean"&&z.rows.length===3);for(let a of z.rows){ck(a.length===3);for(let [q,w,d] of a)ck(Number.isSafeInteger(q)&&q>=-2&&q<table.length&&[0,1,2].includes(w)&&[-1,0,1].includes(d))}}
  let nodes=[],M=new Map(),layers=[],terminal=[];
  function admit(t,q,h,p,mem,min,Q){
   let dropped=[],R=[];
   for(let [j,v] of mem){B.pay();if(trim&&(q<0||t===T||Math.abs(j-h)>=T-t)){dropped.push([j,v]);stats.dropped++}else R.push([j,v])}
   R.sort((a,b)=>a[0]-b[0]);B.pay(1+R.length*Math.ceil(Math.log2(R.length+1)));
   let k=key([t,q+2,h,p,R.length,...R.flat()],B,stats),id=Q.get(k);
   if(id!==undefined){let z=nodes[id];z.min=Math.min(z.min,min);stats.merges++;return {id,dropped}}
   id=nodes.length;nodes.push({t,q,h,p,mem:R,min,key:k,edges:[]});Q.set(k,id);stats.nodes++;stats.storedKeyBytes+=k.length/2;return {id,dropped}
  }
  let root=null;
  try{B.pay(1+N+table.length*30);root=admit(0,0,0,0,[],0,M).id;layers.push([...M.values()]);
  for(let t=0;t<=T;t++){
   let Q=new Map();
   for(let id of M.values()){
    let z=nodes[id];if(z.q<0||t===T){terminal.push(id);continue}
    let read=table[z.q].read&&z.p<N,p=z.p+Number(read),v=new Map(z.mem).get(z.h)??2;
    let choices=read?allowed[z.p]?[0,1]:[anchor[z.p]]:[2];
    for(let x of choices){let cost=Number(read&&x!==anchor[z.p]);B.pay();
     if(z.min+cost>r){z.edges.push({to:null,input:x,position:read?z.p:null,cost,reason:"radius"});stats.edges++;stats.zeroEdges++;continue}
     let [q,w,d]=table[z.q].rows[v][x],h=Math.max(0,z.h+d),mem=new Map(z.mem);B.pay(1+z.mem.length);
     if(w===2)mem.delete(z.h);else mem.set(z.h,w);
     let a=admit(t+1,q,h,p,mem,z.min+cost,Q);z.edges.push({to:a.id,input:x,position:read?z.p:null,cost,read:v,write:w,move:d,dropped:a.dropped});stats.edges++;
    }
   }
   stats.complete=t;if(!Q.size)break;M=Q;layers.push([...M.values()]);stats.peak=Math.max(stats.peak,M.size)
  }
  return {status:'EXACT',table,N,T,anchor,allowed,r,trim,root,nodes,layers,terminal,stats};
  }catch(e){if(e instanceof Refusal)return {status:'UNKNOWN',reason:e.message,table,N,T,anchor,allowed,r,trim,root,nodes,layers,terminal,stats};throw e}
 }
 // Fold signed counts by Hamming grade. Graph is constructed once and
 // reused for different signed character marks. Both signs retained.
 function tapeFold(G,marks,B){
  ck(G.status==='EXACT','incomplete graph');
  const {N,r,nodes,anchor,allowed}=G;
  ck(marks.length===N&&marks.every((x,i)=>(x===0||x===1)&&(!x||allowed[i])));
  let stats={updates:0,reads:0,suffixUpdates:0,zeroBins:0},v=[],rep=[],suffix=[];
  const blank=()=>seq(r+1).map(()=>[0n,0n]);
  suffix[N]=blank();suffix[N][0][0]=1n;
  for(let p=N-1;p>=0;p--){let S=blank();for(let j=0;j<=r;j++)for(let s=0;s<2;s++){B.pay();S[j][s]=add(S[j][s],suffix[p+1][j][s],B);if(allowed[p]&&j<r)S[j+1][s^marks[p]]=add(S[j+1][s^marks[p]],suffix[p+1][j][s],B)}suffix[p]=S;stats.suffixUpdates++}
  let totals={reject:blank(),accept:blank(),live:blank()},candidate=null;
  v[G.root]=blank();v[G.root][0][0]=1n;rep[G.root]=0n;
  // Store a representative with MINIMAL prefix cost at each state.
  for(let i=0;i<nodes.length;i++){let z=nodes[i],P=v[i]??blank();stats.updates++;let min=P.findIndex(a=>a[0]||a[1]);ck(min===z.min,"min prefix");
   if(z.q<0||z.t===G.T){
    let label=z.q===-2?"reject":z.q===-1?"accept":"live",Q=totals[label],S=suffix[z.p];
    for(let j=0;j<=r;j++)for(let k=0;k<=r-j;k++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(P[j][a]&&S[k][b])Q[j+k][a^b]=add(Q[j+k][a^b],mul(P[j][a],S[k][b],B),B);
    if(label==="reject"&&(candidate===null||min<candidate.cost))candidate={cost:min,patch:rep[i],terminal:i};continue
   }
   for(let e of z.edges){B.pay();if(e.to===null)continue;stats.reads++;let Q=v[e.to]??(v[e.to]=blank()),sgn=e.cost?marks[e.position]:0;
    for(let j=0;j+e.cost<=r;j++)for(let s=0;s<2;s++){Q[j+e.cost][s^sgn]=add(Q[j+e.cost][s^sgn],P[j][s],B)}
    let t=nodes[e.to];if(min+e.cost===t.min&&rep[e.to]===undefined)rep[e.to]=rep[i]^(e.cost?bit(e.position):0n)
   }
  }
  for(let a of Object.values(totals))for(let [p,n] of a)if(p===n)stats.zeroBins++;
  for(let j=0;j<=r;j++)ck(Object.values(totals).reduce((a,z)=>a+z[j][0]+z[j][1],0n)===suffix[0][j][0]+suffix[0][j][1],"path multiplicity");
  return {totals,candidate,stats};
 }
 function machine(table){return {read:q=>table[q].read,step:(q,v,x)=>table[q].rows[v][x]}}
 // Independent source replay for a normal graph. Check representative
 // original prefixes on every edge, not just cached aggregate equality.
 // Equal live residuals plus a common activation suffix prove that this
 // representative suffices for checking every occurrence of the node.
 function verifyNormal(flats,pins,coords,z,d,B){
  try{
   const H=z.graph;if(!H)return false;
   const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
   const root=H.root,A=H.nodes,rep=new Map([[root,0n]]),prefix=[0n];
   ck(eq(H.coords,coords)&&root===0&&A.length>0&&A[0].time===0);
   for(let i of coords)prefix.push(prefix.at(-1)|bit(i));
   function residual(R,mask,x){
    let pairs=[];
    for(let [a,b] of R){B.pay(1+width(a));let c=a&x,p=0;while(c){B.pay();c&=c-1n;p^=1}
     a&=~mask;b^=p;if(a===0n){if(b)return null}else pairs.push([a,b])}
    pairs.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]-b[1]);let out=[];
    for(let v of pairs){let w=out.at(-1);if(w&&w[0]===v[0]){if(w[1]!==v[1])return null}else out.push(v)}return out
   }
   const starts=flats.map(R=>{let P=residual(R,0n,0n);if(P===null)return -2;if(!P.length)return -1;let u=P.reduce((a,[b])=>a|b,0n),t=coords.findIndex(i=>Boolean(u&bit(i)));ck(t>=0);return t});
   ck(eq(H.activation,seq(coords.length).map(t=>seq(flats.length).filter(i=>starts[i]===t)))&&eq(H.constant,seq(flats.length).filter(i=>starts[i]===-1))&&eq(H.vanished,seq(flats.length).filter(i=>starts[i]===-2)));
   function direct(t,x){
    let P=residual(pins,prefix[t],x);if(P===null)return null;
    let E=new Map(),completed=0,dead=0;
    for(let i=0;i<flats.length;i++){B.pay();if(starts[i]>=t)continue;
     let R=residual(flats[i],prefix[t],x);if(R===null){dead++;continue}if(!R.length){completed++;continue}
     let k=R.map(([a,b])=>a+":"+b).join(","),v=E.get(k);E.set(k,[R,1+(v?.[1]??0)]);
    }
    let v=[t,P.length];function row([a,b]){let I=coords.filter(i=>Boolean(a&bit(i))).sort((a,b)=>a-b);B.pay(1+coords.length);v.push(b,I.length,...I)}
    for(let p of P)row(p);v.push(E.size);
    for(let [k,[R,m]] of [...E].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)){v.push(m,R.length);for(let p of R)row(p)}
    return {values:v.map(String),completed,dead};
   }
   function decode(k){
    ck(typeof k==="string"&&/^(?:[0-9a-f]{2})+$/.test(k));B.pay(1+k.length);let bytes=Uint8Array.from(k.match(/../g).map(x=>parseInt(x,16))),a=Wire.unpack(bytes),p=0,V=[];
    while(p<a.length){let n=0;while(a[p]===1){n++;p++}ck(a[p++]===0&&p+n<=a.length);let z=0n;if(n)ck(a[p+n-1]===1);
     for(let i=n-1;i>=0;i--){B.pay(1+width(z));z=3n*z+BigInt(a[p+i])}p+=n;ck(z>=0n);V.push(String(z))}
    return V
   }
   let first=direct(0,0n);ck(first&&first.completed===H.initialShift&&first.dead===H.initialDead);
   for(let i=0;i<A.length;i++){
    B.pay();let q=A[i],x=rep.get(i);ck(x!==undefined);let p=direct(q.time,x);ck(p&&eq(decode(q.key),p.values));
    if(q.time===coords.length){ck(!q.edges.length);continue}
    ck(q.edges.length===2&&q.edges[0].bit===0&&q.edges[1].bit===1);
    for(let e of q.edges){let y=x|(e.bit?bit(coords[q.time]):0n),c=direct(q.time+1,y);
     if(c===null){ck(e.to===null);continue}
     ck(e.to!==null&&e.to>i&&A[e.to].time===q.time+1&&eq(decode(A[e.to].key),c.values)&&e.shift===c.completed-p.completed&&e.dead===c.dead-p.dead);
     if(!rep.has(e.to))rep.set(e.to,y)
    }
   }
   // Independently accumulate the defect-count polynomial FORWARD, using
   // integer binomial shifts. Exact zero consumer separate from moments.
   let P=[],Z=[];P[root]=choose(H.initialShift,d,B);Z[root]=H.initialShift?0n:1n;
   let out=Array(d+1).fill(0n),count=0n;
   for(let i=0;i<A.length;i++){
    let q=A[i],a=P[i];ck(a);
    if(q.time===coords.length){for(let j=0;j<=d;j++)out[j]=add(out[j],a[j],B);count=add(count,Z[i],B);continue}
    for(let e of q.edges)if(e.to!==null){let b=P[e.to]??(P[e.to]=Array(d+1).fill(0n)),v=convolve(a,choose(e.shift,d,B),d,B);for(let j=0;j<=d;j++)b[j]=add(b[j],v[j],B);Z[e.to]=add(Z[e.to]??0n,e.shift?0n:Z[i],B)}
   }
   return out.every((v,i)=>v===z.moments[i])&&count===z.zeroCount;
  }catch(e){if(e instanceof Refusal)throw e;return false}
 }
 // Reopen one original patch from the source-owned graph. Untrimmed
 // literal memory is maintained independently; dropped values checked.
 function reopenTape(G,patch,B){
  ck(G.status==="EXACT"&&typeof patch==="bigint"&&patch>=0n&&patch<(1n<<BigInt(G.N)));
  let bits=G.anchor.map((b,i)=>b^Number((patch>>BigInt(i))&1n)),cost=bits.reduce((a,b,i)=>a+Number(b!==G.anchor[i]),0);ck(cost<=G.r&&bits.every((b,i)=>b===G.anchor[i]||G.allowed[i]));
  let q=0,h=0,p=0,t=0,mem=new Map(),id=G.root,trace=[];
  for(;;){
   let z=G.nodes[id];B.pay(1+mem.size+z.mem.length);ck(z.t===t&&z.q===q&&z.h===h&&z.p===p);
   let expected=[...mem].filter(([j])=>!G.trim||q>=0&&t<G.T&&Math.abs(j-h)<G.T-t).sort((a,b)=>a[0]-b[0]);ck(JSON.stringify(expected)===JSON.stringify(z.mem),"live tape replay");
   if(q<0||t===G.T)return {terminal:q,steps:t,cost,trace};
   let read=G.table[q].read&&p<G.N,x=read?bits[p]:2,v=mem.get(h)??2,[qq,w,d]=G.table[q].rows[v][x],e=z.edges.find(e=>e.input===x);
   ck(e&&e.to!==null&&e.read===v&&e.write===w&&e.move===d&&e.position===(read?p:null)&&e.cost===Number(read&&x!==G.anchor[p]),"original edge");
   if(w===2)mem.delete(h);else mem.set(h,w);
   let hh=Math.max(0,h+d),pp=p+Number(read),dropped=z.mem.filter(([j])=>j!==h||w!==2).map(([j,v])=>[j,j===h?w:v]);
   if(w!==2&&!z.mem.some(([j])=>j===h))dropped.push([h,w]);
   dropped=dropped.filter(([j])=>G.trim&&(qq<0||t+1===G.T||Math.abs(j-hh)>=G.T-t-1));
   ck(JSON.stringify(dropped.sort((a,b)=>a[0]-b[0]))===JSON.stringify(e.dropped.slice().sort((a,b)=>a[0]-b[0])),"dropped receipt");
   B.pay(1+dropped.length);trace.push({time:t,from:id,to:e.to,q,h,p,input:x,read:v,write:w,move:d,dropped:e.dropped});
   q=qq;h=hh;p=pp;t++;id=e.to
  }
 }
 return {normalMoments,tapeGraph,tapeFold,machine,key,verifyNormal,reopenTape};
}
module.exports=kernel;
