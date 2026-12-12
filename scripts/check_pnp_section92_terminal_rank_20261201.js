// Section92: exact future-language quotient on the existing full-input tape graph.
function residualQuotient(g,B){
 const ck=(x,s)=>{if(!x)throw Error(s||"quotient")};ck(g.status==="EXACT"&&g.r===g.N&&g.allowed.every(x=>x===1));
 const N=g.N,classes=Array.from({length:N+1},()=>[]),keys=classes.map(()=>new Map()),byNode=[];
 function intern(p,s){B.pay();let key=JSON.stringify(s),m=keys[p];if(m.has(key))return m.get(key);let i=classes[p].length;m.set(key,i);classes[p].push(s);return i}
 const constants=Array.from({length:N+1},()=>[]);
 for(let p=N;p>=0;p--)for(let b=0;b<2;b++)constants[p][b]=intern(p,p===N?[b]:[constants[p+1][b],constants[p+1][b]]);
 for(let i=g.nodes.length-1;i>=0;i--){
  let z=g.nodes[i];B.pay(1+z.edges.length);
  if(z.q<0||z.t===g.T)byNode[i]=constants[z.p][Number(z.q===-2)];
  else if(z.edges.length===1&&z.edges[0].position===null){let e=z.edges[0];ck(e.to>i&&g.nodes[e.to].p===z.p);byNode[i]=byNode[e.to]}
  else {let e=z.edges.find(e=>e.input===0),f=z.edges.find(e=>e.input===1);ck(e&&f&&e.to>i&&f.to>i&&e.position===z.p&&f.position===z.p&&g.nodes[e.to].p===z.p+1&&g.nodes[f.to].p===z.p+1);byNode[i]=intern(z.p,[byNode[e.to],byNode[f.to]])}
 }
 const root=byNode[g.root],mass=classes.map(()=>new Map()),add=(m,i,c)=>{B.pay();m.set(i,(m.get(i)??0n)+c)};mass[0].set(root,1n);
 for(let p=0;p<N;p++)for(let [i,c] of mass[p])for(let j of classes[p][i])add(mass[p+1],j,c);
 for(let p=0;p<=N;p++)ck([...mass[p].values()].reduce((s,x)=>s+x,0n)===(1n<<BigInt(p)),"prefix incidence");
 const physical=Array.from({length:N+1},()=>new Set());
 for(let z of g.nodes)if(z.q>=0&&z.t<g.T&&g.table[z.q].read&&z.p<N)physical[z.p].add(z.key);
 function select(W){
  ck(Number.isSafeInteger(W)&&W>=1);let keep=mass.map(m=>new Set([...m].sort((a,b)=>a[1]>b[1]?-1:a[1]<b[1]?1:a[0]-b[0]).slice(0,W).map(x=>x[0])));
  let tails=mass.map((m,p)=>[...m].reduce((s,[i,c])=>s+(keep[p].has(i)?0n:c),0n) << BigInt(N-p));
  let live=new Map();if(keep[0].has(root))live.set(root,1n);
  for(let p=0;p<N;p++){let next=new Map();for(let [i,c] of live)for(let j of classes[p][i])if(keep[p+1].has(j))add(next,j,c);live=next}
  let survivors=[...live.values()].reduce((s,x)=>s+x,0n),reject=0n;for(let [i,c] of live)if(classes[N][i][0])reject+=c;
  return {keep,tails,survivors,reject}
 }
 function evalWord(x,keep=null){let i=root;for(let p=0;p<=N;p++){if(keep&&!keep[p].has(i))return -1;if(p===N)return classes[p][i][0];i=classes[p][i][Number((x>>BigInt(p))&1n)]}}
 return {N,classes,byNode,root,mass,width:mass.map(m=>m.size),physical:physical.map(s=>s.size),select,evalWord};
}
function campaign(K,G,tape,Q){
 const ck=(x,s)=>{if(!x)throw Error(s||"check")};let seed=920371;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let checks=0,pruned=0,rankChecks=0,fixtures=0,controls=[];
 function table(n,read,step){return Array.from({length:n},(_,q)=>({read:read(q),rows:Array.from({length:3},(_,v)=>Array.from({length:3},(_,x)=>step(q,v,x)))}))}
 function run(N,T,A,name){let B=new K.Work(400000000),zero=Array(N).fill(0),ones=Array(N).fill(1),g=G.tapeGraph(A,N,T,zero,ones,N,B);ck(g.status==="EXACT","graph "+name);let Q0=Q(g,B),M=G.machine(A),truth=[];
  for(let x=0;x<2**N;x++){let r=tape.run(M,j=>x>>j&1,N,T),v=Number(r.rows.at(-1)[3]===-2);ck(Q0.evalWord(BigInt(x))===v,"original terminal");truth.push(v);checks++}
  for(let p=0;p<=N;p++){
   let rows=Array.from({length:2**p},(_,x)=>{let z=0n;for(let y=0;y<2**(N-p);y++)if(truth[x+(y<<p)])z|=1n<<BigInt(y);return z});
   let distinct=new Set(rows.map(String)),basis=new Map();for(let x of rows)while(x){let k=x.toString(2).length-1;if(!basis.has(k)){basis.set(k,x);break}x^=basis.get(k)}
   ck(distinct.size===Q0.width[p]&&BigInt(distinct.size)<=1n<<BigInt(basis.size),"suffix rank");rankChecks++
  }
  let widths=[];for(let W of [1,2,4,16]){
   let q=Q0.select(W),r=0n,s=0n;for(let x=0;x<2**N;x++){let a=Q0.evalWord(BigInt(x),q.keep);if(a!==-1){s++;ck(a===truth[x],"one sided");if(a===1)r++}pruned++}
   ck(r===q.reject&&s===q.survivors&&((1n<<BigInt(N))-s)<=q.tails.reduce((a,b)=>a+b,0n),"tail union");
   widths.push({W,survive:String(s),reject:String(r),tail:String(q.tails.reduce((a,b)=>a+b,0n))});
  }
  fixtures++;if(name!=="random")controls.push({name,N,physicalPeak:Math.max(...Q0.physical),semanticPeak:Math.max(...Q0.width),graphNodes:g.nodes.length,widths});
 }
 for(let N of [4,6,8,10,12]){
  let parity=table(6,q=>(q>>1)===1,(q,v,x)=>{let p=q>>1,b=q&1;if(p===0)return [2+b,2,1];if(p===1)return x===2?[4+b,2,-1]:[2+b,x,1];return v===2?[b?-2:-1,2,0]:[4+(b^v),v,-1]});
  run(N,2*N+4,parity,"write-revisit parity");
  let h=N/2,equality=table(N,()=>true,(q,v,x)=>q<h?[q+1,x,q===h-1?0:1]:x!==v?[-2,v,0]:[q===N-1?-1:q+1,v,-1]);run(N,N,equality,"reverse equality");
 }
 for(let t=0;t<60;t++){let n=2+rnd(5),N=2+rnd(6),T=2*N+4,read=Array.from({length:n},()=>!!rnd(2));let A=table(n,q=>read[q],()=>[rnd(n+2)-2,rnd(3),rnd(3)-1]);run(N,T,A,"random")}
 return {status:"PASS",fixtures,checks,pruned,rankChecks,controls}
}
module.exports={residualQuotient,campaign};
if(require.main===module){const K=require('./check_pnp_mixed_source_certificate_20261129.js'),G=require('./check_pnp_section88_graph_consumers_20261201.js')(require('./modular_hyperfabric_wire.js'),K.Work,K.Refusal);console.log(JSON.stringify(campaign(K,G,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),residualQuotient),null,2))}
