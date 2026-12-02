// Section93: original terminal nonreject affine envelope and rank-sparse patch.
function envelope(G,g,B,depth=0,group="global"){
 const ck=(x,s)=>{if(!x)throw Error(s||"envelope")},bit=i=>1n<<BigInt(i),pivot=x=>x.toString(2).length-1;
 ck(g.status==="EXACT"&&g.r===g.N&&g.allowed.every(x=>x===1)&&g.N<=512&&depth>=0&&depth<=Math.min(4,g.N));
 const N=g.N,v=Array.from({length:g.nodes.length},()=>new Map()),groups=new Map(),stats={joins:0,rowAdds:0,rowOps:0,prefixClasses:0,terminals:0};
 function par(x){let b=0;while(x){B.pay();x&=x-1n;b^=1}return b}
 function add(M,x){stats.rowAdds++;while(x){B.pay();let p=pivot(x);if(!M.has(p)){M.set(p,x);return}x^=M.get(p);stats.rowOps++}}
 function merge(M,k,r,D,extra=0){B.pay();let h=M.get(k);if(!h){h={r,D:new Map()};M.set(k,h)}else{add(h.D,h.r^r);stats.joins++}for(let x of D.values())add(h.D,x);for(let j=extra;j<0;j++)B.pay()}
 merge(v[g.root],0,0n,new Map());
 for(let i=0;i<g.nodes.length;i++){
  let z=g.nodes[i];for(let [tag,h] of v[i]){
   B.pay();stats.prefixClasses++;
   if(z.q<0||z.t===g.T){
    if(z.q===-2)continue;
    stats.terminals++;
    // Pad each unread bit; if it belongs to the selected prefix partition,
    // split it explicitly, not as a free dimension in the wrong group.
    let missing=Math.max(0,depth-z.p),all=1<<missing;
    for(let w=0;w<all;w++){let r=h.r,tag1=tag,D=new Map(h.D);
     for(let j=z.p;j<depth;j++)if(w>>(j-z.p)&1){r|=bit(j);tag1|=1<<j}
     for(let j=Math.max(z.p,depth);j<N;j++)add(D,bit(j));
     let k=JSON.stringify([tag1,group==="global"?0:group==="position"?z.p:i]);merge(groups,k,r,D);
    }
    continue
   }
   for(let e of z.edges){B.pay();ck(e.to!==null&&e.to>i);
    let tag1=tag,r=h.r;if(e.position!==null&&e.input){r|=bit(e.position);if(e.position<depth)tag1|=1<<e.position}merge(v[e.to],tag1,r,h.D)}
  }
 }
 const rows=[];
 for(let [key,{r,D}] of groups){
  let eq=[],piv=[...D.keys()].sort((a,b)=>a-b);
  for(let i=0;i<N;i++)if(!D.has(i)){let x=bit(i);for(let p of piv){B.pay();if(par(x&D.get(p)))x|=bit(p)}eq.push([x,par(x&r)])}
  for(let [x,b] of eq){ck(par(x&r)===b);for(let u of D.values())ck(!par(x&u),"orthogonal")}
  ck(eq.length+D.size===N);rows.push({key,rank:D.size,rep:r,eq})
 }
 return {rows,stats}
}
function patchOutside(g,H,selective,factorSupport,B,cap=128,anchor=0n){
 const bit=i=>1n<<BigInt(i),par=x=>{let b=0;while(x){B.pay();x&=x-1n;b^=1}return b},ck=(x,s)=>{if(!x)throw Error(s||"patch")};
 let q=factorSupport(selective,g.N,H.rows.map(x=>x.eq),[],cap,true);
 if(q.witness===null)return {status:"UNKNOWN",envelopeStatus:q.status,lo:String(q.lo),hi:String(q.hi),solver:q.stats};
 let constraints=[];for(let h of H.rows){let e=h.eq.find(([a,b])=>par(a&q.witness)!==b);ck(e,"outside envelope");constraints.push([e[0],e[1]^1^par(e[0]&anchor)])}
 const M=new Map();for(let [a,b] of constraints){while(a){B.pay();let p=a.toString(2).length-1,v=M.get(p);if(!v){M.set(p,[a,b]);break}a^=v[0];b^=v[1]}ck(a||!b,"consistent outside")}
 let delta=0n;for(let [p,[a,b]] of [...M].sort((a,b)=>a[0]-b[0]))if(par(a&delta)!==b)delta|=bit(p);
 let word=anchor^delta;ck(H.rows.every(h=>h.eq.some(([a,b])=>par(a&word)!==b)),"original hull");
 let weight=0;for(let x=delta;x;x&=x-1n)weight++;ck(weight<=M.size&&M.size<=constraints.length);
 let originalPatch=word^g.anchor.reduce((x,b,i)=>b?x|bit(i):x,0n);
 // Reopen on original transition edges, independently of the envelope.
 return {status:"WITNESS",word,originalPatch,weight,rank:M.size,selected:constraints.length,solver:q.stats}
}
function campaign(K,G,tape,S,F,envelope,patchOutside){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i),par=x=>{let v=0;while(x){x&=x-1n;v^=1}return v};
 function table(n,read,step){return seq(n).map(q=>({read:read(q),rows:seq(3).map(v=>seq(3).map(x=>step(q,v,x)))}))}
 let seed=930371;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let fixtures=0,original=0,coverage=0,rankChecks=0,verified=0,unknown=0,controls=[];
 function test(N,T,A,name){let B=new K.Work(400000000),g=G.tapeGraph(A,N,T,seq(N).map(()=>0),seq(N).map(()=>1),N,B);ck(g.status==="EXACT");let M=G.machine(A),truth=[],term=[];
  for(let x=0;x<2**N;x++){let r=tape.run(M,i=>x>>i&1,N,T),q=r.rows.at(-1)[3],id=g.root;while(g.nodes[id].edges.length){let z=g.nodes[id],read=z.q>=0&&g.table[z.q].read&&z.p<N,e=z.edges.find(e=>e.input===(read?x>>z.p&1:2));ck(e&&e.to!==null);id=e.to}
   ck(g.nodes[id].q===q);truth.push(q===-2);term.push(id);original++}
  let results=[];
  for(let [depth,group] of [[0,"global"],[0,"position"],[Math.min(2,N),"position"]]){
   let H=envelope(G,g,B,depth,group),ref=new Map();
   for(let x=0;x<truth.length;x++)if(!truth[x]){
    let k=JSON.stringify([x&((1<<depth)-1),group==="global"?0:g.nodes[term[x]].p]);if(!ref.has(k))ref.set(k,[]);ref.get(k).push(BigInt(x));
    let h=H.rows.find(h=>h.key===k);ck(h&&h.eq.every(([a,b])=>par(a&BigInt(x))===b),"nonreject covered");coverage++
   }
   ck(ref.size===H.rows.length,"groups");
   for(let h of H.rows){let vals=ref.get(h.key),base=vals[0],D=new Map();for(let x of vals){x^=base;while(x){let p=x.toString(2).length-1;if(!D.has(p)){D.set(p,x);break}x^=D.get(p)}}ck(D.size===h.rank,"exact affine hull");rankChecks++}
   let q=patchOutside(g,H,S.selective,F.factorSupport,B,128);
   if(q.status==="WITNESS"){ck(truth[Number(q.word)]);let replay=G.reopenTape(g,q.originalPatch,B);ck(replay.terminal===-2&&tape.run(M,i=>Number(q.word>>BigInt(i)&1n),N,T).rows.at(-1)[3]===-2);verified++}
   else unknown++;
   results.push({depth,group,hulls:H.rows.length,maxRank:Math.max(0,...H.rows.map(h=>h.rank)),status:q.status,weight:q.weight??null,rank:q.rank??null,selected:q.selected??null,word:q.word===undefined?null:String(q.word),envelopeStatus:q.envelopeStatus??null,stats:H.stats});
  }
  fixtures++;if(name!=="random")controls.push({name,N,T,graph:g.nodes.length,nonreject:truth.filter(x=>!x).length,results})
 }
 for(let N of [4,6,8,10,12]){let h=N/2,A=table(N,()=>true,(q,v,x)=>q<h?[q+1,x,q===h-1?0:1]:x!==v?[-2,v,0]:[q===N-1?-1:q+1,v,-1]);test(N,N,A,"reverse equality")}
 // Accept on two affine branches, global hull full; distinct stop positions
 // retain the actual disjunction without requiring terminal function equality.
 for(let N of [4,8,12]){let A=table(4,()=>true,(q,v,x)=>q===0?[x?2:1,2,0]:q===1?[x?-2:-1,2,0]:q===2?[3,2,0]:[x?-2:-1,2,0]);test(N,4,A,"two stop-position affine fibres")}
 // All accepting paths merge to one terminal: global and position hull full.
 for(let N of [4,8]){let A=table(3,()=>true,(q,v,x)=>q===0?[x?2:1,2,0]:[q===2&&x?-2:-1,2,0]);test(N,2,A,"nonlinear full hull")}
 for(let t=0;t<60;t++){let q=2+rnd(5),N=2+rnd(6),T=2*N+4,R=seq(q).map(()=>!!rnd(2)),A=table(q,i=>R[i],()=>[rnd(q+2)-2,rnd(3),rnd(3)-1]);test(N,T,A,"random")}
 return {status:"PASS",fixtures,original,coverage,rankChecks,verified,unknown,controls}
}
module.exports={envelope,patchOutside,campaign};
if(require.main===module){const K=require('./check_pnp_mixed_source_certificate_20261129.js'),G=require('./check_pnp_section88_graph_consumers_20261201.js')(require('./modular_hyperfabric_wire.js'),K.Work,K.Refusal);console.log(JSON.stringify(campaign(K,G,require('./check_pnp_actual_tape_hyperfabric_20261130.js')(true),require('./check_pnp_section89_selective_support_20261201.js'),require('./check_pnp_section90_factor_support_20261201.js'),envelope,patchOutside),null,2))}
