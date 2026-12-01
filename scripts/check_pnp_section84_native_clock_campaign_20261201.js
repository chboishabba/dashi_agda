// Section84 differential source clocks, guard priority, signed digit receipts.
function campaign(K,tape,G){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 let rng=84369,rand=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>8)%n};
 const M=rows=>({read:q=>rows[q].read,step:(q,v,x)=>rows[q].table[v][x]});
 let tapePoints=0,tapeEdges=0,guardEdges=0,halt=0,partial=0,nativeUnknown=0,charged={};
 for(let k=0;k<150;k++){
  let Q=1+rand(5),rows=Array.from({length:Q},()=>({read:!!rand(2),table:Array.from({length:3},()=>Array.from({length:3},()=>[rand(Q+2)-2,rand(3),rand(3)-1]))}));
  let m=M(rows),N=4,T=1+rand(24),Z=G.observe(m,N,T,3000000);ck(Z.reason!=="work");
  for(let x=0;x<1<<N;x++){
   let input=Array.from({length:N},(_,i)=>x>>i&1),b=i=>input[i],s=K.tapeRun(rows,input,T,1000000),r=tape.run(m,b,N,T);
   ck(s.time===r.rows.length-1&&s.trace.length===s.time,"clock");
   ck((s.terminal??Number(K.value(s.state.q)))===r.rows.at(-1)[3],"terminal");
   let cells=new Map();for(let i=0;i<s.trace.length;i++){
    let e=s.trace[i],[t,h,p,q]=r.rows[i];ck(e.from.join()===r.rows[i].join()&&e.to.join()===r.rows[i+1].join(),"native indexed edge");
    ck(e.read===(cells.get(h)??2)&&e.input===(m.read(q)&&p<N?b(p):2),"native symbols");
    let [qq,w,d]=m.step(q,e.read,e.input);ck(w===e.write&&d===e.move);cells.set(h,w);
    let L=Z.trace[i],es=L.edges.filter(e=>e.from===[q,h,p].join(":")&&G.evaluate(Z.arena,e.guard,b));ck(es.length===1&&es[0].write===w&&es[0].to===[qq,r.rows[i+1][1],r.rows[i+1][2]].join(":"),"guarded edge");guardEdges++;tapeEdges++;
   }
   let v=s.state,un=x=>x===0?2:x===-1?0:1;
   ck(un(v.a)===(cells.get(v.h)??2));let h=v.h-1;for(let p=v.l;p;p=p.tail,h--)ck(un(p.x)===(cells.get(h)??2));ck(h===-1,"left origin");
   h=v.h+1;for(let p=v.r;p;p=p.tail,h++)ck(un(p.x)===(cells.get(h)??2));for(let [j,a] of cells)if(j>=h)ck(a===2,"omitted right");
   ck(Object.values(s.parts).reduce((a,b)=>a+b,0)===s.work);for(let [j,v] of Object.entries(s.parts))charged[j]=(charged[j]??0)+v;
   tapePoints++;halt+=Number(s.status==="HALTED");partial+=Number(s.status==="UNRESOLVED");
   let low=K.tapeRun(rows,input,T,0);ck(low.status==="UNKNOWN"&&low.time===0);nativeUnknown++;
  }
 }
 // Long literal source: write one symbol per input, then revisit in reverse.
 let rows=[{read:true,table:Array.from({length:3},()=>[[0,0,1],[0,1,1],[1,2,-1]])},{read:false,table:Array.from({length:3},(_,v)=>Array.from({length:3},()=>v===2?[-2,2,0]:[1,v,-1]))}];
 // Start at origin and put marker at cell0; the reverse loop needs a distinct
 // left marker, so use the existing start phase instead.
 rows=[{read:false,table:Array.from({length:3},()=>Array.from({length:3},()=>[1,2,1]))},{read:true,table:Array.from({length:3},()=>[[1,0,1],[1,1,1],[2,2,-1]])},{read:false,table:Array.from({length:3},(_,v)=>Array.from({length:3},()=>v===2?[-2,2,0]:[2,v,-1]))}];
 let long=[];for(let N of [64,256,1024,4096]){
  let input=Array.from({length:N},(_,i)=>i%2),s=K.tapeRun(rows,input,2*N+4,10000000),r=tape.run(M(rows),i=>input[i],N,2*N+4);
  ck(s.terminal===-2&&s.time===2*N+3&&s.time===r.rows.length-1);
  for(let i=0;i<s.trace.length;i++)ck(s.trace[i].to.join()===r.rows[i+1].join());
  long.push({N,time:s.time,work:s.work,parts:s.parts});
 }
 function ref(p,[q,a,b]){let I=p[q];if(!I)return null;let [op,c,j]=I,v=c===0?a:b;if(op==="i")return [q+1,a+BigInt(c===0),b+BigInt(c===1)];if(v===0n)return [q+1,a,b];return [j,a-BigInt(c===0),b-BigInt(c===1)]}
 const eq=(a,b)=>a.every((x,i)=>x===b[i]);
 let fracPoints=0,macro=0,integerEdges=0,blocked=0,self=0,zeros=0,negative=0;
 function primes(n){let a=[];for(let i=2;a.length<n;i++)if(a.every(p=>i%p!==0))a.push(i);return a.map(BigInt)}
 function integer(P,s){let p=primes(P.size);return s.reduce((z,a,i)=>z*p[i]**K.value(a),1n)}
 function numeric(P,n){let p=primes(P.size);for(let i=0;i<P.rules.length;i++){let R=P.rules[i],den=R.den.reduce((a,j)=>a*p[j],1n),num=R.num.reduce((a,j)=>a*p[j],1n);if(n%den===0n)return [i,n/den*num]}return null}
 const I=[["i",0],["i",1],...Array.from({length:3},(_,q)=>[["d",0,q],["d",1,q]]).flat()];
 for(let i of I)for(let j of I)for(let k of I){
  let p=[i,j,k],B=new K.Meter(1000000),P=K.compileFractions(p,B);
  for(let q=0;q<=3;q++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){
   let r=[q,BigInt(a),BigInt(b)],s=K.seed(P,...r),next=ref(p,r),z=K.fracRun(P,s,1,B);fracPoints++;
   if(!next){ck(z.status==="HALTED"&&z.time===0&&numeric(P,integer(P,s))===null);continue}
   ck(z.time===1&&eq(K.reopen(P,z.state),next),"macro");let [u,v]=z.trace[0].micro,n=integer(P,s);
   for(let x of [u,v]){let y=numeric(P,n);ck(y&&y[0]===x.rule&&y[1]===integer(P,x.state),"integer first match");n=y[1];integerEdges++;blocked+=x.blocked.length;
    for(let c of x.changes){ck(K.value(c.after)-K.value(c.before)===BigInt(c.delta));negative+=c.digits.filter(d=>d[3]===-1).length;zeros+=Number(c.after.length===0)}}
   macro++;self+=Number(next[0]===q);
  }
 }
 let huge=[],pendingControls=0,digitChecks=0,reverseChecks=0;
 for(let k of [16,64,256]){
  let a=3n**BigInt(k),p=[["d",0,0]],B=new K.Meter(1000000),P=K.compileFractions(p,B),s=K.seed(P,0,a,0n),z=K.fracRun(P,s,16,B);
  ck(z.time===16&&eq(K.reopen(P,z.state),[0,a-16n,0n]));huge.push({k,time:z.time,micro:2*z.time,work:z.work,digits:z.state[0].length});
  let L=new K.Meter(1),u=K.fracRun(P,s,1,L);ck(u.status==="UNKNOWN"&&u.time===0&&eq(K.reopen(P,u.state),[0,a,0n]));
  let F=new K.Meter(1000000),first=K.micro(P,s,F),H=new K.Meter(F.work),v=K.fracRun(P,s,1,H);ck(v.status==='UNKNOWN'&&v.time===0&&v.pending&&v.pending.first.rule===first.rule&&eq(K.reopen(P,v.state),[0,a,0n]));pendingControls++;
  for(let m of z.trace)for(let u of m.micro){let recovered=u.state.slice();for(let c of [...u.changes].reverse()){let b=c.before.slice();for(let [i,old,incoming,out,next] of c.digits){ck((b[i]??0)===old&&old+incoming===out+3*next&&[-1,0,1].includes(out));b[i]=out;digitChecks++}while(b.length&&b.at(-1)===0)b.pop();ck(b.join()===c.after.join()&&recovered[c.lane].join()===c.after.join());recovered[c.lane]=c.before;reverseChecks++}ck(recovered.length===P.size)}
 }
 return {status:"PASS",tapePoints,tapeEdges,guardEdges,halt,partial,nativeUnknown,charged,long,fracPoints,macro,integerEdges,blocked,self,zeros,negative,huge,pendingControls,digitChecks,reverseChecks};
}
if(typeof module!=="undefined"){module.exports=campaign;if(require.main===module)console.log(JSON.stringify(campaign(require("./check_pnp_native_clock_fractran_20261201.js")(),require("./check_pnp_actual_tape_hyperfabric_20261130.js")(true),require("./check_pnp_guarded_history_consumer_20261201.js")()),null,2));}
