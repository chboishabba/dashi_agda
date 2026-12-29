// Exact three-polarity finite hitting through the original watched source solver.
const Mix=require('./check_pnp_mixed_source_certificate_20261129.js');
const K=require('./check_pnp_section103_full_circuit_hit_20261202.js')(Mix);
const ck=(x,m)=>{if(!x)throw Error(m||'terminal control')};
function inventory(n,s){let D=new Set();function visit(G){for(let out=0;out<n+G.length;out++)D.add(String(K.standardReplay(n,{gates:G,out})));if(G.length===s)return;for(let a=0;a<n+G.length;a++)for(let b=0;b<n+G.length;b++)for(let op of [8,14,3])if(op!==3||a===b)visit([...G,[op,a,b]])}visit([]);return D}
const N=4,n=2,s=1,T=6,q=1,L=inventory(n,s),cap=2000000;
const fixtures=[
 ['accept-all',{step:(q,w,a)=>[-1,w,0,false]}],
 ['reject-all',{step:(q,w,a)=>[-2,w,-1,false]}],
 ['timeout-all',{step:(q,w,a)=>[0,w,-1,false]}],
 ['accept-first-one',{step:(q,w,a)=>[a===1?-1:-2,w,0,false]}]
];
let rows=[],cases=0;
for(let [name,M] of fixtures){
 const C=K.compileTerminal(M,q,n,s,T,new Mix.Work(cap));
 const z=K.recoverTerminal(C,M,n,s,T,cap);ck(z.status==='WITNESS'||z.status==='EMPTY',name);
 const F=K.recoverFailure(M,q,n,s,T,cap);
 ck(F.status==='WITNESS',name+' '+JSON.stringify(F));const w=BigInt(F.word),out=K.terminalRun(M,n,w,T);
 ck(out==='timeout'||out==='accept'&&!L.has(String(w))||out==='reject'&&L.has(String(w)));
 rows.push({name,failure:F.failure,word:F.word,work:F.work,blocked:F.blocked});cases++;
}
const idle=fixtures[0][1];let checks=0;
for(let w=0;w<1<<N;w++){
 let P=K.compileTerminal(idle,1,n,s,0,new Mix.Work(cap),3,'membership',BigInt(w)),exists=false;
 for(let z=0;z<2**P.inputs.length;z++){let e=P.extend(BigInt(z)),v=Mix.valid(P.F,e.x);ck(v===(P.decode(e.x).word===String(w)));exists||=v;checks++}
 ck(exists===L.has(String(w)));
}
for(let [name,M] of fixtures)for(let kind of ['accept','timeout']){
 let C=K.compileTerminal(M,1,n,s,T,new Mix.Work(cap),3,kind);
 for(let w=0;w<1<<N;w++){let e=C.extend(BigInt(w));ck(C.decode(e.x).word===String(w));ck(Mix.valid(C.F,e.x)===(K.terminalRun(M,n,BigInt(w),T)===kind));checks++}
}
// Exact n=1,s=0 language is the singleton input projection, word2.
const good={step:(q,w,a)=>q===0?[a===0?1:-2,w,0,true]:[a===1?-1:-2,w,0,false]};
let z=K.recoverFailure(good,2,1,0,3,cap);ck(z.status==='NO_FAILURE','correct '+JSON.stringify(z));rows.push({name:'exact-small-decider',status:z.status,blocked:z.blocked,work:z.work});cases++;
const highTimeout={step:(q,w,a)=>q===0?[a===0?1:2,w,0,true]:q===1?[a===1?-1:2,w,0,false]:[2,w,0,false]};
z=K.recoverFailure(highTimeout,3,1,0,3,cap);ck(z.status==='WITNESS'&&z.failure==='timeout'&&z.word!=='2','high timeout '+JSON.stringify(z));rows.push({name:'high-only-timeout',failure:z.failure,word:z.word,work:z.work});cases++;
ck(K.recoverFailure(idle,1,n,s,T,0).status==='UNKNOWN','zero cap');
const C=K.compileTerminal(idle,1,n,s,T,new Mix.Work(cap));let refused=false;try{K.recoverTerminal(C,fixtures[1][1],n,s,T,cap)}catch(e){refused=true}ck(refused,'stale machine');
// More expensive finite decider: exact independent inventory, bounded solver may refuse.
const correct={step:(q,w,a)=>{let p=q+1;if(a===2)return [L.has(String(parseInt(p.toString(2).slice(1).split('').reverse().join('')||'0',2)))?-1:-2,w,0,false];return p<16?[2*p+a-1,w,0,true]:[-2,w,0,false]}};
for(let w=0;w<16;w++)ck(K.terminalRun(correct,n,BigInt(w),T)===(L.has(String(w))?'accept':'reject'));
z=K.recoverFailure(correct,31,n,s,T,cap);ck(z.status==='NO_FAILURE'||z.status==='UNKNOWN');rows.push({name:'31-state exact-small-decider',status:z.status,stage:z.stage,work:z.work});cases++;
console.log(JSON.stringify({cases,checks,rows}));
