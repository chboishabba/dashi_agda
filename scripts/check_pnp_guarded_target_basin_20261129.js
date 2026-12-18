// Section58 guard-aware receiver, reusing Section57 without changing its semantics.
function guarded(K,B){
const ck=(v,m)=>{if(!v)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),I=i=>["i",i],G=i=>["g",i],bit=i=>1n<<BigInt(i);
function combine(n,A,O){
 function make(C,D){let gates=[],copy=E=>{let offset=gates.length,wire=w=>w[0]==="g"?G(w[1]+offset):w;for(let [op,args] of E.gates)gates.push([op,op==="const"?args:args.map(wire)]);return E.out.map(wire)},v=copy(C),[e]=copy(D),j=gates.length;gates.push(["and",[I(n),e]]);return {gates,out:[...v,G(j)]}}
 let actions=A.map(({step,guard})=>make(step,guard)),gates=O.gates.slice(),j=gates.length;gates.push(["and",[I(n),O.out[0]]]);return {actions,target:{gates,out:[G(j)]}}
}
function compile(n,A,O,limits){let T=combine(n,A,O),C=B.compile(n+1,T.actions,T.target,limits);return {n,A,O,T,C}}
function query(C,x,h,allow,auth,cap){let r=B.query(C.C,C.T.actions,C.T.target,x|bit(C.n),h,allow,auth,cap);if(r.status==="REACHABLE"){let y=x;for(let i of r.word){let a=C.A[i];ck(K.actual(a.guard,y)===1n,"disabled edge");y=K.actual(a.step,y)}ck(K.actual(C.O,y)===1n&&BigInt(r.endpoint)===(y|bit(C.n)),"original endpoint");return {...r,endpoint:String(y)}}return r}
function brute(A,O,x){let q=[[x,0]],seen=new Set([x]);for(let i=0;i<q.length;i++){let [y,d]=q[i];if(K.actual(O,y))return d;for(let {step,guard} of A)if(K.actual(guard,y)){let z=K.actual(step,y);if(!seen.has(z)){seen.add(z);q.push([z,d+1])}}}return null}
let seed=5801,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function circuit(n,m){let gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},w=()=>rnd(2)?I(rnd(n)):emit("const",[rnd(2)]);let out=seq(m).map(()=>emit(["and","or","xor"][rnd(3)],[w(),w()]));return {gates,out}}
let S={systems:0,states:0,reachable:0,unreachable:0,disabledControls:0,parameters:0,parameterPoints:0,rank:[]},lim={rank:512,terms:4096,work:50000000};
for(let k=0;k<80;k++){let n=2+rnd(4),A=seq(1+rnd(3)).map(()=>({step:circuit(n,n),guard:circuit(n,1)})),O=circuit(n,1),C=compile(n,A,O,lim);ck(C.C.status==="EXACT","compile");S.systems++;S.rank.push(C.C.rank);
for(let x of seq(1<<n).map(BigInt)){let d=brute(A,O,x),r=query(C,x,3,3,false,1000000);ck(r.status===(d===null?"UNREACHABLE":"REACHABLE"),"status");if(d!==null){ck(r.time===d,"time");S.reachable++}else S.unreachable++;S.states++}
let u=BigInt(rnd(1<<n)),V=seq(rnd(n+1)).map(()=>BigInt(rnd(1<<n))),P=B.parameters(C.C,C.T.actions,C.T.target,u|bit(n),V,n+1,10000000);ck(P.status!=="UNKNOWN");for(let t of seq(1<<V.length).map(BigInt)){let x=u;for(let j=0;j<V.length;j++)if(t&bit(j))x^=V[j];let hits=P.conditions.filter(z=>z.terms.reduce((s,m)=>s^Number((t&BigInt(m))===BigInt(m)),0)),d=brute(A,O,x);ck((hits.length?hits[0].word.length:null)===d,"parameter");S.parameterPoints++}S.parameters++;
}
let A=[{step:{gates:[["const",[1]]],out:[G(0)]},guard:{gates:[["const",[0]]],out:[G(0)]}}],O={gates:[],out:[I(0)]},C=compile(1,A,O,lim);ck(query(C,0n,null,100,true,100000).status==="UNREACHABLE");ck(K.actual(A[0].step,0n)===1n);S.disabledControls++;
// Dead state never resurrects, even when the next guard is true.
let A2=[...A,{step:{gates:[["const",[1]]],out:[G(0)]},guard:{gates:[["const",[1]]],out:[G(0)]}}],T=combine(1,A2,O);let y=K.actual(T.actions[0],2n);ck(K.actual(T.actions[1],y)===1n&&K.actual(T.target,1n)===0n);S.disabledControls++;
return {status:"PASS",stats:{...S,rankMin:Math.min(...S.rank),rankMax:Math.max(...S.rank)},scope:"Boolean guard and total update per action, existential finite words; source-level live flag, no native kernel"};
}
if(require.main===module)console.log(JSON.stringify(guarded(require('./check_pnp_sparse_future_pullback_20261129.js'),require('./check_pnp_target_basin_20261129.js')),null,2));
module.exports=guarded;
