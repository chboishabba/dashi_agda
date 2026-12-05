// Section58 probabilistic polynomial gate donor and original witness admission; classical construction.
function approximation(K){
const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),I=i=>["i",i],G=i=>["g",i],bit=i=>1n<<BigInt(i),weight=x=>{let a=0;while(x){x&=x-1n;a++}return a};
let seed=5807,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
// Explicit unbounded fan-in circuit grammar; constants/input negations allowed.
function validate(n,C){let depth=[],nonlinear=0;for(let [op,args] of C.gates){ck(["and","or","xor","not","const"].includes(op));if(op==="const"){ck(args.length===1&&[0,1].includes(args[0]));depth.push(0);continue}ck(args.length>0&&(op!=="not"||args.length===1));let ds=args.map(([t,j])=>{ck(Number.isInteger(j)&&j>=0&&(t==="i"?j<n:t==="g"&&j<depth.length));return t==="i"?0:depth[j]});depth.push(Math.max(...ds)+(op==="and"||op==="or"?1:0));if(op==="and"||op==="or")nonlinear++}return {nonlinear,degreeDepth:C.out[0][0]==="i"?0:depth[C.out[0][1]]}}
function evalC(C,x){let v=[],read=w=>w[0]==="i"?Number(x>>BigInt(w[1])&1n):v[w[1]];for(let [op,a] of C.gates){let b=op==="const"?[]:a.map(read);v.push(op==="const"?a[0]:op==="not"?1-b[0]:op==="xor"?b.reduce((p,q)=>p^q,0):op==="and"?Number(b.every(Boolean)):Number(b.some(Boolean)))}return read(C.out[0])}
function compile(n,C,r,choose){let gates=[],v=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},constant=b=>emit("const",[b]),xor=a=>a.reduce((x,y)=>emit("xor",[x,y]),constant(0)),and=a=>a.reduce((x,y)=>emit("and",[x,y]),constant(1)),not=w=>emit("not",[w]),read=w=>w[0]==="i"?w:v[w[1]],randomBits=0;
function OR(a){let factors=[];for(let j=0;j<r;j++){let b=a.filter(()=>{randomBits++;return choose()});factors.push(not(xor(b)))}return not(and(factors))}
for(let [op,a] of C.gates){let b=op==="const"?[]:a.map(read);v.push(op==="const"?constant(a[0]):op==="not"?not(b[0]):op==="xor"?xor(b):op==="or"?OR(b):not(OR(b.map(not))))}
return {graph:{gates,out:C.out.map(read)},randomBits}}
let exactOR=0;
for(let k=1;k<=4;k++)for(let r=1;r<=3;r++){let C={gates:[["or",seq(k).map(I)]],out:[G(0)]},errors=seq(1<<k).map(()=>0),R=1<<(k*r);
for(let z=0;z<R;z++){let j=0,P=compile(k,C,r,()=>z>>j++&1);for(let x=0;x<1<<k;x++)errors[x]+=Number(K.actual(P.graph,BigInt(x))!==BigInt(x!==0))}
ck(errors[0]===0&&errors.slice(1).every(v=>v===R/(1<<r)),"exact OR error");exactOR+=errors.length}
let S={exactORPointCounts:exactOR,circuits:0,samples:0,pointChecks:0,wrongPoints:0,verifiedWitnesses:0,approxFalseWitnesses:0,zeroApproximants:0,refused:0,rows:[]};
for(let n of [6,8,10])for(let d of [1,2,3]){
let gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},prev=seq(n).map(I);for(let j=0;j<d;j++){let q=seq(n).map(()=>emit(rnd(2)?"or":"and",seq(2+rnd(5)).map(()=>prev[rnd(prev.length)])));prev=seq(n).map(()=>emit("xor",[q[rnd(q.length)],q[rnd(q.length)],prev[rnd(prev.length)]]))}let C={gates,out:[prev[0]]},meta=validate(n,C),truth=seq(1<<n).map(i=>evalC(C,BigInt(i))),row={n,d,nonlinear:meta.nonlinear,degreeDepth:meta.degreeDepth,truthMass:truth.reduce((s,b)=>s+b,0),samples:[]};S.circuits++;
for(let r of [1,2,4,8]){let errors=0,maxDegree=0,accepted=0,refused=0,bad=0,zeros=0;for(let j=0;j<12;j++){let P=compile(n,C,r,()=>rnd(2)),R=K.compiler(n,[{gates:[],out:seq(n).map(I)}],P.graph,{rank:4,terms:2048,work:2000000});for(let x=0;x<1<<n;x++){errors+=Number(K.actual(P.graph,BigInt(x))!==BigInt(truth[x]));S.pointChecks++}S.samples++;
if(R.status!=="EXACT"){refused++;S.refused++;continue}let terms=new Set();for(let i=0;i<R.rows.length;i++)if(R.obsCoords[0]&bit(i))for(let m of R.rows[i]){if(terms.has(m))terms.delete(m);else terms.add(m)}
let deg=terms.size?Math.max(...[...terms].map(weight)):0;ck(deg<=Math.min(n,r**meta.degreeDepth),"degree bound");maxDegree=Math.max(maxDegree,deg);
if(!terms.size){zeros++;S.zeroApproximants++;continue}let x=[...terms].reduce((a,b)=>weight(a)<=weight(b)?a:b);ck(K.actual(P.graph,x)===1n);if(evalC(C,x)){S.verifiedWitnesses++;accepted++}else{S.approxFalseWitnesses++;bad++}}
S.wrongPoints+=errors;row.samples.push({r,pointErrors:errors,pointChecks:12*(1<<n),maxDegree,degreeUpper:Math.min(n,r**meta.degreeDepth),accepted,bad,zeros,refused})}S.rows.push(row)
}
return {status:"PASS",stats:S,scope:"classical randomized gatewise F2 approximation; seeded empirical sampling, exhaustive local OR error counts; witness-only admission, no deterministic counting speedup or UNSAT conclusion"};
}
if(require.main===module)console.log(JSON.stringify(approximation(require('./check_pnp_sparse_future_pullback_20261129.js')),null,2));
module.exports=approximation;
