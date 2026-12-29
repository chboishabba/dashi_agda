// Section58 exact orbit-rank and capped sparse closure campaign.
function rankCampaign(K){
const ck=(x,m)=>{if(!x)throw Error(m||"check")},seq=n=>Array.from({length:n},(_,i)=>i),I=i=>["i",i],G=i=>["g",i],bit=i=>1n<<BigInt(i);
function parity(x){let z=0;while(x){x&=x-1;z^=1}return z}
function degree(x){return x===0n?-1:x.toString(2).length-1}
function gcd(a,b){while(b){let db=degree(b);while(a&&degree(a)>=db)a^=b<<BigInt(degree(a)-db);[a,b]=[b,a]}return a}
function rank(word,N){return N-degree(gcd(bit(N)|1n,word))}
function direct(w,N){let m=bit(N)-1n,P=new Map();for(let j=0;j<N;j++){let z=w;while(z){let d=degree(z);if(P.has(d))z^=P.get(d);else{P.set(d,z);break}}w=((w<<1n)&m)|(w>>BigInt(N-1))}return P.size}
function graph(n,kind,tap){let gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},out=[];
if(kind==="counter"){let c=emit("const",[1]);for(let i=0;i<n;i++){out.push(emit("xor",[I(i),c]));c=emit("and",[I(i),c])}}
else{let p=emit("const",[0]),z=kind==="nonlinear"?emit("const",[1]):null;for(let i=0;i<n;i++){if(tap>>i&1)p=emit("xor",[p,I(i)]);if(i&&kind==="nonlinear")z=emit("and",[z,emit("not",[I(i)])])}out=[...seq(n-1).map(i=>I(i+1)),kind==="nonlinear"?emit("xor",[p,z]):p]}
return {gates,out}}
function target(n,kind){if(kind!=="singleton")return {gates:[],out:[I(kind==="low"?0:n-1)]};let gates=[],w=I(0);for(let i=1;i<n;i++){gates.push(["and",[w,I(i)]]);w=G(gates.length-1)}return {gates,out:[w]}}
function primitive(n){let N=1<<n,ops=0;for(let tap=1;tap<N;tap+=2){let x=1,j=0;do{x=(x>>1)|(parity(x&tap)<<(n-1));j++;ops++;if(ops>10000000)throw Error("tap cap")}while(x!==1&&j<N);if(j===N-1)return {tap,ops}}throw Error("no primitive")}
let rows=[],small=0;
for(let n of [4,6,8,10,12,14]){
let N=1<<n,{tap,ops}=primitive(n);
for(let kind of ["counter","linear","nonlinear"]){
let A=graph(n,kind,tap),period=kind==="linear"?N-1:N,x=kind==="linear"?1:0,first=x,seen=new Set(),W=[0n,0n,0n];
for(let j=0;j<period;j++){ck(!seen.has(x),"cycle");seen.add(x);if(x&1)W[0]|=bit(j);if(x>>(n-1)&1)W[1]|=bit(j);if(x===N-1)W[2]|=bit(j);let z=kind==="counter"?(x+1)%N:(x>>1)|((parity(x&tap)^(kind==="nonlinear"&&x<2?1:0))<<(n-1));if(n<=8||j<32)ck(K.actual(A,BigInt(x))===BigInt(z),"source step");x=z}
ck(x===first&&seen.size===period,"period");
for(let [i,t] of ["low","high","singleton"].entries()){let r=rank(W[i],period);if(n<=8){ck(r===direct(W[i],period),"independent rank");small++}if(kind==="counter"){ck(r===(i===0?2:i===1?N/2+1:N),"counter formula")}if(kind==="linear"){ck(r===(i===2?N-1:n),"linear formula")}if(kind==="nonlinear"&&i===2)ck(r===N);
let O=target(n,t),q=K.compiler(n,[A],O,{rank:128,terms:2048,work:3000000});if(q.status==="EXACT")ck(q.rows.length===r,"sparse rank");rows.push({n,kind,target:t,period,exactRank:r,gateCount:A.gates.length,tap,primitiveSearchOps:ops,sparseStatus:q.status,reason:q.reason,partialRank:q.stats.rank,work:q.stats.work})}
}}
return {status:"PASS",rows,smallIndependentRanks:small,scope:"explicit orbit polynomial gcd exact rank; sparse compiler capped separately; no complexity lower bound"};
}
if(require.main===module)console.log(JSON.stringify(rankCampaign(require('./check_pnp_sparse_future_pullback_20261129.js')),null,2));
module.exports=rankCampaign;
