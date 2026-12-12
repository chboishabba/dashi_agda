// Section57 modular arithmetic acceleration; original gate grammar checked.
function modularCampaign(K,kernelOnly){
"use strict";
const ck=(x,m="check")=>{if(!x)throw Error(m)},seq=n=>Array.from({length:n},(_,i)=>i),I=i=>["i",i],G=i=>["g",i],bit=i=>1n<<BigInt(i);
const mod=(a,m)=>(a%m+m)%m;
function source(n,c,t){
 let gates=[],emit=(op,args)=>{let i=gates.length;gates.push([op,args]);return G(i)},carry=emit("const",[0]),out=[];
 for(let i=0;i<n;i++){let b=emit("const",[Number(c>>BigInt(i)&1n)]),z=emit("xor",[I(i),b]);out.push(emit("xor",[z,carry]));carry=emit("or",[emit("and",[I(i),b]),emit("and",[z,carry])])}
 let A={gates,out};gates=[];let w=emit("const",[1]);for(let i=0;i<n;i++){let b=emit("const",[1-Number(t>>BigInt(i)&1n)]);w=emit("and",[w,emit("xor",[I(i),b])])}
 return {A,O:{gates,out:[w]}};
}
function discover(n,A,O,cap){
 if(!Number.isSafeInteger(n)||n<1||!Number.isSafeInteger(cap)||cap<0)throw Error("input");
 let work=1+n+(A.gates.length+O.gates.length)*12+A.out.length+O.out.length;
 if(work>cap)return {status:"UNKNOWN",work:0};
 let c=0n,t=0n;for(let i=0;i<n;i++){
 let a=A.gates[1+6*i],b=O.gates[1+3*i];
 if(!a||!b||a[0]!=="const"||b[0]!=="const"||![0,1].includes(a[1][0])||![0,1].includes(b[1][0]))return {status:"RESIDUAL",work};
 c|=BigInt(a[1][0])<<BigInt(i);t|=BigInt(1-b[1][0])<<BigInt(i)}
 let Z=source(n,c,t);
 if(JSON.stringify([A,O])!==JSON.stringify([Z.A,Z.O]))return {status:"RESIDUAL",work};
 return {status:"EXACT",n,c,t,modulus:bit(n),work};
}
function solve(C,x,horizon,allowance,authorized){
 if(C.status!=="EXACT")return {status:"UNKNOWN"};
 let {c,t,modulus:M}=C;ck(0n<=x&&x<M,"state range");
 let a=c,b=M,u=1n,v=0n,steps=0;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];steps++}
 let g=a,delta=mod(t-x,M);
 if(delta%g!==0n)return {status:"UNREACHABLE",g:String(g),residue:String(delta%g),euclidSteps:steps};
 let P=M/g,k=mod(delta/g*u,P);
 ck(mod(x+c*k,M)===t&&k>=0n&&k<P,"congruence");
 return {status:"REACHABLE",time:String(k),period:String(P),endpoint:String(t),euclidSteps:steps,withinHorizon:horizon===null||k<=horizon,admission:k>allowance?"OVER_BUDGET":horizon!==null&&k>horizon?"OUTSIDE_HORIZON":authorized?"ADMITTED":"AWAIT_AUTHORIZATION"};
}
function replay(C,x,r){
 if(C.status!=="EXACT")return false;
 let {c,t,modulus:M}=C;let g=c===0n?M:c&-c;
 if(r.status==="UNREACHABLE")return mod(t-x,g)!==0n&&BigInt(r.g)===g&&BigInt(r.residue)===mod(t-x,g);
 if(r.status!=="REACHABLE")return false;
 let k=BigInt(r.time),P=M/g;return k>=0n&&k<P&&BigInt(r.period)===P&&mod(x+c*k,M)===t&&BigInt(r.endpoint)===t;
}
if(kernelOnly)return {discover,solve,replay};
let S={small:0,reachable:0,unreachable:0,sourceSteps:0,large:[],tamper:0,refusals:0};
for(let n=1;n<=4;n++){let M=bit(n);for(let c=0n;c<M;c++)for(let t=0n;t<M;t++){
 let {A,O}=source(n,c,t),C=discover(n,A,O,100000);ck(C.status==="EXACT");
 for(let x=0n;x<M;x++){let y=x,d=null;for(let i=0n;i<M;i++){ck(K.actual(O,y)===(y===t?1n:0n));if(y===t){d=i;break}let z=K.actual(A,y);ck(z===mod(y+c,M));y=z;S.sourceSteps++}
 let r=solve(C,x,null,M,false);ck(replay(C,x,r));ck(r.status===(d===null?"UNREACHABLE":"REACHABLE"));if(d!==null){ck(BigInt(r.time)===d);S.reachable++}else S.unreachable++;S.small++
 }}}
for(let n of [32,64,80,128,256]){
 let M=bit(n),{A,O}=source(n,1n,M-1n),C=discover(n,A,O,1000000),r=solve(C,0n,null,1000000n,false);ck(replay(C,0n,r)&&BigInt(r.time)===M-1n&&r.admission==="OVER_BUDGET");S.large.push({n,horizon:r.time,discoveryWork:C.work,euclidSteps:r.euclidSteps,admission:r.admission});
 let Z=source(n,2n,M-1n),D=discover(n,Z.A,Z.O,1000000),q=solve(D,0n,null,M,true);ck(q.status==="UNREACHABLE"&&replay(D,0n,q));
 let bad=JSON.parse(JSON.stringify(A));bad.gates[3][0]="and";ck(discover(n,bad,O,1000000).status==="RESIDUAL");S.tamper++;
 let wrong={...r,time:"0"};ck(!replay(C,0n,wrong));S.tamper++;
 ck(discover(n,A,O,0).status==="UNKNOWN");S.refusals++;
}
return {status:"PASS",stats:S,scope:"canonical ripple modular-addition and singleton target grammar; exact symbolic congruence, no orbit enumeration for large cases; no general circuit recognition"};
}
if(require.main===module)console.log(JSON.stringify(modularCampaign(require('./check_pnp_sparse_future_pullback_20261129.js')),null,2));
module.exports=modularCampaign(require('./check_pnp_sparse_future_pullback_20261129.js'),true);
