// Exact finite reference, not kernel acceptance.
function check(){let counts={depthPairs:0,addressChecks:0,dualBasisChecks:0,packetPairings:0,defectAdjointChecks:0,negativeControls:0};let seed=369;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n},ok=x=>{if(!x)throw Error("check")};let mod=x=>(x%3+3)%3;
const pair=(x,y)=>mod(x.reduce((z,a,i)=>z+a*y[y.length-1-i],0));
const unit=(e,j)=>Array.from({length:e},(_,i)=>+(i===j));
for(let m=1;m<=5;m++)for(let k=1;k<=3;k++){let e=2*3**(m-1),q=3**k,N=e*q;counts.depthPairs++;
for(let j=0;j<N;j++){let a=Math.floor(j/q),r=j%q,z=N-1-j;ok(z===q*(e-1-a)+q-1-r);ok(N-1-z===j);counts.addressChecks++}
const F=x=>{let y=Array(x.length).fill(0);for(let j=0;j*q<x.length;j++)y[j*q]=x[j];return y};
const R=(x,r)=>Array.from({length:e},(_,j)=>x[q*j+r]);const I=(x,r)=>{let y=Array(N).fill(0);x.forEach((v,j)=>y[q*j+r]=v);return y};
const adjF=y=>Array.from({length:e},(_,l)=>q*(e-1-l)<e?y[e-1-q*(e-1-l)]:0);
for(let j=0;j<e;j++)for(let l=0;l<e;l++){let f=+(q*j+l===e-1);let z=e-1-q*(e-1-l);/* direct formula below uses l as test input */let ad=(e-1-l)%q===0?e-1-(e-1-l)/q:-1;ok(f===+(j+ad===e-1));counts.dualBasisChecks++}
for(let s=0;s<12;s++){let x=Array.from({length:N},()=>rnd(3)),y=Array.from({length:N},()=>rnd(3)),b=Array.from({length:e},()=>rnd(3)),z=Array.from({length:e},()=>rnd(3));let v=0;for(let r=0;r<q;r++){v+=pair(R(x,r),R(y,q-1-r));ok(pair(I(b,r),x)===pair(b,R(x,q-1-r)));counts.packetPairings++}ok(pair(x,y)===mod(v));let fr=F(x),rf=F(R(x,0)),d=R(fr,0).map((a,i)=>mod(a-rf[i]));let adj=Array(N).fill(0);for(let j=0;j<e;j++)if(j%q!==0)adj[N-1-j]=z[e-1-j];ok(pair(d,z)===pair(x,adj));counts.defectAdjointChecks++}
ok(pair(I(unit(e,0),0),I(unit(e,e-1),0))===0);ok(pair(I(unit(e,0),0),I(unit(e,e-1),q-1))===1);counts.negativeControls+=2;
}return counts}
console.log(JSON.stringify(check()));
