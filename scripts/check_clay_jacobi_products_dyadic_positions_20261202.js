// Independent finite controls; not Lean/Agda proof acceptance.
function run(){
const D=1024;
const unit=()=>[1n,...Array(D).fill(0n)];
function euler(k,p){let a=unit();for(let j=k;j<=D;j+=k)for(let r=0;r<p;r++)for(let i=D;i>=j;i--)a[i]-=a[i-j];return a}
function mul(a,b){let c=Array(D+1).fill(0n);for(let i=0;i<=D;i++)if(a[i])for(let j=0;j<=D-i;j++)if(b[j])c[i+j]+=a[i]*b[j];return c}
function eq(a,b,name){for(let i=0;i<=D;i++)if(a[i]!==b[i])throw Error(name+" "+i)}
let odd=Array(D+1).fill(0n),even=unit();for(let r=0;(2*r+1)**2<=D;r++)odd[(2*r+1)**2]=BigInt((r%2?-1:1)*(2*r+1));for(let s=1;4*s*s<=D;s++)even[4*s*s]=BigInt(s%2?-2:2);
let p=euler(8,3);eq(odd,[0n,...p.slice(0,D)],"odd");eq(mul(even,euler(8,1)),euler(4,2),"even");
eq(mul(odd,even),[0n,...mul(euler(4,2),euler(8,2)).slice(0,D)],"eta32");
function bonds(m){let out=[];for(let i=0;i<m**4;i++){let x=[i%m,Math.floor(i/m)%m,Math.floor(i/m**2)%m,Math.floor(i/m**3)%m];for(let a=0;a<4;a++)out.push([x,a])}return out}
let positions=0,pairs=0;
for(let m=1;m<=6;m++){
let coarse=bonds(m),fine=bonds(2*m);let key=([x,a])=>x.join(",")+":"+a;
function encode([x,a],s){let u=Array.from({length:4},(_,i)=>(s>>i)&1);[u[0],u[a]]=[u[a],u[0]];return [x.map((v,i)=>2*v+u[i]),a]}
function decode([y,a]){let u=y.map(v=>v%2);[u[0],u[a]]=[u[a],u[0]];return [[y.map(v=>Math.floor(v/2)),a],u.reduce((s,v,i)=>s+(v<<i),0)]}
let selected=coarse.flatMap(b=>[encode(b,0),encode(b,1)]),spectators=coarse.flatMap(b=>Array.from({length:14},(_,i)=>encode(b,i+2)));
let target=selected.concat(spectators),indices=new Map(fine.map((b,i)=>[key(b),i]));let seen=new Set();
for(let b of target){let i=indices.get(key(b));if(i===undefined||seen.has(i))throw Error("not bijective");seen.add(i);let [c,s]=decode(b);if(key(encode(c,s))!==key(b))throw Error("inverse");positions++}
if(seen.size!==fine.length)throw Error("coverage");
for(let i=0;i<selected.length;i+=2){let [x,a]=selected[i],[y,b]=selected[i+1];if(a!==b||!x.every((v,j)=>(v+(j===a?1:0))%(2*m)===y[j]))throw Error("pair order");pairs++}
}
return {degree:D,coefficientComparisons:3*(D+1),bondPositions:positions,axialPairs:pairs,sides:[1,2,3,4,5,6]};
}
console.log(JSON.stringify(run()));
