// Johl Brown / DASHI, ChatGPT-assisted; independent exact BigInt audit, no native compiler acceptance.
function audit(native,original){
 const ok=(p,m)=>{if(!p)throw Error(m)},read=n=>JSON.parse(native.match(new RegExp("const "+n+":[^=]+=(\\[[^;]+);"))[1]).map(r=>r.map(BigInt)),D=read("D"),B=read("B"),G=read("G"),R=read("SECTION"),J=JSON.parse(original.match(/J = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]")).map(r=>r.map(BigInt)),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),mv=(A,x)=>A.map(a=>dot(a,x)),mod=(x,m)=>(x%m+m)%m,eq=(a,b)=>a.join(",")===b.join(","),powv=(A,k,v)=>{for(let i=0;i<k;i++)v=mv(A,v);return v};
 const digits=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>BigInt(Math.floor(i/3**j)%3))),rep=digits.map(x=>mv(R,x)),omega=[[1n,0n],[0n,1n],[-1n,-1n]],norm=([a,b])=>a*a-a*b+b*b,measure=([a,b])=>[norm([a+1n,b]),norm([a-1n,b]),norm([a,b+1n]),norm([a,b-1n])],decode=v=>{const p=v[0]-v[1],q=v[2]-v[3],a=2n*p+q,b=p+2n*q;if(a%6n||b%6n)return null;const z=[a/6n,b/6n];return eq(measure(z),v)?z:null};
 let reference=0,reflection=0,invalid=0,local=0,conductor=0,tail=0;
 for(let a=-32;a<=32;a++)for(let b=-32;b<=32;b++){const z=[BigInt(a),BigInt(b)],cz=[BigInt(a-b),BigInt(-b)],v=measure(z),c=measure(cz);ok(eq(decode(v),z),"reference");reference++;ok(v[0]===c[0]&&v[1]===c[1],"reflection");if(b){ok(!eq(v,c),"second reference");reflection++}let bad=v.slice();bad[2]++;ok(decode(bad)===null,"malformed");invalid++}
 for(let s=0;s<13;s++)for(let p=0;p<81;p++){let z=[0n,0n],direct=[0n,0n];for(let x=0;x<81;x++){const a=BigInt((s*17+x*3+x*x)%23-11),j=Number(mod(-dot(digits[p],mv(J,digits[x])),3n)),k=Number(mod(dot(rep[p],mv(G,mv(B,rep[x]))),3n));for(let i=0;i<2;i++){z[i]+=a*omega[j][i];direct[i]+=a*omega[k][i]}}ok(eq(z,direct)&&eq(decode(measure(z)),direct),"actual local query");local++}
 for(let n=0;n<=64;n++)for(let j=0;j<27;j++){
  let k=Array.from({length:8},(_,i)=>BigInt((j*13+i*i*7)%23-11));if(j===0)k=k.map(()=>0n);else k=powv(B,Math.min(n,j),k);
  let x=k.slice(),c=n;while(c){let a=mv(D,x);if(a.some(v=>v%3n))break;x=a.map(v=>v/3n);c--}
  let best=n;for(let r=0;r<=n;r++){const a=powv(D,n-r,k),d=3n**BigInt(n-r);if(a.every(v=>v%d===0n)){best=r;break}}
  ok(c===best,"metric conductor");conductor++;
 }
 // Compatible scalar thread by lifting coarse and adding exact zero-mean
 // details on each actual 81-child address; integer arithmetic scaled by
 // 81^depth makes both finite distance and all shell increments exact.
 let values=[3n],levels=[values];for(let n=0;n<3;n++){values=values.flatMap((v,i)=>Array.from({length:81},(_,j)=>v+BigInt((i+n)%7+1)*BigInt(j-40)));levels.push(values)}
 for(let n=0;n<=3;n++)for(let m=n;m<=3;m++){
  const f=levels[m],a=levels[n],scale=81**(m-n),e=f.reduce((s,v)=>s+v*v,0n),base=a.reduce((s,v)=>s+v*v,0n)*BigInt(scale),dist=f.reduce((s,v,i)=>s+(v-a[Math.floor(i/scale)])**2n,0n);
  let shells=0n;for(let k=n;k<m;k++){const old=levels[k],next=levels[k+1],d=next.reduce((s,v,i)=>s+(v-old[Math.floor(i/81)])**2n,0n);shells+=d*81n**BigInt(m-k-1)}
  ok(dist===e-base&&dist===shells,"tail distance");tail++;
 }
 return {reference,reflection,invalid,local,conductor,tail};
}
const fs=require('node:fs');
console.log(JSON.stringify(audit(fs.readFileSync(process.argv[2],'utf8'),fs.readFileSync(process.argv[3],'utf8')),null,2));
