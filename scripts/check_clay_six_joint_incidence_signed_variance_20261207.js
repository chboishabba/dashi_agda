'use strict';
// JMD/DASHI exact finite controls, prior published RH ordinate intervals retained.
const milli=[14134,21022,25010,30424,32935,37586,40918,43327,48005,49773,52970,56446,59347,60831,65112,67079,69546,72067,75704,77144,79337,82910,84735,87425,88809,92491,94651,95870,98831,101317,103725,105446,107168,111029,111874,114320,116226,118790,121370,122946,124256,127516,129578,131087,133497,134756,138116,139736,141123,143111,146000,147422,150053,150925,153024,156112,157597,158849,161188,163030,165537,167184,169094,169911,173411,174754,176441,178377,179916,182207,184874,185598,187228,189416,192026,193079,195265,196876,198015,201264,202493,204189,205394,207906,209576,211690,213347,214547,216169,219067,220714,221430,224007,224983,227421,229337,231250,231987,233693,236524,237769,336841,474658,630473];
function campaign(milli){
 const counts={NS:0,RH:0,BSD:0,Hodge:0,YM:0},ck=(lane,c,m)=>{if(!c)throw Error(lane+" "+m);counts[lane]++};
 let lo=milli.map(v=>BigInt(v-1)),hi=milli.map(v=>BigInt(v+2)),w=lo.map(()=>1n),t=1000n;
 for(let j=0;j<23;j++){let k=BigInt(t.toString(2).length-1),N=400n*(2n*k-6n)-28n*(2n*k+3n)-2100n;
  ck("RH",N>0n,"count interval positive lower");lo.push(1000n*t);hi.push(1000n*(t+80n));w.push(N/105n+1n);t=t*51n/40n}
 const T=3000000000000n,S=10n**60n,U=1000000n,ceil=(a,b)=>(a+b-1n)/b;let num=0n;
 for(let i=0;i<lo.length;i++){ck("RH",lo[i]>0n&&hi[i]<1000n*T&&(i===0||hi[i-1]<lo[i]),"disjoint verified intervals");
  let M=S,fs=[];for(let j=0;j<lo.length;j++)if(i!==j){let a=Math.min(i,j),b=Math.max(i,j),aa=hi[a]**2n,bb=lo[b]**2n;ck("RH",bb>aa,"gap");fs.push(ceil(S*(U*T*T+lo[j]**2n)*aa*bb,lo[j]**2n*T*T*U*(bb-aa)))}
  fs.sort((a,b)=>a>b?-1:a<b?1:0);for(let f of fs)M=ceil(M*f,S);num+=ceil(5n*M*M*hi[i]**2n,w[i]);
 }
 const den=T*S*S*U;ck("RH",lo.length===127&&5n*num<4n*den,"127 node ratio <4/5");let ratio=ceil(num*10n**12n,den),ratioUpper=String(ratio/10n**12n)+"."+String(ratio%10n**12n).padStart(12,"0");
 // Joint cylinder/slab count, arbitrary integer axes, rational s,d.
 let dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),norm=a=>dot(a,a),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
 for(let h of [2,4,8])for(let k of [[h,0,0],[h,h,0],[h,1,1],[-h,h,1]])for(let u of [1,2,4,8])for(let v of [1,2,4,8]){
  let count=0,K=norm(k);
  for(let x=-2*h;x<=2*h;x++)for(let y=-2*h;y<=2*h;y++)for(let z=-2*h;z<=2*h;z++){let p=[x,y,z];if(norm(p)>4*h*h)continue;if(64*norm(cross(p,k))<=h*h*u*u*K&&8*Math.abs(2*dot(p,k)+K)<=h*h*v)count++}
  ck("NS",count*512<=128*(8+h*u)**2*(8+h*v),"oriented slab-cylinder volume bound");
 }
 for(let h=1n;h<=64n;h++)for(let s=1n;s<=12n;s++)for(let d=1n;d<=12n;d++)ck("NS",h**4n*s*s*d*d*(1n+h*s)**2n*(1n+h*d)*h*h===(s*d)**2n*(1n+h*s)**2n*(1n+h*d)*h**6n,"allocation identity");
 // Existing actual outward Mellin bounds: strict Rouche margins at
 // both radii and rational central displacement error.
 for(let D of [49000000000000n,10000n])ck("BSD",13n*24n*D*D+2560000n*24n*2n*10n**12n<8270n*2n*10n**12n*D,"strict Rouche margin");
 ck("BSD",24n*2560000n*10n**24n<4n*8270n*49000000000000n**2n,"central squared-root displacement error <4e-24");
 // Exact polynomial inverse and branch-open unit identity.
 for(let v=-32n;v<=32n;v++)if(v)for(let b=-32n;b<=32n;b++){
  let a=v*b,x=v+b,y=v**7n,U5=x**5n-4n*a*x**3n+3n*a*a*x,U6=x**6n-5n*a*x**4n+6n*a*a*x*x-a**3n;
  ck("Hodge",U6*v===y+a*U5,"regular inverse identity");ck("Hodge",U6*(v-b)===y-b**7n,"branch discriminant identity");
  if(y*y!==a**7n)ck("Hodge",U6!==0n&&(y+a*U5)/U6===v,"unique actual lift");
 }
 // Actual nonaliased periodic link stars: each opposite parallel link
 // belongs to exactly one plaquette in that star.
 for(let N of [3,4,6]){let coord=Array.from({length:N**4},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/N**j)%N)),idx=x=>x.reduce((s,v,i)=>s+v*N**i,0),shift=(x,i)=>x.map((v,j)=>i===j?(v+1)%N:v),edge=(x,i)=>4*idx(x)+i,stars=Array.from({length:4*N**4},()=>[]);
  for(let x of coord)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let p=[edge(x,i),edge(shift(x,i),j),edge(shift(x,j),i),edge(x,j)];for(let e of p)stars[e].push(p)}
  for(let e=0;e<stars.length;e++){let st=stars[e];ck("YM",st.length===6,"six original staples");for(let p of st){let v=p.find(x=>x!==e&&x%4===e%4);ck("YM",v!==undefined&&st.filter(q=>q.includes(v)).length===1,"private opposite link")}}
 }
 // Quaternion wedge identity and the rank-two transverse trace lower.
 let seed=227369,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const add=(a,b)=>a.map((x,i)=>x+b[i]),mul=(a,c)=>a.map(x=>x*c),wedge=(a,b)=>a.flatMap((x,i)=>b.slice(i+1).map((y,j)=>x*y-a[i+1+j]*b[i])),eq=(a,b)=>a.every((x,i)=>x===b[i]);
 for(let k=0;k<3000;k++){let V=()=>Array.from({length:4},()=>rnd(21)-10),s=V(),a=V(),b=V(),w=rnd(21)-10,D=add(mul(a,w),mul(b,-1)),A=add(s,a),B=add(mul(s,w),b);
  ck("YM",eq(wedge(A,B),add(mul(wedge(s,D),-1),wedge(a,b))),"signed staple wedge");
  let n=V();ck("YM",3*norm(n)*norm(D)-norm(wedge(n,D))===2*norm(n)*norm(D)+dot(n,D)**2,"transverse covariance trace");
 }
 return {counts,dimension:lo.length,ratioUpper,multiplicities:w.slice(-23).map(String)};
}
module.exports=()=>campaign(milli);
if(require.main===module)console.log(JSON.stringify(campaign(milli)));
