'use strict';
// JMD/DASHI. Exact arithmetic controls; published source inputs inherited, not reverified.
const milli=[14134,21022,25010,30424,32935,37586,40918,43327,48005,49773,52970,56446,59347,60831,65112,67079,69546,72067,75704,77144,79337,82910,84735,87425,88809,92491,94651,95870,98831,101317,103725,105446,107168,111029,111874,114320,116226,118790,121370,122946,124256,127516,129578,131087,133497,134756,138116,139736,141123,143111,146000,147422,150053,150925,153024,156112,157597,158849,161188,163030,165537,167184,169094,169911,173411,174754,176441,178377,179916,182207,184874,185598,187228,189416,192026,193079,195265,196876,198015,201264,202493,204189,205394,207906,209576,211690,213347,214547,216169,219067,220714,221430,224007,224983,227421,229337,231250,231987,233693,236524,237769,336841,474658,630473];
function campaign(milli){
 const counts={RH:0,PNP:0,NS:0,BSD:0,Hodge:0,YM:0},ck=(lane,b,msg)=>{if(!b)throw Error(lane+": "+msg);counts[lane]++};
 const l=milli.map(v=>BigInt(v-1)),h=milli.map(v=>BigInt(v+2)),w=l.map(()=>1n);let t=1000n;
 for(let i=0;i<36;i++){let width=t/100n>60n?t/100n:60n,k=BigInt(t.toString(2).length-1),N=5n*width*(2n*k-6n)-28n*(2n*k+3n)-2100n;ck("RH",N>0n&&width<=t,"count bound");l.push(t*1000n);h.push((t+width)*1000n);w.push(N/105n+1n);t=t*129n/100n}
 const T=3000000000000n,S=10n**60n,U=1000000n,ceil=(a,b)=>(a+b-1n)/b;let num=0n;
 for(let i=0;i<l.length;i++){ck("RH",l[i]>0n&&h[i]<1000n*T&&(i===0||h[i-1]<l[i]),"verified disjoint intervals");let M=S,fs=[];for(let j=0;j<l.length;j++)if(i!==j){let a=Math.min(i,j),b=Math.max(i,j),aa=h[a]**2n,bb=l[b]**2n;ck("RH",bb>aa,"gap");fs.push(ceil(S*(U*T*T+l[j]**2n)*aa*bb,l[j]**2n*T*T*U*(bb-aa)))}fs.sort((a,b)=>a>b?-1:a<b?1:0);for(let f of fs)M=ceil(M*f,S);num+=ceil(5n*M*M*h[i]**2n,w[i])}
 const den=T*S*S*U;ck("RH",l.length===140&&num<den,"strict 140");const ratioUpper=String(ceil(num*10n**12n,den));
 // Product-chain downsets; actual clock statement, synthetic exhaustive controls.
 const le=(a,b)=>a.every((x,i)=>x<=b[i]),sum=a=>a.reduce((s,x)=>s+x,0);
 for(let d=2;d<=5;d++){let pts=Array.from({length:3**d},(_,j)=>Array.from({length:d},(_,i)=>Math.floor(j/3**i)%3));for(let mask=0;mask<2**d;mask++){let cost=pts.map(p=>p.reduce((s,x,i)=>s+x*(1+((mask>>i)&1)),0));for(let T=0;T<=4*d;T++){let good=pts.filter((p,j)=>cost[j]<=T),max=good.filter(p=>!good.some(q=>q!==p&&le(p,q)));for(let p of pts)ck("PNP",max.some(q=>le(p,q))===(p.reduce((s,x,i)=>s+x*(1+((mask>>i)&1)),0)<=T),"maximal boxes");for(let i=0;i<max.length;i++)for(let j=i+1;j<max.length;j++){let join=max[i].map((x,k)=>Math.max(x,max[j][k]));ck("PNP",join.reduce((s,x,k)=>s+x*(1+((mask>>k)&1)),0)>T,"fooling join")}}}}
 // Exact nonzero integer-area bound for representative comparable lattice triads.
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
 for(let H of [2,4,8])for(let k of [[H,0,0],[H,1,1],[H,H,0]])for(let x=-H;x<=H;x++)for(let y=-H;y<=H;y++)for(let z=-H;z<=H;z++){let p=[x,y,z],a=cross(k,p),A=dot(a,a),B=dot(k,k)*dot(p,p);if(A)ck("NS",A>=1&&16*H**4*A>=B,"integer sine cutoff")}
 // Reduced real root bracket on retained actual coefficient bounds.
 const D=49000000000000n;for(let a of [-13n,0n,13n]){let b=8270n*2n*10n**12n*D,err=2560000n*24n*2n*10n**12n,center=a*24n*D*D;ck("BSD",center-b+err<0n&&center+b-err>0n,"signed real endpoints")}
 // Exact character trace controls on split Kummer factors, F29.
 const mod=x=>((x%29)+29)%29,pow=(x,n)=>{let r=1;for(let j=0;j<n;j++)r=mod(r*x);return r};let z=Array.from({length:28},(_,i)=>i+1).find(x=>x!==1&&pow(x,7)===1);
 for(let a=0;a<7;a++)for(let b=0;b<7;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){let tr=0;for(let i=0;i<7;i++)for(let j=0;j<2;j++)tr=mod(tr+pow(z,i*(a+b))*pow(28,j*(c+d)));ck("Hodge",tr===((a+b)%7===0&&(c+d)%2===0?14:0),"character trace")}
 // Projection-sweep frame: exact scaled coordinates, alternating rational orthogonal projectors.
 const norm=a=>a.reduce((s,x)=>s+x*x,0n),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(a,s)=>a.map(x=>x*s);
 const P=(a,i)=>i===0?[25n*a[0],0n]:i===1?[9n*a[0]+12n*a[1],12n*a[0]+16n*a[1]]:[0n,25n*a[1]];
 for(let x=-10n;x<=10n;x++)for(let y=-10n;y<=10n;y++){let f=[x,y],Q=f,E=0n,L=0n;for(let i=0;i<3;i++){E+=norm(sub(scale(f,25n),P(f,i)));let next=P(Q,i);L=625n*L+norm(sub(scale(Q,25n),next));Q=next}let loss=25n**6n*norm(f)-norm(Q);ck("YM",L===loss,"orthogonal telescope");ck("YM",E*25n**4n<=6n*L,"frame <=6 loss");ck("YM",L<=6n*E*25n**4n,"loss <=6 frame")}
 return {counts,dimension:l.length,ratioUpper,highEndpoint:String(h.at(-1)/1000n)};
}
module.exports=()=>campaign(milli);
if(require.main===module)console.log(JSON.stringify(campaign(milli)));
