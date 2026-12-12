// Johl Brown / DASHI, ChatGPT-assisted; classical finite-character Fourier and conditional expectation.
function ambientAudit(source,c){
 const ok=(b,m)=>{if(!b)throw Error(m)},key=x=>x.flat().join(","),eq=(a,b)=>key(a)===key(b),mod=(x,m=3n)=>(x%m+m)%m;
 const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n),mv=(A,x)=>A.map(a=>dot(a,x)),T=A=>A[0].map((_,i)=>A.map(row=>row[i])),mm=(A,B)=>A.map(a=>T(B).map(b=>dot(a,b))),mat=A=>A.map(a=>a.map(BigInt));
 const I=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>BigInt(i===j))),add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
 const D=mat(c.D),G=mat(c.G),w=mat(c.w),w2=mm(w,w),B=I.map((a,i)=>sub(a,w2[i]));
 const read=name=>mat(JSON.parse(source.match(new RegExp(name+" = np.array\\((\\[[\\s\\S]*?\\])\\s*,\\s*dtype=int\\)"))[1].replace(/,\s*\]/g,"]")));
 const U=read("U"),R=read("R"),J=read("J"),digits=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>BigInt(Math.floor(i/3**j)%3))),reps=digits.map(d=>mv(R,d)),q=x=>mv(U,x).map(v=>mod(v));
 const ex=(p,x)=>mod(-dot(p,mv(J,x))),omega=[[1n,0n],[0n,1n],[-1n,-1n]],plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],conj=([a,b])=>[a-b,-b],norm=([a,b])=>a*a-a*b+b*b,sum=xs=>xs.reduce(plus,[0n,0n]);
 const H=digits.map(p=>digits.map(x=>omega[Number(ex(p,x))]));
 let gram=0;for(let i=0;i<81;i++)for(let j=0;j<81;j++){ok(eq(sum(H.map(row=>mul(conj(row[i]),row[j]))),[i===j?81n:0n,0n]),"character Gram");gram++}
 // Actual first seam: enumerate all 81^2 lattice residues, not a root-only proxy.
 let chart=0;const seen=new Set();for(const x of reps)for(const z of reps){const y=add(x,mv(D,z)),k=key(y.map(v=>mod(v)));ok(!seen.has(k)&&eq(q(y),q(x)),"ambient chart");seen.add(k);chart++}
 // Relative (dephased) local rows. Original global character exponents
 // are modulo 3^(n+1), not always in Q(omega) before dephasing.
 let relative=0,offsetNonC3=0,tail=0;let P=I,Q=I;
 for(let n=0;n<=24;n++){
 const next=mm(B,Q),den=3n**BigInt(n+1),scale=den/3n;
 for(let s=0;s<7;s++){
 const x=add(reps[(s*13+n)%81],mv(P,reps[(s*7+n*11)%81]));
 for(let j=0;j<81;j++){
 const k=reps[j],a=dot(k,mv(G,mv(next,x)));
 if(mod(a,scale)!==0n)offsetNonC3++;
 for(let l=0;l<81;l+=5){
 const z=reps[l],y=add(x,mv(P,z)),b=dot(k,mv(G,mv(next,y)));
 ok(mod(b-a,den)===mod(scale*ex(digits[j],digits[l]),den),"actual dephased local character");relative++;
 // equal coarse address follows from actual lattice ideal translation
 const v=mv(Q,sub(y,x));ok(eq(v,z.map(t=>t*3n**BigInt(n))),"exact tail reopen");tail++;
 }
 }
 }
 P=mm(D,P);Q=mm(B,Q);
 }
 let recovery=0,parseval=0,dc=0,masked=0;
 for(let s=0;s<27;s++){const a=digits.map((_,i)=>[BigInt((s*17+i*i*3)%53-26),BigInt((s*5+i*11)%31-15)]),y=H.map(row=>sum(row.map((w,i)=>mul(w,a[i]))));
 ok(eq(y[0],sum(a)),"mean mode");dc++;
 for(let i=0;i<81;i++){ok(eq(sum(H.map((row,j)=>mul(conj(row[i]),y[j]))),a[i].map(v=>81n*v)),"full ambient recovery");recovery++}
 ok(y.reduce((s,v)=>s+norm(v),0n)===81n*a.reduce((s,v)=>s+norm(v),0n),"Parseval");parseval++;
 const e=y.slice(1).reduce((s,v)=>s+norm(v),0n);ok(e===81n*a.reduce((s,v)=>s+norm(v),0n)-norm(y[0]),"detail energy");masked++;
 }
 return {ambientChart:chart,gramEntries:gram,depth:24,relativePhaseChecks:relative,tailChecks:tail,offsetsOutsideC3:offsetNonC3,reconstructionChecks:recovery,parsevalChecks:parseval,zeroModeChecks:dc,detailEnergyChecks:masked};
}
const fs=require('node:fs'),path=require('node:path');
const {audit}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const s=fs.readFileSync(path.join(__dirname,'exceptional_e8_centralizer_transport.py'),'utf8');
console.log(JSON.stringify(ambientAudit(s,audit(s,true)),null,2));
