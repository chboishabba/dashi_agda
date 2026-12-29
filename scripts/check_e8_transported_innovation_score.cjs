// Johl Brown / DASHI, ChatGPT-assisted. Original E8 actor and U; classical orthogonal finite permutation transport.
function audit(moving,source){
 const ok=(v,s)=>{if(!v)throw Error(s)},I=Array.from({length:8},(_,i)=>i),mod=x=>(x%3+3)%3,key=v=>v.reduce((s,x,i)=>s+x*3**i,0),vec=(x,n)=>Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3),mv=(M,x)=>M.map(r=>mod(r.reduce((s,z,i)=>s+z*x[i],0))),U=JSON.parse(source.match(/U = np.array\((\[[\s\S]*?\])\s*,\s*dtype=int\)/)[1].replace(/,\s*\]/g,"]"));
 const row=moving.split("\n").find(l=>l.startsWith("forward ("));const B=row.split(" = ")[1].split(" ∷ ").slice(0,8).map(s=>{let a=I.map(()=>0);for(const m of s.matchAll(/(neg3 )?x(\d)/g))a[+m[2]]+=m[1]?-1:1;return a});
 ok(B.length===8,"original actor");
 const N=6561,forward=Array.from({length:N},(_,i)=>key(mv(B,vec(i,8)))),back=Array(N),proj=Array.from({length:N},(_,i)=>key(mv(U,vec(i,8))));
 forward.forEach((j,i)=>{ok(back[j]===undefined,"actor bijection");back[j]=i});
 const moved=back.map(i=>proj[i]);const xs=Array.from({length:N},(_,i)=>BigInt((i*i+3*i)%41-20)),ws=xs.map((_,i)=>BigInt((i*17+3)%29-14));
 const dx=xs.map((_,i)=>BigInt(i%11-5)),dw=ws.map((_,i)=>BigInt(i%7-3));
 const sums=(f,p)=>{const out=Array(81).fill(0n);f.forEach((v,i)=>out[p[i]]+=v);return out},res=(f,p)=>{let s=sums(f,p);return f.map((v,i)=>81n*v-s[p[i]])},dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
 const x2=back.map(i=>xs[i]),w2=back.map(i=>ws[i]),rx=res(xs,proj),rw=res(ws,proj),r2=res(x2,moved),s2=res(w2,moved);
 let cov=0,nonDescent=0;const fibres=Array.from({length:81},()=>new Set());
 for(let i=0;i<N;i++){ok(moved[forward[i]]===proj[i]&&r2[forward[i]]===rx[i]&&s2[forward[i]]===rw[i],"actual observer residual square");cov++;fibres[proj[i]].add(proj[forward[i]])}
 nonDescent=fibres.filter(s=>s.size>1).length;ok(nonDescent>0,"fixed observer negative control");
 ok(dot(rx,rx)===dot(r2,r2)&&dot(rw,rw)===dot(s2,s2)&&dot(rx,rw)===dot(r2,s2),"actual paired residual invariance");
 const a=x2.map((x,i)=>x+dx[i]),b=w2.map((x,i)=>x+dw[i]),ra=res(a,moved),rb=res(b,moved),rd=res(dx,moved),re=res(dw,moved);
 ok(ra.every((x,i)=>x===r2[i]+rd[i])&&rb.every((x,i)=>x===s2[i]+re[i]),"actual innovation residual");
 ok(dot(ra,rb)===dot(r2,s2)+dot(r2,re)+dot(rd,s2)+dot(rd,re),"four-term residual score");
 // Full finite group of represented pair-preserving signed permutations.
 const permutations=a=>a.length===0?[[]]:a.flatMap((x,i)=>permutations(a.filter((_,j)=>j!==i)).map(p=>[x,...p]));
 const id=I,quarter=[9,0,11,2,13,4,15,6],anti=I.map(i=>i+8),conj=[0,9,2,11,4,13,6,15],compose=(a,b)=>b.map(i=>a[i&7]^(i&8)),inverse=a=>{let b=[];a.forEach((v,i)=>b[v&7]=i|(v&8));return b},eq=(a,b)=>a.every((v,i)=>v===b[i]),apply=(a,x)=>a.map(v=>(v&8)?-x[v&7]:x[v&7]),xx=[1n,-2n,3n,5n,-7n,11n,13n,-17n],ww=[2n,3n,0n,-1n,4n,7n,8n,9n];
 ok(eq(compose(quarter,quarter),anti)&&eq(compose(compose(conj,quarter),conj),inverse(quarter)),"dihedral relations");
 let actors=0,compositions=0,sparse=0,signedZero=0;
 const buf=new DataView(new ArrayBuffer(8)),bits=x=>{buf.setFloat64(0,x);return buf.getBigUint64(0)},val=x=>{buf.setBigUint64(0,x);return buf.getFloat64(0)};
 for(const p of permutations([0,1,2,3]))for(let swaps=0;swaps<16;swaps++)for(let signs=0;signs<256;signs++){
  const actor=I.map(i=>2*p[i>>1]+((i&1)^((swaps>>(i>>1))&1))+8*((signs>>i)&1));
  const rev=inverse(actor),x=apply(actor,xx),w=apply(actor,ww);
  ok(eq(compose(actor,rev),id)&&eq(compose(rev,actor),id)&&dot(x,w)===dot(xx,ww),"pair actor inverse/dot");
  for(let j=0;j<4;j++){const k=p[j];ok(dot(x.slice(j*2,j*2+2),x.slice(j*2,j*2+2))===dot(xx.slice(k*2,k*2+2),xx.slice(k*2,k*2+2)),"sector energy");
    const z=x.slice();z[2*j]+=23n;const reopened=apply(rev,z);ok(reopened.every((v,i)=>i>>1===k||v===xx[i]),"sparse canonical locality");sparse++}
  for(const g of [quarter,anti,conj]){ok(eq(apply(g,x),apply(compose(actor,g),xx)),"actor composition");compositions++}
  const z=I.map(i=>i&1?-0:0),view=actor.map(v=>val(bits(z[v&7])^(BigInt(v&8)<<60n))),restored=rev.map(v=>val(bits(view[v&7])^(BigInt(v&8)<<60n)));
  ok(restored.every((v,i)=>bits(v)===bits(z[i])),"signed zero inverse");signedZero++;
  actors++;
 }
 return {actualOriginalStates:cov,fixedObserverNonDescentFibres:nonDescent,actualInnovationCoordinates:2*N,actualPairEnergyAndScoreIdentities:4,representedActors:actors,sectorLocalityChecks:sparse,compositionChecks:compositions,signedZeroChecks:signedZero,scope:"exact independent JS arithmetic against original Agda forward and Python U; no Rust/Agda execution"};
}
const fs=require('node:fs'),path=require('node:path'),root=path.join(__dirname,'..');console.log(JSON.stringify(audit(fs.readFileSync(path.join(root,'DASHI/Cognition/Teleodynamics/E8MovingRamifiedObserverExact.agda'),'utf8'),fs.readFileSync(path.join(root,'scripts/exceptional_e8_centralizer_transport.py'),'utf8')),null,2));
