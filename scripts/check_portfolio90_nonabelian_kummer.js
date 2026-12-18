// Classical Kummer, Artin, and cyclic cohomology calculations on original x^3-2 and cyclotomic tower. Exact finite reference.
function campaign(){
 let checks=0,groupPairs=0,restriction=0,conjugacy=0,goodPrimeCases=0,localOrbitChecks=0,collisions=0,cohomology=0,ramifiedChecks=0;
 const ck=(x,m)=>{checks++;if(!x)throw Error(m)},mod=(a,m)=>(a%m+m)%m,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 function pow(a,k,m){let b=1;for(;k;k=Math.floor(k/2),a=a*a%m)if(k%2)b=b*a%m;return b}
 function order(a,m){let x=1,d=0;do{x=x*a%m;d++}while(x!==1);return d}
 function inv(a,m){for(let j=1;j<m;j++)if(a*j%m===1)return j;throw Error("nonunit")}
 const primes=Array.from({length:194},(_,i)=>i+5).filter(p=>Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(d=>p%d));
 const mul=(x,y,m)=>[x[0]*y[0]%m,mod(x[1]+x[0]*y[1],3)];
 const inverse=(x,m)=>{let a=inv(x[0],m);return [a,mod(-a*x[1],3)]};
 const act=(x,j)=>mod(x[0]*j+x[1],3);
 const type=x=>Array.from({length:3},(_,i)=>i).filter(i=>act(x,i)===i).length-1;
 function conjugates(x,G,m){return new Set(G.map(y=>mul(mul(y,x,m),inverse(y,m),m).join(",")))}
 function orbitType(G,map){let seen=new Set(),out={};for(let x of G){let k=x.join(",");if(seen.has(k))continue;let y=x,d=0;do{seen.add(y.join(","));y=map(y);d++}while(y.join(",")!==k);out[d]=(out[d]??0)+1}return out}
 for(let n=1;n<=5;n++){
  let m=3**n,U=Array.from({length:m-1},(_,i)=>i+1).filter(a=>a%3),G=U.flatMap(a=>[0,1,2].map(b=>[a,b]));
  // Original monomial z^i alpha^j. z -> z^a, alpha -> z^(m/3*b) alpha.
  const mon=(g,i,j)=>[mod(g[0]*i+g[1]*(m/3)*j,m),j];
  for(const x of G){
   ck(eq(mul(x,inverse(x,m),m),[1,0]),"inverse");
   if(n>1){ck(x[0]%(m/3)%3===x[0]%3,"restriction action");restriction++}
   const c=conjugates(x,G,m),pred=G.filter(y=>y[0]===x[0]&&type(y)===type(x));ck(eq([...c].sort(),pred.map(y=>y.join(",")).sort()),"complete conjugacy via cyclotomic and standard trace");conjugacy++;
   for(const y of G){
    const z=mul(x,y,m);ck(eq(mon(z,1,1),mon(x,...mon(y,1,1))),"actual monomial composition");ck(eq(Array.from({length:3},(_,j)=>act(z,j)),Array.from({length:3},(_,j)=>act(x,act(y,j)))),"affine action");groupPairs++;
    if(n>1){let r=m/3;ck(eq([z[0]%r,z[1]],mul([x[0]%r,x[1]],[y[0]%r,y[1]],r)),"multiplicative restriction");restriction++}
   }
  }
  let hist=new Map();
  for(const p of primes){
   let a=p%m,d=order(a,m),roots=Array.from({length:p},(_,x)=>x).filter(x=>x*x%p*x%p===2%p).length;
   let b=p%3===1&&pow(2,(p-1)/3,p)!==1?1:0,g=[a,b];
   ck(roots-1===type(g),"original cubic root count");
   let t=type(g)===2?1:type(g)===0?2:3,D=lcm(d,t);
   let o=orbitType(G,x=>mul(g,x,m));ck(o[D]===G.length/D&&Object.keys(o).length===1,"regular orbit determinant");
   let affine=orbitType([[0],[1],[2]],x=>[act(g,x[0])]);ck(eq(affine,roots===3?{1:3}:roots===1?{1:1,2:1}:{3:1}),"cubic permutation determinant");
   // Relative action after the cyclotomic residue degree: original affine power.
   let gD=[1,0];for(let k=0;k<d;k++)gD=mul(gD,g,m);
   ck(gD[0]===1&&gD[1]===(a%3===1?d*b%3:0),"relative residue action");
   let key=a+","+D;let old=hist.get(key);if(old!==undefined&&old!==type(g))collisions++;hist.set(key,type(g));goodPrimeCases++;
  }
  if(n>=2){const a=4,g0=[a,0],g1=[a,1];ck(order(a,m)%3===0,"phase order");ck(eq(orbitType(G,x=>mul(g0,x,m)),orbitType(G,x=>mul(g1,x,m))),"regular spectral collision");ck(type(g0)!==type(g1),"standard separates");}
  // Inertia at 2 is kernel C3; its regular invariant cosets have induced sigma_2 cycles.
  const d2=order(2%m,m);const H=U.map(a=>[a,0]);let o=orbitType(H,x=>[2*x[0]%m,0]);ck(o[d2]===U.length/d2,"p2 inertia quotient");ck([0,1,2].every(j=>act([2,0],act([1,1],act([2,0],j)))===act([1,2],j)),"tame inversion");ramifiedChecks+=2;
  localOrbitChecks+=primes.length*3;
 }
 // Integral standard lattice coordinates (x,y) in e1=(1,-1,0),e2=(0,1,-1).
 const rot=([x,y])=>[-y,x-y],delta=([x,y])=>[-x-y,x-2*y],conj=([x,y])=>[x,x-y]; // transposition fixing coordinate 0, swaps 1,2.
 const plus=(a,b)=>a.map((x,i)=>x+b[i]);
 for(let x=-20;x<=20;x++)for(let y=-20;y<=20;y++){
  let v=[x,y];ck(eq(rot(rot(rot(v))),v),"rotation order");ck(eq(plus(plus(v,rot(v)),rot(rot(v))),[0,0]),"norm zero");
  ck(eq(conj(rot(conj(v))),rot(rot(v))),"reflection conjugates");let w=delta(v);ck(mod(w[0]+w[1],3)===0,"cokernel character");
  // original integral inversion of delta: x=(-2u+v)/3, y=(-u-v)/3
  let inImage=mod(x+y,3)===0;if(inImage){let lift=[(-2*x+y)/3,(-x-y)/3];ck(lift.every(Number.isInteger)&&eq(delta(lift),v),"exact coboundary inverse");}cohomology++;
 }
 for(let k=1;k<=6;k++){let m=3**k;let count=0;
  for(let x=0;x<m;x++)for(let y=0;y<m;y++){let w=delta([x,y]);if(w.every(t=>mod(t,m)===0)){count++;ck(x%(m/3)===0&&y===mod(-x,m),"fixed subgroup");if(k>1)ck(x%3===0&&y%3===0,"higher fixed classes reduce to zero");}}
  ck(count===3,"fixed group size");
 }
 const lift=[1,2],w=delta(lift);ck(w.every(x=>x%3===0),"Bockstein integral");ck(mod(w[0]/3+w[1]/3,3)!==0,"Bockstein generator");
 // The nine mod3 standard states: invariant line and quotient, no equivariant complement.
 for(let x=0;x<3;x++)for(let y=0;y<3;y++){let v=[x,y],q=mod(x+y,3);ck(mod(rot(v)[0]+rot(v)[1],3)===q,"quotient C3 trivial");ck(mod(conj(v)[0]+conj(v)[1],3)===mod(-q,3),"quotient reflection sign");if(q!==0)ck(!eq(rot(v).map(z=>mod(z,3)),v),"no fixed lift of nonzero quotient")}
 return {checks,groupPairs,restriction,conjugacy,goodPrimeCases,localOrbitChecks,collisions,cohomology,ramifiedChecks};
}
console.log(JSON.stringify(campaign(),null,2));
