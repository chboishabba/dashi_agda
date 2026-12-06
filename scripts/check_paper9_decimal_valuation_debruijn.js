// Exact finite radix / CRT / de Bruijn residual inverse checks.
// No external dependencies; all nontrivial arithmetic is BigInt.
function main() {
  const A = (n, v=0n) => Array(n).fill(v);
  const sum = a => a.reduce((s,x)=>s+x,0n);
  const abs = x=>x<0n?-x:x;
  const eq = (a,b) => {if (a!==b) throw Error(String(a)+" != "+String(b));};
  const inverse = (a,m) => {let x=1n; while((a*x)%m!==1n) x++; return x;};
  let crt=0, splits=0, inverseChecks=0, coupling=0;
  for(let m=1;m<=4;m++){
    let B=10n**BigInt(m), u=2n**BigInt(m), v=5n**BigInt(m);
    let inv=inverse(u,v);
    for(let w=0n;w<B;w++){
      let a=w%u,b=w%v;
      let t=((b-a)*inv%v+v)%v;
      let back=a+u*t;
      eq(back,w);
      eq(back%u,a);eq(back%v,b);
      crt++;
      if(m<4)for(let d=0n;d<10n;d++){
        let e=10n*w+d;
        eq(e/10n,w);eq(e%10n,d);
        eq(e,(e/B)*B+e%B);
        splits++;
      }
    }
    // signed rectangle; both prime marginals are unchanged.
    let counts=A(Number(B),1n);
    const get=(a,b)=>Number(a+u*(((b-a)*inv%v+v)%v));
    for(const [a,b,s] of [[0n,0n,1n],[1n,1n,1n],[0n,1n,-1n],[1n,0n,-1n]])
      counts[get(a,b)]+=s;
    let x=A(Number(u)),y=A(Number(v));
    counts.forEach((c,w)=>{x[w%Number(u)]+=c;y[w%Number(v)]+=c;});
    for(const c of x)eq(c,v);
    for(const c of y)eq(c,u);
    eq(sum(counts),B);eq(counts[get(0n,0n)],2n);coupling++;
  }
  // M counts the ten uniform append choices from each vertex.
  const M=(a,m)=>{
    let B=10**m, tail=B/10, b=A(B);
    for(let w=0;w<B;w++)for(let d=0;d<10;d++)b[(w%tail)*10+d]+=a[w];
    return b;
  };
  for(let m=1;m<=3;m++){
    let B=10**m;
    for(let seed=0;seed<16;seed++){
      let c=Array.from({length:B},(_,i)=>BigInt((i*i+seed*13+i*seed)%29));
      let n=sum(c), mc=M(c,m), r=c.map((x,i)=>10n*x-mc[i]);
      let v=c.slice();
      for(let k=0;k<m;k++)v=M(v,m);
      for(const x of v)eq(x,n);
      let acc=A(B), term=r.slice();
      for(let j=0;j<m;j++){
        let scale=10n**BigInt(m-1-j);
        acc=acc.map((x,i)=>x+scale*term[i]);term=M(term,m);
      }
      let d=c.map(x=>BigInt(B)*x-n);
      d.forEach((x,i)=>eq(x,acc[i]));
      if(sum(d.map(abs))>BigInt(m)*10n**BigInt(m-1)*sum(r.map(abs)))throw Error("L1 bound");
      inverseChecks++;
    }
  }
  return {crt, splits, coupling, inverseChecks, normalityProved:false};
}
if(typeof console!=="undefined") console.log(main());
