// Classical CRT, Conway FRACTRAN; JMD Monster-CRT Codec inspiration.
// Independent exact BigInt reference, not native or Agda acceptance.
function campaign(){
 const need=(x,m)=>{if(!x)throw Error(m)};
 const pow=(a,b)=>a**BigInt(b);
 function modpow(a,b,m){let y=1n%m;a%=m;while(b){if(b&1n)y=y*a%m;b>>=1n;if(b)a=a*a%m}return y}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n];
 const chart=(controls,lanes,rules)=>{
  const p=primes.slice(0,controls+lanes),m=p.map(()=>1n);
  const rs=rules.map(({source,target,delta})=>{
   const q=p.map(()=>1n);q[source]=p[source];let a=p[target],b=p[source];
   for(const [lane,count,consume] of delta){let i=controls+lane;const v=pow(p[i],count);
    if(consume){q[i]*=v;b*=v}else a*=v
   }
   need(gcd(a,b)===1n,"reduced rule");
   q.forEach((v,i)=>{if(v>m[i])m[i]=v});return {a,b,q};
  });
  function select(r){need(r.length===m.length&&r.every((x,i)=>x>=0n&&x<m[i]),"residue shape");
   const i=rs.findIndex(x=>x.q.every((q,j)=>r[j]%q===0n));return i<0?rs.length:i
  }
  const lift=i=>m.map((x,j)=>x*rs[i].q[j]);
  const project=(n,ms=m)=>ms.map(x=>n%x);
  const fromVal=(pc,es,ms=m)=>ms.map(x=>es.reduce((a,e,i)=>a*modpow(p[controls+i],e,x)%x,p[pc]%x));
  const encode=(pc,es)=>es.reduce((a,e,i)=>a*p[controls+i]**e,p[pc]);
  function advance(i,r){const L=lift(i);need(r.length===L.length&&r.every((x,j)=>x>=0n&&x<L[j]),"lift range");need(select(r.map((x,j)=>x%m[j]))===i,"priority");
   const {a,b,q}=rs[i];return m.map((x,j)=>{
    if(x===1n)return 0n;need(r[j]%q[j]===0n,"local division");const u=b/q[j],phi=x-x/p[j];
    return (r[j]/q[j])*(a%x)*modpow(u,phi-1n,x)%x
   })
  }
  // Reverse demand, then forward replay from ONE initial projection.
  // This independent oracle uses gcd rather than primary-factor stripping.
  function plan(word){
   const rows=Array(word.length+1);rows[word.length]=m.slice();
   for(let k=word.length-1;k>=0;k--){
    const r=rs[word[k]];need(r,"ordinal");
    rows[k]=rows[k+1].map((x,j)=>{const d=r.q[j]*(x/gcd(r.a,x));return d>m[j]?d:m[j]});
   }
   return rows
  }
  function demandExponents(word,repeats){
   need(repeats>=0n&&word.every(i=>rs[i]),"repeat shape");
   const exponent=(n,p)=>{let e=0n;while(n%p===0n){n/=p;e++}return e};
   return m.map((x,j)=>{
    const g=exponent(x,p[j]);if(!word.length||repeats===0n)return g;
    let shift=0n,floor=g;
    for(let k=word.length-1;k>=0;k--){
     const {a,b}=rs[word[k]],d=exponent(b,p[j])-exponent(a,p[j]);
     shift+=d;floor+=d;if(floor<g)floor=g;
    }
    const extra=(repeats-1n)*shift;
    const lower=floor+(extra>0n?extra:0n),end=g+repeats*shift;
    return lower>end?lower:end
   })
  }
  function replayWord(word,r,halt=false){
   const rows=plan(word);
   need(r.length===m.length&&r.every((x,j)=>x>=0n&&x<rows[0][j]),"initial range");
   for(let k=0;k<word.length;k++){
    const i=word[k],{a,b,q}=rs[i];
    need(select(r.map((x,j)=>x%m[j]))===i,"prefix original priority");
    r=rows[k+1].map((x,j)=>{
     const f=gcd(a,x),d=x/f;
     need(r[j]%q[j]===0n&&rows[k][j]%(q[j]*d)===0n,"precision");
     if(d===1n)return 0n;
     return f*((r[j]/q[j])*(a/f)*modpow(b/q[j],d-d/p[j]-1n,d)%d)
    });
   }
   need(!halt||select(r)===rs.length,"prefix not halted");
   return r
  }
  const modulus=m.reduce((a,b)=>a*b,1n),lcm=rs.reduce((a,r)=>a/gcd(a,r.b)*r.b,1n);need(modulus===lcm,"denominator lcm");
  return {rs,m,modulus,select,lift,project,fromVal,encode,advance,plan,replayWord,demandExponents,primes:p}
 };
 const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const rule=(source,target,delta=[])=>({source,target,delta});
 const fixture=[rule(0,1,[[0,1,true],[0,1,true],[1,3,false]]),rule(0,2),rule(1,0,[[0,1,false]])];
 let selections=0,steps=0,states=0,huge=0,refused=0,halting=0,tables=0,prefixCases=0,prefixSteps=0,prefixHalts=0,repeatCases=0;
 function repeatCheck(c,word,k){
  const expanded=Array.from({length:k},()=>word).flat();
  const want=c.plan(expanded)[0];
  const actual=c.demandExponents(word,BigInt(k)).map((e,j)=>c.primes[j]**e);
  need(same(want,actual),"compressed demand");repeatCases++
 }
 function prefix(c,n,limit){
  let x=n;const word=[];
  for(let k=0;k<limit;k++){
   const i=c.rs.findIndex(r=>x*r.a%r.b===0n);
   if(i<0)break;
   word.push(i);x=x*c.rs[i].a/c.rs[i].b;
  }
  const halt=c.rs.every(r=>x*r.a%r.b!==0n);
  const rows=c.plan(word);
  need(same(c.replayWord(word,c.project(n,rows[0]),halt),c.project(x)),"prefix endpoint");
  prefixCases++;prefixSteps+=word.length;if(halt)prefixHalts++;
  repeatCheck(c,word.slice(0,4),Number(n%5n));
 }
 function replay(c,n){
  const i=c.rs.findIndex(r=>n*r.a%r.b===0n),expected=i<0?c.rs.length:i;
  need(c.select(c.project(n))===expected,"guard ordinal");selections++;
  if(i>=0){need(same(c.advance(i,c.project(n,c.lift(i))),c.project(n*c.rs[i].a/c.rs[i].b)),"lifted endpoint");steps++}else halting++;
 }
 let c=chart(3,2,fixture);tables++;need(c.modulus===294n,"actual fixture modulus");
 for(let n=1n;n<=4096n;n++){replay(c,n);prefix(c,n,24)}
 for(let pc=0;pc<3;pc++)for(let a=0n;a<5n;a++)for(let b=0n;b<5n;b++){let es=[a,b],n=c.encode(pc,es);need(same(c.fromVal(pc,es),c.project(n)),"valuation projection");states++;replay(c,n)}
 let es=[1n<<4096n,3n],r=c.fromVal(0,es);need(c.select(r)===0,"huge selection");need(same(c.advance(0,c.fromVal(0,es,c.lift(0))),c.fromVal(1,[es[0]-2n,6n])),"huge step");huge++;
 const collision=chart(2,1,[rule(0,1,[[0,1,true]]),rule(1,0)]);tables++;
 need(collision.modulus===30n&&same(collision.project(10n),collision.project(250n))&&collision.select(collision.project(10n))===0,"collision");
 need(!same(collision.project(3n),collision.project(75n)),"noncongruence");
 replay(collision,10n);replay(collision,250n);
 const word=Array.from({length:256},(_,i)=>i%2),plan=collision.plan(word);
 need(same(plan[0],[4n,3n,5n**129n]),"numerator precision credit");
 need(same(collision.replayWord(word,collision.fromVal(0,[128n],plan[0]),true),collision.fromVal(0,[0n])),"long prefix");
 prefixCases++;prefixSteps+=word.length;prefixHalts++;
 const hugeRepeats=1n<<4096n;
 need(same(collision.demandExponents([0,1],hugeRepeats),[2n,1n,hugeRepeats+1n]),"symbolic huge repetition");
 for(const w of [[],[0],[1],[0,1],[1,0],[0,0,1]])for(let k=0;k<20;k++)repeatCheck(collision,w,k);

 let seed=123456789n;
 const random=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n))};
 for(let t=0;t<32;t++){
  let rules=[];for(let j=0;j<8;j++){const source=random(3),target=(source+1+random(2))%3,d=[];
   for(let k=0;k<5;k++)if(random(3)!==0)d.push([k,1+random(4),random(2)===0]);
   rules.push(rule(source,target,d))
  }
  c=chart(3,5,rules);tables++;
  for(let j=0;j<256;j++){
   const pc=random(3),e=Array.from({length:5},()=>BigInt(random(9))),n=c.encode(pc,e);
   need(same(c.fromVal(pc,e),c.project(n)),"synthetic valuation projection");states++;replay(c,n);prefix(c,n,24)
  }
 }
 c=chart(3,2,fixture);
 for(const fail of [()=>c.select([]),()=>c.select(c.m),()=>c.advance(1,c.project(98n,c.lift(1))), ()=>c.advance(0,c.project(98n,c.lift(0)).map((x,i)=>i?x:-1n)),()=>c.replayWord([1],c.project(98n,c.plan([1])[0])),()=>c.replayWord([],c.project(98n),true),()=>c.plan([c.rs.length])]){
  let rejected=false;try{fail()}catch(e){rejected=true}need(rejected,"invalid receipt accepted");refused++;
 }
 // JMD's selected 15 prime-power factors are a reference codec, not the
 // atlas of all future compiled tables. 73 is not a factor of M.
 const monster=[2n**46n,3n**20n,5n**9n,7n**6n,11n**2n,13n**3n,17n,19n,23n,29n,31n,41n,47n,59n,71n].reduce((a,b)=>a*b,1n);
 need(monster===808017424794512875886459904961710757005754368000000000n&&monster%73n!==0n,"Monster basis");
 return {tables,selections,steps,halting,states,huge,refused,prefixCases,prefixSteps,prefixHalts,repeatCases,collision:{modulus:"30",input:["10","250"],output:["3","75"]}};
}
console.log(JSON.stringify(campaign()));
