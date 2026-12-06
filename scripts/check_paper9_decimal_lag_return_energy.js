// Original moving carry lag-return geometry, exact finite energy and bound.
// Cyclic wraps are artificial finite boundary terms, never source recurrence.
function lagAudit(s,m,N){
 const B=10**m, require=(v,msg)=>{if(!v)throw Error(msg)};
 const words=Array.from({length:N},(_,i)=>Number(s.slice(i,i+m)));
 const c=Array(B).fill(0);for(const w of words)c[w]++;
 const D=c.map(x=>B*x-N),U=N-B*Math.min(...c),global=D.reduce((a,x)=>a+BigInt(x)**2n,0n);
 const hs=[1,4,16,64,256].filter(h=>h<=N),Hmax=hs.at(-1);
 const lag=[];let checks=0;
 for(let h=1;h<Hmax;h++){
  let linear=0,wrap=0;
  for(let i=0;i<N;i++)if(words[i]===words[(i+h)%N]){if(i+h<N)linear++;else wrap++}
  require(wrap<=h,"wrap cap");checks++;
  lag.push({h,linear,wrap,cyclic:linear+wrap,linearBias:B*linear-(N-h)});
 }
 const rows=[];
 for(const H of hs){
  let S=BigInt(N)*BigInt(H)*BigInt(B-1),upper=S;
  for(const {h,linear,cyclic} of lag.slice(0,H-1)){
    S+=2n*BigInt(H-h)*BigInt(B*cyclic-N);
    upper+=2n*BigInt(H-h)*BigInt(B*(linear+h)-N);
  }
  let V=BigInt(B)*S,Vup=BigInt(B)*upper;
  // Independent sliding count update, squared norm in exact integer.
  let q=Array(B).fill(0);for(let j=0;j<H;j++)q[words[j]]++;
  let a=q.reduce((x,v)=>x+BigInt(B*v-H)**2n,0n),direct=0n;
  for(let i=0;i<N;i++){
    direct+=a;
    let u=words[i],v=words[(i+H)%N];
    if(u!==v){
      a-=BigInt(B*q[u]-H)**2n+BigInt(B*q[v]-H)**2n;
      q[u]--;q[v]++;
      a+=BigInt(B*q[u]-H)**2n+BigInt(B*q[v]-H)**2n;
    }
  }
  require(direct===V&&V>=0n&&V<=Vup,"lag energy identity and boundary");checks++;
  let denom=BigInt(H)**2n,nn=BigInt(N),bb=BigInt(B),uu=BigInt(U);
  require(denom*global<=nn*V,"Jensen");checks++;
  require(bb*denom*uu*uu<=(bb-1n)*nn*V,"balanced bottleneck Cauchy");checks++;
  // Useful finite lower occupancy certificate using only NONCYCLIC
  // pair counts and a worst-case wrap cost. No global count in bound.
  let num=(bb-1n)*nn*Vup,den=bb*denom;
  require(den*uu*uu<=num,"worst-case wrap certificate");checks++;
  // Zero-pad the CENTERED observation vector, not the digits. All
  // partial endpoint windows retained with their actual length.
  let Slin=nn*BigInt(H)*BigInt(B-1);
  for(const {h,linearBias} of lag.slice(0,H-1))
    Slin+=2n*BigInt(H-h)*BigInt(linearBias);
  const Vlin=bb*Slin, W=BigInt(N+H-1);
  let counts=Array(B).fill(0),len=1,squares=1n,actual=0n;
  counts[words[0]]=1;
  for(let j=1-H;j<N;j++){
    actual+=bb*bb*squares-bb*BigInt(len)**2n;
    if(j>=0){
      let w=words[j];squares-=BigInt(2*counts[w]-1);counts[w]--;len--;
    }
    if(j+H<N){
      let w=words[j+H];squares+=BigInt(2*counts[w]+1);counts[w]++;len++;
    }
  }
  require(len===0&&squares===0n&&actual===Vlin&&Vlin>=0n,"linear padded energy");checks++;
  require(denom*global<=W*Vlin,"linear Jensen");checks++;
  let linNum=(bb-1n)*W*Vlin,linDen=bb*denom;
  require(linDen*uu*uu<=linNum,"linear occupancy certificate");checks++;
  rows.push({H,V:String(V),Vup:String(Vup),Vlin:String(Vlin),linearWindowCount:Number(W),
    unmatchedUpperSquaredNumerator:String(linNum),unmatchedUpperSquaredDenominator:String(linDen),
    unmatchedFractionUpper:Math.min(1,Math.sqrt(Number(linNum)/Number(linDen))/N),
    unclippedLinearUpper:Math.sqrt(Number(linNum)/Number(linDen))/N,
    worstWrapUpper:Math.sqrt(Number(num)/Number(den))/N});
 }
 return {m,N,U,globalEnergy:String(global),lag,rows,checks};
}
function residueAudit(s,z){
 const require=(v,msg)=>{if(!v)throw Error(msg)};
 let checks=0,rows=[];
 const d=z.d,a=z.a,L=s.length;
 for(let h of [1,2,5,16,64].filter(h=>h<L)){
  const multiplier=10n**BigInt(h)-1n;
  let r=a%d,counts=[1,2,3].map(m=>({m,h,forward:0,backward:0,near:0,linear:0}));
  for(let j=0;j+h<L;j++){
    const delta=multiplier*r%d;
    for(const c of counts){
      if(j+h+c.m>L)continue;
      const B=10n**BigInt(c.m),t=B*r%d;
      const f=B*delta+t<d,b=B*(d-delta)<=t;
      const hit=s.slice(j,j+c.m)===s.slice(j+h,j+h+c.m);
      require(!(f&&b)&&hit===(f||b),"signed carry-return identity");
      const near=B*delta<d||B*(d-delta)<d;
      require(!hit||near,"necessary near-return");
      c.forward+=Number(f);c.backward+=Number(b);c.near+=Number(near);c.linear+=Number(hit);checks+=2;
    }
    r=10n*r%d;
  }
  for(const c of counts){require(c.forward+c.backward===c.linear,"disjoint signs");checks++;rows.push(c)}
 }
 return {checks,rows};
}
function periodic(m){
 const a=Array(10*m+1).fill(0),out=[];
 function db(t,p){if(t>m){if(m%p===0)out.push(...a.slice(1,p+1));return;}a[t]=a[t-p];db(t+1,p);for(let j=a[t-p]+1;j<10;j++){a[t]=j;db(t+1,t)}}
 db(1,1);return out.join("");
}
function audit(run){
 let rows=[],returns=[],controls=[],checks=0;
 const source=run((L,digits,moving,z)=>{
  if(digits!==moving||!z)throw Error("source callback");
  let r=residueAudit(moving,z);returns.push({L,...r});checks+=r.checks;
  for(let m=1;m<=3;m++){
    let v=lagAudit(moving,m,L-m+1);
    for(const x of r.rows.filter(x=>x.m===m&&x.h<v.rows.at(-1).H)){
      if(v.lag[x.h-1].linear!==x.linear)throw Error("independent return count");checks++;
    }
    rows.push({L,...v});checks+=v.checks;
  }
 });
 const cyc=periodic(2).repeat(41),zero="0".repeat(4002);
 for(const [kind,s,m,N] of [["periodic",cyc,2,4000],["periodic",cyc,3,4000],["zero",zero,1,4000],["clustered",Array.from({length:10},(_,i)=>String(i).repeat(100)).join(""),1,1000]]){
  const v=lagAudit(s,m,N);controls.push({kind,...v});checks+=v.checks;
 }
 if(controls[0].U!==0||controls[1].U!==4000||controls[2].U!==4000||controls[3].U!==0)throw Error("negative controls");
 checks++;
 return {schema:"paper9-source-lag-return-energy-v2",checks,source:{cross:source.cross,carries:source.carries,windows:source.windows},rows,returns,controls,normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined" && module.exports)module.exports=audit;
if(typeof require!=="undefined" && require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
