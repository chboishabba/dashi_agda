// Sharp joint return extrema on the actual square prefix interval.
// No periodic pi or probability assumption. Finite audit only.
function extrema(lo,hi,L,m,h){
 const N=L-h-m+1;if(N<=0)throw Error("invalid horizon");
 const a=lo.toString(),b=hi.toString();
 if(a.length!==L+1||b.length!==L+1||a[0]!==b[0]||lo>hi)throw Error("integer part mismatch");
 let checks=0,cylinders=0,lower=N+1,upper=-1,minWitness,maxWitness;
 function step(s,ref,i,d){
  if(i<=h)return s;
  let eq=d===ref[i-h],t=eq?Math.min(m-1,s.t+1):0;
  return {c:s.c+Number(eq&&s.t===m-1),t};
 }
 function extend(prefix,hit){
  const d=prefix.split("");
  for(let i=d.length;i<=L;i++){
    if(i<=h)d.push("0");
    else d.push(hit?d[i-h]:String((Number(d[i-h])+1)%10));
  }
  return d.join("");
 }
 function offer(s,ref,i,d){
  let p=i,free=L-p,k=Math.max(0,p-h),E=L-h;
  let extra=Math.max(0,E-k-Math.max(0,m-1-s.t));
  const l=s.c,u=s.c+extra;
  if(!(0<=l&&l<=u&&u<=N))throw Error("cylinder bounds");
  cylinders++;checks++;
  if(l<lower){lower=l;minWitness=extend(ref.slice(0,i)+d,false)}
  if(u>upper){upper=u;maxWitness=extend(ref.slice(0,i)+d,true)}
 }
 let sa={c:0,t:0},sb={c:0,t:0},i=1;
 for(;i<=L&&a[i]===b[i];i++)sa=step(sa,a,i,a[i]);
 sb=sa;
 if(i>L){offer(sa,a,L,a[L])}
 else{
  for(let d=Number(a[i])+1;d<Number(b[i]);d++)offer(step(sa,a,i,String(d)),a,i,String(d));
  sa=step(sa,a,i,a[i]);sb=step(sb,b,i,b[i]);i++;
  for(;i<=L;i++){
   for(let d=Number(a[i])+1;d<=9;d++)offer(step(sa,a,i,String(d)),a,i,String(d));
   for(let d=0;d<Number(b[i]);d++)offer(step(sb,b,i,String(d)),b,i,String(d));
   sa=step(sa,a,i,a[i]);sb=step(sb,b,i,b[i]);
  }
  offer(sa,a,L,a[L]);offer(sb,b,L,b[L]);
 }
 function actual(s){let n=0;for(let j=1;j<=N;j++)n+=Number(s.slice(j,j+m)===s.slice(j+h,j+h+m));return n}
 for(const [s,v] of [[minWitness,lower],[maxWitness,upper]]){
  if(BigInt(s)<lo||BigInt(s)>hi||actual(s)!==v)throw Error("literal extremum witness");
  checks++;
 }
 return {lower,upper,cylinders,checks,minWitness,maxWitness};
}
function audit(run,squareBucket,prior){
 let checks=0,fixtures=0,rows=[];
 for(let L=2;L<=4;L++)for(let m=1;m<=2;m++)for(let h=1;h<=3;h++){
  const N=L-h-m+1;if(N<1)continue;
  let scale=10**L;
  for(let seed=0;seed<30;seed++){
   let a=3*scale+(seed*271+19)%scale,b=Math.min(4*scale-1,a+seed*7+1);
   let r=extrema(BigInt(a),BigInt(b),L,m,h),lo=N+1,hi=-1;
   for(let q=a;q<=b;q++){let s=String(q),k=0;for(let j=1;j<=N;j++)k+=Number(s.slice(j,j+m)===s.slice(j+h,j+h+m));lo=Math.min(lo,k);hi=Math.max(hi,k)}
   if(r.lower!==lo||r.upper!==hi)throw Error("brute extrema");checks+=r.checks+1;fixtures++;
  }
 }
 let getSeries;
 const source=run((L,digits,moving,z)=>{
  for(const row of prior.rows.filter(r=>r.L===L)){
   const s=getSeries(row.n),lo=squareBucket(s.seriesHighD,s.seriesHighN,L),hi=squareBucket(s.seriesLowD,s.seriesLowN,L);
   let stats=[];
   for(const p of row.stats){
    const r=extrema(lo,hi,L,p.m,p.h);
    if(!(p.forced<=r.lower&&r.lower<=p.actual&&p.actual<=r.upper&&r.upper<=p.possible))throw Error("prior independent enclosure");
    checks+=r.checks+1;
    stats.push({m:p.m,h:p.h,N:p.N,oldLower:p.forced,oldUpper:p.possible,actual:p.actual,lower:r.lower,upper:r.upper,cylinders:r.cylinders});
   }
   rows.push({L,n:row.n,stats});
  }
 },null,f=>getSeries=f);
 return {schema:"paper9-sharp-square-return-range-v1",checks,fixtures,source:{cross:source.cross,carries:source.carries,windows:source.windows},rows,normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined"&&module.exports)module.exports=audit;
if(typeof require!=="undefined"&&require.main===module){const p=require('./check_paper9_decimal_square_return_occupancy.js');console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'),p.squareBucket,require('../Docs/support/reference/Paper9SquareReturnOccupancy20261201.json'))));}
