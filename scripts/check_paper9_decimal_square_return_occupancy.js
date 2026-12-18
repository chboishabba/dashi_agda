// Exact square-only enclosure of actual fixed-lag return occupancy.
// No dyadic radical or digit materialization is needed by the interval bound.
function sqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
function squareBucket(Q,T,L){
 const F=426880n*10n**BigInt(L)*Q,R=10005n*F*F,S=T*T,x=sqrt(R/S);
 if(!(x*x*S<=R&&R<(x+1n)**2n*S))throw Error("radical square bucket");
 return x;
}
function returnCounter(m,h){
 const B=10n**BigInt(m),T=10n**BigInt(h),period=B*T,base=[];
 function countTo(start,end,w){
  if(end<=start)return 0n;
  // first integer >=start congruent to w modulo B
  const first=start+(w-start%B+B)%B;
  return first>=end?0n:1n+(end-1n-first)/B;
 }
 let total=0n;
 for(let w=0n;w<B;w++){base.push(total);total+=countTo(w*T,(w+1n)*T,w)}
 if(total!==T)throw Error("reference mass");
 return {
  prefix(x){if(x<0n)throw Error("negative integer");let r=x%period,w=r/T;return x/period*total+base[Number(w)]+countTo(w*T,r,w)},
  hit(q){const r=q%period;return r/T===r%B}
 };
}
function audit(run){
 let getSeries,rows=[],checks=0;
 const ck=(v,msg)=>{if(!v)throw Error(msg);checks++};
 for(let m=1;m<=2;m++)for(let h=1;h<=3;h++){
   let counter=returnCounter(m,h),n=BigInt(10**(m+h)),sum=0n;
   for(let x=0n;x<=n;x++){
     ck(counter.prefix(x)===sum,"literal reference prefix");
     if(counter.hit(x))sum++;
   }
   ck(counter.prefix(2n*n)===2n*10n**BigInt(h),"period doubling");
 }
 const source=run((L,digits,moving,z)=>{
  ck(digits===moving,"original source");
  let depth=z.n;
  for(const n of [...new Set([Math.max(1,Math.floor(depth/4)),Math.max(1,Math.floor(depth/2)),Math.max(1,Math.floor(3*depth/4)),depth])]){
   const v=getSeries(n),lo=squareBucket(v.seriesHighD,v.seriesHighN,L),hi=squareBucket(v.seriesLowD,v.seriesLowN,L);
   ck(lo<=z.P&&z.P<=hi,"actual admitted floor enclosed");
   let l=Array(L+1),u=Array(L+1);l[L]=lo;u[L]=hi;
   for(let j=L;j>0;j--){l[j-1]=l[j]/10n;u[j-1]=u[j]/10n}
   const stats=[];
   for(let m=1;m<=3;m++)for(let h of [1,2,5,16,64]){
    const N=L-m-h+1;if(N<1)continue;
    const counter=returnCounter(m,h);
    let forced=0,possible=0,actual=0,unresolved=0,exact=0;
    for(let j=0;j<N;j++){
     const i=j+m+h,lower=l[i],upper=u[i],size=upper-lower+1n;
     const count=counter.prefix(upper+1n)-counter.prefix(lower);
     ck(count>=0n&&count<=size,"interval mass bound");
     const hit=digits.slice(j,j+m)===digits.slice(j+h,j+h+m);
     ck((count!==size||hit)&&(count!==0n||!hit),"three-way return witness");
     forced+=Number(count===size);possible+=Number(count>0n);actual+=Number(hit);
     unresolved+=Number(count>0n&&count<size);exact+=Number(size===1n);
    }
    ck(forced<=actual&&actual<=possible&&possible-forced===unresolved,"return interval envelope");
    if(lo===hi)ck(forced===actual&&possible===actual,"admitted exact return readback");
    stats.push({m,h,N,forced,actual,possible,unresolved,exact});
   }
   rows.push({L,n,sourceCutoff:depth,deepSquareAdmitted:lo===hi,stats});
  }
 },null,fn=>getSeries=fn);
 return {schema:"paper9-square-fixed-lag-occupancy-v1",checks,source:{cross:source.cross,carries:source.carries,windows:source.windows},rows,normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined"&&module.exports){module.exports=audit;module.exports.squareBucket=squareBucket;}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
