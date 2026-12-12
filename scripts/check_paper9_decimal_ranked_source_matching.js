// Exact rank-preserving matching of actual source word-start occurrences.
// Finite diagnostic only. No pi normality claim.
function matching(s,m,N,offset=0){
 const B=10**m;
 const require=(v,msg)=>{if(!v)throw Error(msg)};
 require(Number.isSafeInteger(4*B*N)&&m>=1&&m<=3&&N>=0&&offset>=0&&s.length>=offset+N+m-1,"bounded input");
 const positions=Array.from({length:B},()=>[]);
 for(let i=offset;i<offset+N;i++){
   const w=Number(s.slice(i,i+m));
   require(Number.isInteger(w)&&w>=0&&w<B,"literal word");
   positions[w].push(i);
 }
 const k=Math.min(...positions.map(x=>x.length)),U=N-B*k;
 let low=positions.findIndex(x=>x.length===k),seen=new Uint8Array(N),spans=[],residual=0,l1=0,maxGap=0,checks=0;
 function read(w,r){
   const i=positions[w][r];
   require(i>=offset&&i<offset+N&&Number(s.slice(i,i+m))===w,"reopen literal start");
   require(seen[i-offset]===0,"duplicate occurrence");seen[i-offset]=1;checks+=2;
   return i;
 }
 for(let r=0;r<k;r++){
   let lo=Infinity,hi=-1;
   for(let w=0;w<B;w++){let i=read(w,r);lo=Math.min(lo,i);hi=Math.max(hi,i)}
   spans.push(hi-lo+1);
 }
 for(let w=0;w<B;w++){
   const c=positions[w].length,e=c-k,D=B*c-N;
   require(e>=0&&D===B*e-U,"retained unmatched fibre");
   for(let r=k;r<c;r++)read(w,r);
   residual+=e;l1+=Math.abs(D);maxGap=Math.max(maxGap,Math.abs(D));checks++;
 }
 require(residual===U&&seen.every(v=>v===1),"lossless full partition");
 require(B*positions[low].length-N===-U,"optimality bottleneck");
 require(U<=maxGap&&maxGap<=(B-1)*U&&2*U<=l1&&l1<=2*(B-1)*U,"matching discrepancy equivalence");
 checks+=3;
 return {m,N,offset,k,unmatched:U,bottleneck:low,l1,maxGap,checks,spanMax:spans.length?Math.max(...spans):null,spanMedian:spans.length?spans.slice().sort((a,b)=>a-b)[Math.floor((spans.length-1)/2)]:null};
}
function periodic(m){
 const a=Array(10*m+1).fill(0),out=[];
 function db(t,p){if(t>m){if(m%p===0)out.push(...a.slice(1,p+1));return;}a[t]=a[t-p];db(t+1,p);for(let j=a[t-p]+1;j<10;j++){a[t]=j;db(t+1,t)}}
 db(1,1);return out.join("");
}
function audit(run){
 let checks=0,rows=[],controls=[];
 const require=(v,msg)=>{if(!v)throw Error(msg)};
 function assess(s,m,N){
   const root=matching(s,m,N);checks+=root.checks;
   const blocks=[];
   for(let width of [16,64,256,1024]){
     if(width>N)continue;
     let unmatched=0,packs=0;
     for(let i=0;i<N;i+=width){let z=matching(s,m,Math.min(width,N-i),i);checks+=z.checks;unmatched+=z.unmatched;packs+=z.k}
     require(unmatched===N-(10**m)*packs&&unmatched>=root.unmatched,"block matching lower bound");checks++;
     blocks.push({width,unmatched,packs,crossBlockRecovered:unmatched-root.unmatched});
   }
   return {...root,blocks};
 }
 const source=run((L,digits,moving)=>{
   require(digits===moving,"moving source");checks++;
   for(let m=1;m<=3;m++)rows.push({L,...assess(moving,m,L-m+1)});
 });
 const cycle=periodic(2).repeat(41);
 controls.push({kind:"periodic-order2",...assess(cycle,2,4000)},{kind:"periodic-order2",...assess(cycle,3,4000)},{kind:"zero",...assess("0".repeat(4002),1,4000)});
 require(controls[0].unmatched===0&&controls[1].unmatched===4000&&controls[2].unmatched===4000,"negative controls");checks++;
 // Same exact mass, different path: clustered vs interleaved words.
 // Matching coverage does not imply bounded time span.
 let a=assess("0123456789".repeat(100),1,1000),b=assess([...Array(10)].map((_,i)=>String(i).repeat(100)).join(""),1,1000);
 require(a.unmatched===0&&b.unmatched===0&&a.spanMax===10&&b.spanMax===901,"path counterexample");checks++;
 controls.push({kind:"interleaved",...a},{kind:"clustered",...b});
 return {schema:"paper9-ranked-source-matching-v1",checks,source:{cross:source.cross,carries:source.carries,windows:source.windows},rows,controls,normalityProved:false,kernelChecked:false};
}
if(typeof module!=="undefined" && module.exports)module.exports=audit;
if(typeof require!=="undefined" && require.main===module)console.log(JSON.stringify(audit(require('./check_paper9_decimal_source_carry.js'))));
