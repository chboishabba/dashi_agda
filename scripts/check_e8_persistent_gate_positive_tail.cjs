// Johl Brown / DASHI, ChatGPT-assisted; independent algorithm audit, not native execution.
function auditPersistent(){
 const dv=new DataView(new ArrayBuffer(8)),bits=x=>{dv.setFloat64(0,x);return dv.getBigUint64(0)},val=x=>{dv.setBigUint64(0,x);return dv.getFloat64(0)},finite=x=>{if(!Number.isFinite(x))throw Error("nonfinite");return x},up=x=>{finite(x);if(x===0)return Number.MIN_VALUE;return finite(val(bits(x)+(x>0?1n:-1n)))},down=x=>-up(-x),au=(a,b)=>a===0&&b===0?0:up(a+b),mu=(a,b)=>a===0||b===0?0:up(a*b);
 const ok=(b,m)=>{if(!b)throw Error(m)};
 function sqrtUpper(x){if(x===0)return 0;if(x<2**-1022)return up(sqrtUpper(x*2**54)/2**27);let y=up(Math.sqrt(x));for(let i=0;i<4;i++){if(down(y*y)>=x)return y;y=up(y)}throw Error("sqrt refusal")}
 function dyadic(x){let b=bits(x),e=Number((b>>52n)&2047n),m=b&((1n<<52n)-1n);if(e)m|=1n<<52n;let z=m<<BigInt(e?e-1:0);return b>>63n?-z:z}
 const packet=(x,p)=>x.filter((_,i)=>Math.floor((i%8)/2)===p),energy=x=>x.reduce((s,v)=>au(s,mu(Math.abs(v),Math.abs(v))),0);
 let seed=369;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 let decisions=0,pass=0,refuse=0,zeroReads=0,partial=0,nonprefix=0,opened=0,subnormal=0;
 for(let s=0;s<200;s++){
   const n=8*(1+s%8),x=Array.from({length:n},(_,i)=>s%7===0?Number.MIN_VALUE*(rnd()%9):((rnd()%129)-64)*2**((rnd()%61)-30)),w=Array.from({length:n},(_,i)=>s%5===0&&Math.floor((i%8)/2)!==s%4?0:((rnd()%129)-64)*2**((rnd()%31)-15));
   const exact=x.reduce((a,v,i)=>a+dyadic(v)*dyadic(w[i]),0n);
   const sectors=Array.from({length:4},(_,p)=>{const a=packet(x,p),b=packet(w,p),ex=energy(a),ew=energy(b);return{ex,ew,bound:mu(sqrtUpper(ex),sqrtUpper(ew))}});
   for(const tol of [0,1e-12,1e-3,1,1e8,1e30]){
      decisions++;let lo=0,hi=0,score=0,seen=[],error=0,tail=0;
      for(;;){
        tail=sectors.reduce((a,z,i)=>seen.includes(i)?a:au(a,z.bound),0);
        const rounding=lo===hi&&hi===score?0:up(Math.max(hi-score,score-lo,0));error=au(rounding,tail);
        if(error<=tol){pass++;if(!seen.length)zeroReads++;if(seen.length>0&&seen.length<4)partial++;if(seen.length&&seen[0]!==0)nonprefix++;if(s%7===0)subnormal++;
          let d=(dyadic(score)<<1074n)-exact;if(d<0n)d=-d;
          ok(d<=(dyadic(error)<<1074n),"certified score");
          let remainder=x.reduce((a,v,i)=>seen.includes(Math.floor((i%8)/2))?a:a+dyadic(v)*dyadic(w[i]),0n);if(remainder<0n)remainder=-remainder;
          ok(remainder<=(dyadic(tail)<<1074n),"certified tail");break
        }
        if(tail===0||seen.length===4){refuse++;break}
        let p=[0,1,2,3].filter(i=>!seen.includes(i)).sort((a,b)=>sectors[b].bound-sectors[a].bound||a-b)[0];
        seen.push(p);opened++;const a=packet(x,p),b=packet(w,p);
        for(let i=0;i<a.length;i++){if(a[i]===0||b[i]===0)continue;let m=finite(a[i]*b[i]);lo=down(lo+down(m));hi=up(hi+up(m));score=finite(score+m)}
      }
   }
 }
 return{decisions,pass,refuse,zeroReads,partial,nonprefix,opened,subnormal,scope:"independent arithmetic and opening-policy replay, not SHA-256, native IPC or Rust execution"};
}
function auditPositive(){
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b){let r=a%b;a=b;b=r}return a<0n?-a:a},q=(n,d=1n)=>{if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]},add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),abs=a=>[a[0]<0n?-a[0]:a[0],a[1]],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],zero=q(0n),one=q(1n),two=q(2n),ok=(x,m)=>{if(!x)throw Error(m)};
 function plus(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||zero,b[i]||zero))}
 function product(a,b){let x=Array.from({length:a.length+b.length-1},()=>zero);for(let i=0;i<a.length;i++)if(a[i][0])for(let j=0;j<b.length;j++)if(b[j][0])x[i+j]=add(x[i+j],mul(a[i],b[j]));return x}
 function evalComplex(a,t){let re=zero,im=zero,p=one;for(let j=0;j<a.length;j++){let v=mul(a[j],p);if(j%4===0)re=add(re,v);if(j%4===1)im=add(im,v);if(j%4===2)re=sub(re,v);if(j%4===3)im=sub(im,v);p=mul(p,t)}return[re,im]}
 let coefficients=0,low=0,tailChecks=0;
 for(let n=1;n<=12;n++){
    let g=Array.from({length:2*n},(_,i)=>i%2?q(2n,BigInt(i)):zero),p=[one],diag=[zero],fact=1n;
    for(let m=0;m<n;m++){if(m)fact*=BigInt(m);diag=plus(diag,p.map(a=>mul(a,q(1n,fact))));p=product(p,g)}
    for(let j=0;j<diag.length;j++){ok(le(zero,diag[j])&&le(diag[j],j===0?one:two),"positive bound");coefficients++;if(j<n){ok(eq(diag[j],j===0?one:two),"low coefficient");low++}}
    for(const d of [5n,239n]){const t=q(1n,d),S=Array.from({length:n},(_,j)=>j===0?one:two),v=evalComplex(diag,t),w=evalComplex(S,t),err=add(abs(sub(v[0],w[0])),abs(sub(v[1],w[1]))),bound=q(2n,d**BigInt(n-1)*(d-1n));ok(le(err,bound),"geometric comparison");tailChecks++}
 }
 return{coefficients,low,tailChecks,scope:"exact rational positive diagonal composition, cutoffs 1–12; not native Bishop proof acceptance"};
}
console.log(JSON.stringify({persistent:auditPersistent(),positive:auditPositive()},null,2));
