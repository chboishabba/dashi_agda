// Section87 consumer-relative sparse Walsh hitting. Original input masks,
// local positive/negative channels, exact dyadic denominators. Zero pairs\n// retained at their producing DAG edge, not propagated as expanded path mass.
// Logical work estimate, not physical bit clock or universal sparsity guarantee.
function kernel(Work,Refusal){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 const width=a=>a.toString(2).length+1;
 const parity=(a,B)=>{let z=0;while(a){B.pay(1+width(a));a&=a-1n;z^=1}return z};
 function spectrum(A,root,N,B,maxSupport=Infinity){
  ck(maxSupport===Infinity||Number.isSafeInteger(maxSupport)&&maxSupport>=0);
  let memo=new Map([[0,{power:0,map:new Map(),errorNum:0n}],[1,{power:0,map:new Map([[0n,[1n,0n]]]),errorNum:0n}]]),trace=[];
  function go(id){
   B.pay();if(memo.has(id))return memo.get(id);
   let [i,l,r]=A[id];ck(i>=0&&i<N);
   let L=go(l),R=go(r),power=Math.max(L.power,R.power)+1,mask=1n<<BigInt(i),M=new Map();
   function add(k,p,n){B.pay(1+width(k)+width(p)+width(n));let a=M.get(k)??[0n,0n];M.set(k,[a[0]+p,a[1]+n])}
   for(let [Z,sgn] of [[L,false],[R,true]]){
    let sh=BigInt(power-1-Z.power);
    for(let [k,[p,n]] of Z.map){ck(!(k&mask));B.pay(1+width(k));if(p===n)continue;B.pay(1+Number(sh)+width(p)+width(n));p<<=sh;n<<=sh;add(k,p,n);add(k|mask,sgn?n:p,sgn?p:n)}
   }
   let zero=0,coefficients=[],active=[];
   for(let [k,[p,n]] of M){B.pay(1+width(k)+width(p)+width(n));coefficients.push([String(k),String(p),String(n)]);if(p===n)zero++;else active.push([k,p>n?p-n:n-p])}
   let el=L.errorNum<<BigInt(power-L.power),er=R.errorNum<<BigInt(power-R.power),tail=0n,omitted=[];
   B.pay(1+width(el)+width(er)+M.size);
   if(active.length>maxSupport){
    B.pay(1+active.length*Math.ceil(Math.log2(active.length+1))*(power+1));active.sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:a[0]<b[0]?-1:1);
    for(let [k,v] of active.slice(0,active.length-maxSupport)){B.pay(1+width(k)+width(v));tail+=v;omitted.push(String(k));M.delete(k)}
   }
   let errorNum=(el>er?el:er)+tail;
   trace.push({id,coordinate:i,left:l,right:r,power,support:M.size,zero,coefficients,omitted,tail:String(tail),error:String(errorNum)});
   let v={power,map:M,errorNum};memo.set(id,v);return v
  }
  try{let Z=go(root);return {status:Z.errorNum===0n?"EXACT":"APPROXIMATE",...Z,trace,zero:[...(Z.map)].filter(([k,[p,n]])=>p===n).length}}
  catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",trace};throw e}
 }
 // Given signed source spectrum and a declared anchor b, contract along
 // minority frequency fibres. Translation by b changes signs, not support.
 // Do not erase cancelled original terms: they remain in the caller's map.
 function hit(Z,N,anchor,B){
  let trace=[],original=[];
  try{
   for(let [k,[p,n]] of Z.map){
    ck(k>=0n&&k<(1n<<BigInt(N))&&p>=0n&&n>=0n);
    B.pay(1+width(k)+width(p)+width(n));
    let v=p-n;if(!v)continue;
    if(parity(k&anchor,B))v=-v;original.push([k,v])
   }
   const errorNum=Z.errorNum??0n;ck(errorNum>=0n);
   if(!original.length)return {status:errorNum===0n?"ZERO":"UNKNOWN",trace,support:0,errorNum};
   let S=original,stack=[],used=0n;
   while(S.length>1){
    let diff=S.reduce((a,[k])=>a|(k^S[0][0]),0n)&~used;ck(diff!==0n,"distinct frequencies");
    let bit=diff&-diff,A=[],C=[];for(let z of S){B.pay(1+width(z[0]));(z[0]&bit?C:A).push(z)}
    ck(A.length&&C.length);let child=A.length<=C.length?A:C;
    stack.push({S,bit,sign:child===C?1:0,retained:child.length});used|=bit;S=child;
   }
   let x=0n,v=S[0][1];
   const evalAt=(S,x)=>{let v=0n;for(let [k,c] of S){B.pay(1+width(k)+width(c));v+=parity(k&x,B)?-c:c}return v};
   for(let E of stack.reverse()){
    let a=evalAt(E.S,x),b=evalAt(E.S,x|E.bit);
    ck((E.sign?a-b:a+b)===2n*v,"BIDI projection");
    let choose=a===0n||b!==0n&&(b<0n?-b:b)>(a<0n?-a:a);
    if(choose){x|=E.bit;v=b}else v=a;
    ck(v!==0n);
    trace.push({coordinate:E.bit.toString(2).length-1,parent:E.S.length,retained:E.retained,sign:E.sign,zero:String(a),one:String(b),chosen:Number(choose),value:String(v)})
   }
   ck(evalAt(original,x)===v);
   let patch=[];for(let t=x;t;t&=t-1n){B.pay(1+width(t));let b=t&-t;patch.push([b.toString(2).length-1,anchor&b?-1:1])}
   ck(patch.length<=Math.floor(Math.log2(original.length)),"log sparsity");
   return {status:(v<0n?-v:v)>errorNum?"WITNESS":"UNKNOWN",word:anchor^x,patch,value:v,errorNum,support:original.length,trace,coefficient:S[0][1],power:Z.power};
  }catch(e){if(e instanceof Refusal)return {status:"UNKNOWN",trace};throw e}
 }
 return {spectrum,hit};
}
module.exports=kernel;
