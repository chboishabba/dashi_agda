// Exact Cook prefix-bit source crossing lower bound, finite reference machine.
// Classical crossing-sequence argument; actual unary-variable syntax.
function kernel(){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")};
 const V=2,F=3,T=4,N=5,A=6,O=7;
 const variable=i=>[V,...Array(i).fill(1),0];
 function tree(bits,k){ck(bits.length===2**k);if(!k)return [bits[0]?T:F];
  // high address bit is outermost (large unary name used least often).
  let h=bits.length/2,v=variable(k-1);return [O,A,...v,...tree(bits.slice(h),k-1),A,N,...v,...tree(bits.slice(0,h),k-1)];
 }
 function source(x,y,k,g=2**k){
  ck(x.length===y.length&&x.length===2**k&&g>=1);
  let l=tree(x,k),r=tree(y,k),tokens=[A,...l,A,...Array(2*g).fill(N),T,N,...r];
  let bits=tokens.flatMap(t=>[t>>2&1,t>>1&1,t&1]);
  let start=3*(l.length+2),end=start+6*g;
  return {tokens,bits,start,end,cuts:Array.from({length:end-start-1},(_,i)=>start+i),k,g};
 }
 function evalSource(bits,x){
  let i=0,token=()=>{ck(i+2<bits.length);let t=4*bits[i]+2*bits[i+1]+bits[i+2];i+=3;return t};
  function expr(){let t=token();if(t===F||t===T)return t===T;if(t===V){let n=0,j;while((j=token())===1)n++;ck(j===0);return Boolean(x>>n&1)}
   if(t===N)return !expr();ck(t===A||t===O);let a=expr(),b=expr();return t===A?a&&b:a||b}
  let y=expr();ck(i===bits.length,"trailing");return y;
 }
 // Reference for the restricted source family only. This is a fixed
 // token-state scan; its lowering uses actual 3-bit cells and finite
 // intermediate control (phase, token prefix, token action, direction).
 // It never reads an address or input length as a machine operation.
 function run(S,cap=2000000){
  let tape=new Map(S.bits.map((b,i)=>[i,b])),h=0,t=0,q="L0",halt=null;
  const cuts=new Set(S.cuts),words=new Map(S.cuts.map(c=>[c,[]])),events=[],moves=new Map();
  function cell(){return tape.get(h)??2}
  function step(state,d,w=cell()){
   ck(t<cap,"cap");tape.set(h,w);let old=h;h+=d;t++;q=state;
   if(d){let c=Math.min(old,h);moves.set(c,(moves.get(c)??0)+1);if(cuts.has(c)){words.get(c).push([q,d]);events.push([t,c,q,d])}}
  }
  function tokenAction(s,z,marked){
   // token value z, blank=8; marked leaves are skipped.
   const move=(next,d,mark=false)=>({next,d,mark});
   const constant=z===F||z===T;
   if(s==="B")return move(z===8?"L0":"B",z===8?1:-1);
   if(s[0]==="L"){
    if(s==="L1"&&z===N)return {halt:false};
    if(constant&&!marked)return move("S"+Number(z===T)+"0",1,true);
    return move(z===N?"L1":"L0",1)
   }
   let b=Number(s[1]);
   if(s[0]==="S")return move(s[2]==="1"&&z===N?"P"+b:"S"+b+Number(z===N),1);
   if(s[0]==="P")return move(z===T?"R"+b:s,1);
   if(s[0]==="R"){
    if(z===8)throw Error("right missing leaf");
    if(constant&&!marked){if(b===1&&z===F)return {halt:true};return move("B",-1,true)}
    return move(s,1)
   }
   throw Error("state")
  }
  while(halt===null){
   let s=q,a=cell(),marked=a===3||a===4;ck([0,1,2,3,4].includes(a));
   let first=marked?a-3:a;
   step("read1:"+s+":"+first+":"+Number(marked),1);
   let b=cell();step("read2:"+s+":"+first+":"+b+":"+Number(marked),1);
   let c=cell();let z=first===2?8:4*first+2*b+c;
   ck(first===2?b===2&&c===2:[0,1].includes(b)&&[0,1].includes(c));
   let R=tokenAction(s,z,marked);
   if("halt" in R){halt=R.halt;step("halt:"+Number(halt),0);break}
   let label=R.next+":"+R.d+":"+Number(R.mark)+":"+first;
   step("back1:"+label,-1);step("back0:"+label,-1);
   step("move1:"+label,R.d,R.mark?first+3:cell());
   step("move2:"+label,R.d);step(R.next,R.d);
  }
  const readout=S.cuts.map(c=>({word:words.get(c),side:Number(h>c),verdict:halt}));
  ck(events.length===S.cuts.reduce((z,c)=>z+(moves.get(c)??0),0)&&events.length<=t);
  return {halt,t,h,readout,events,moves};
 }
 function population(k){let m=2**k;ck(m<=16);let out=[];for(let i=0;i<2**m;i++){let x=Array.from({length:m},(_,j)=>i>>j&1);if(x.reduce((a,b)=>a+b,0)===m/2)out.push(x)}return out}
 // Given complete actual runs of a finite-code decider, use equal crossing
 // words to propose a splice. Extra left/right times may be included for
 // externally clocked candidates; this test uses self-halting machines.
 function key(r){return JSON.stringify([r.word,r.side,r.verdict])}
 function findCollision(rows,j){let M=new Map();for(let i=0;i<rows.length;i++){let k=key(rows[i].readout[j]);if(M.has(k))return [M.get(k),i];M.set(k,i)}return null}
 // Actual arbitrary finite binary-input single-tape transition table, with
 // external finite clock. -1 reject, -2 accept; timeout returns false.
 // Time is charged on the side containing the head BEFORE the transition.
 function clocked(table,S,cap){
  let tape=new Map(S.bits.map((b,i)=>[i,b])),q=0,h=0,t=0,steps=[],words=new Map(S.cuts.map(c=>[c,[]])),left=new Map(S.cuts.map(c=>[c,0]));
  for(;t<cap&&q>=0;t++){
   let a=tape.get(h)??2,[v,w,d]=table[q][a];ck(Number.isInteger(v)&&v>=-2&&v<table.length&&[0,1,2].includes(w)&&[-1,0,1].includes(d));
   steps.push([q,h,a,v,w,d]);tape.set(h,w);let j=h+d,c=Math.min(h,j);
   for(let b of S.cuts)if(h<=b)left.set(b,left.get(b)+1);
   if(d&&words.has(c))words.get(c).push([v,d]);
   q=v;h=j;
  }
  return {t,h,q,steps,verdict:q===-2,readout:S.cuts.map(c=>({word:words.get(c),side:Number(h>c),verdict:q===-2,terminal:q<0?q:0,t,left:left.get(c)}))};
 }
 function clockKey(r){return JSON.stringify([r.word,r.side,r.verdict,r.terminal,r.t,r.left])}
 function failure(table,k,cap){
  const A=population(k),S=source(A[0],A[0],k),R=[];
  for(let i=0;i<A.length;i++){
   let z=clocked(table,source(A[i],A[i],k),cap);
   if(z.verdict)return {status:"FALSE_POSITIVE",i,run:z};
   R.push(z);
  }
  for(let j=0;j<S.cuts.length;j++){
   let M=new Map();for(let i=0;i<R.length;i++){
    let key=clockKey(R[i].readout[j]);
    if(M.has(key)){
     let a=M.get(key),c=S.cuts[j],X=source(A[a],A[i],k),z=clocked(table,X,cap);
     let w=A[a].findIndex((b,l)=>b&&!A[i][l]);ck(w>=0&&evalSource(X.bits,w)&&!z.verdict,"spliced false negative");
     // Verify BOTH original local histories, in order, in the new actual run.
     const side=(r,left)=>r.steps.filter(v=>(v[1]<=c)===left);
     ck(JSON.stringify(side(z,true))===JSON.stringify(side(R[a],true))&&JSON.stringify(side(z,false))===JSON.stringify(side(R[i],false)),"splice local history");
     ck(clockKey(z.readout[j])===key,"clocked boundary identity");
     return {status:"FALSE_NEGATIVE",a,i,j,c,w,run:z,localChecks:z.steps.length};
    }
    M.set(key,i);
   }
  }
  return {status:"UNKNOWN"};
 }
 return {source,tree,evalSource,run,population,key,findCollision,clocked,failure};
}
module.exports=kernel;
