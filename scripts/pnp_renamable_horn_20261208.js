'use strict';
// JMD/DASHI integration; classical renamable Horn and least-model closure.
// Exact bounded-arity Boolean tables; no uncharged oracle or native clock claim.
function primeClauses(vars, rows, B, reserve) {
  const k=vars.length, C=[];
  if(k>6 || new Set(vars).size!==k || rows.some(x=>!Number.isInteger(x)||x<0||x>=2**k)) throw Error('invalid Boolean table');
  const hits=(l,x)=>Boolean(x & (1<<(Math.abs(l)-1))) === (l>0);
  const valid=c=>{for(const x of rows){B.pay(1+c.length);if(!c.some(l=>hits(l,x)))return false}return true};
  for(let t=0;t<3**k;t++){
    B.pay(1+k);let q=t,c=[];
    for(let j=0;j<k;j++){let s=q%3;q=Math.floor(q/3);if(s)c.push(s===1?j+1:-j-1)}
    if(!valid(c))continue;
    if(c.some((_,i)=>valid(c.filter((_,j)=>i!==j))))continue;
    reserve(1+c.length);C.push(c.map(l=>Math.sign(l)*vars[Math.abs(l)-1]));
  }
  return C;
}
function hornAcquire(n, tables, M, B, reserve){
  const F=[]; reserve(n+1);B.pay(n+1);
  for(const {vars,rows} of tables){
    if(vars.some(v=>!Number.isSafeInteger(v)||v<1||v>n))throw Error('invalid variable');
    const C=primeClauses(vars,rows,B,reserve);
    for(const c of C){B.pay(1);F.push(c)}
  }
  // Orientation variables f_i: x_i = y_i xor f_i. For any pair of
  // literals, at least one must be made negative. This is exactly 2SAT.
  const O=[];
  for(const c of F)for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){
    B.pay(3);reserve(3);O.push([c[i],c[j]])
  }
  const orient=M.implicationChart(n,O,B);
  if(orient.bad)return {status:'UNKNOWN',reason:'not renamable Horn'};
  if(!orient.binary)throw Error('orientation not binary');
  const f=i=>Boolean(orient.x&(1n<<BigInt(i-1)));
  const H=F.map(c=>{B.pay(1+c.length);reserve(1+c.length);return c.map(l=>f(Math.abs(l))?-l:l)});
  const y=new Uint8Array(n+1),trace=[];reserve(n+1);
  for(;;){let changed=false;
    for(let j=0;j<H.length;j++){
      const c=H[j];B.pay(1+c.length);
      const pos=c.filter(l=>l>0);if(pos.length>1)throw Error('orientation replay');
      if(!c.every(l=>l>0||y[-l]))continue;
      if(!pos.length){reserve(1);return {status:'EMPTY',trace,conflict:j,orientation:orient.x.toString(),clauses:F.length}}
      if(!y[pos[0]]){y[pos[0]]=1;changed=true;reserve(2);trace.push([pos[0],j])}
    }
    if(!changed)break;
  }
  let x=0n;
  for(let i=1;i<=n;i++){B.pay(1);if(Boolean(y[i])!==f(i))x|=1n<<BigInt(i-1)}
  for(const {vars,rows} of tables){B.pay(1+vars.length+rows.length);let a=0;vars.forEach((v,i)=>{if(x&(1n<<BigInt(v-1)))a|=1<<i});if(!rows.includes(a))throw Error('Boolean table replay')}
  return {status:'WITNESS',x,trace,orientation:orient.x.toString(),clauses:F.length};
}
module.exports={primeClauses,hornAcquire};
