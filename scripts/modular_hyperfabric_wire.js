#!/usr/bin/env node
"use strict";
// Synthetic graph wire and exact cache reference; not a cryptanalytic solver.
function codec() {
  const fail = (s)=>{throw new Error(s)};
  const need=(b,s)=>{if(!b)fail(s)};
  const defaults={maxTrits:1000000,maxCells:100000,maxDigits:32};
  const limit=(l)=>({...defaults,...l});
  function digits(n){
    need(typeof n==="bigint"&&n>=0n,"nonnegative integer");
    const out=[];while(n){let r=n%3n;if(r===2n)r=-1n;out.push(Number(r));n=(n-r)/3n;}return out;
  }
  function putNat(out,n){const d=digits(n);for(let i=0;i<d.length;i++)out.push(1);out.push(0);for(const t of d)out.push(t);}
  function getNat(s){
    let k=0;
    while(s.p<s.a.length&&s.a[s.p]===1){s.p++;need(++k<=s.l.maxDigits,"digit limit");}
    need(s.p<s.a.length&&s.a[s.p++]===0,"length delimiter");
    need(s.p+k<=s.a.length,"truncated digits");
    if(k)need(s.a[s.p+k-1]===1,"noncanonical number");
    let n=0n;for(let i=k-1;i>=0;i--)n=3n*n+BigInt(s.a[s.p+i]);
    s.p+=k;need(n>=0n,"negative");return n;
  }
  const leafWords=new Map([[-2,[-1,1]],[-1,[-1,0]],[0,[0,0]],[1,[1,0]],[2,[1,1]]]);
  // pair is (low digit, high digit); -2 is (1,-1), +2 is (-1,1).
  leafWords.set(-2,[1,-1]);leafWords.set(2,[-1,1]);
  function encode(g,ctx,l={}){
    l=limit(l);need(Array.isArray(g)&&g.length<=l.maxCells,"cell limit");
    const out=[1,0]; for(const x of [ctx.source,ctx.law,ctx.consumer,BigInt(g.length)]){need(digits(x).length<=l.maxDigits,"digit limit");putNat(out,x);}
    for(let i=0;i<g.length;i++){
      const c=g[i];
      if(Object.hasOwn(c,"a")){need(leafWords.has(c.a),"leaf");out.push(-1,...leafWords.get(c.a));}
      else{out.push(1);for(const r of [c.l,c.r]){need(Number.isSafeInteger(r)&&r>=0&&r<i,"reference");const n=BigInt(i-1-r);need(digits(n).length<=l.maxDigits,"digit limit");putNat(out,n);}}
      need(out.length<=l.maxTrits,"trit limit");
    }
    need(out.length<=l.maxTrits,"trit limit");return out;
  }
  function decode(a,l={}){
    l=limit(l);need(Array.isArray(a)&&a.length<=l.maxTrits,"trit limit");
    need(a.every(t=>t===-1||t===0||t===1),"not trits");
    need(a[0]===1&&a[1]===0,"wire schema");
    const s={a,p:2,l};const ctx={source:getNat(s),law:getNat(s),consumer:getNat(s)};
    const count=getNat(s);need(count<=BigInt(l.maxCells)&&count<=BigInt(a.length),"cell limit");
    const g=[];
    for(let i=0;i<Number(count);i++){
      const tag=a[s.p++];
      if(tag===-1){
        need(s.p+2<=a.length,"truncated leaf");const u=a[s.p++],v=a[s.p++];
        const x=u+3*v;need(leafWords.has(x)&&leafWords.get(x)[0]===u&&leafWords.get(x)[1]===v,"leaf canonical");
        g.push({a:x});
      }else if(tag===1){
        const r=[];for(let j=0;j<2;j++){const d=getNat(s);need(d<BigInt(i),"reference");r.push(i-1-Number(d));}
        g.push({l:r[0],r:r[1]});
      }else fail("tag");
    }
    need(s.p===a.length,"trailing trits");return {g,ctx};
  }
  // Existing support/sign chart: zero -> 0; positive -> 10; negative -> 11.
  // Physical frame: 32-bit big endian meaningful bit length, zero padding.
  function pack(a,l={}){
    l=limit(l);need(a.length<=l.maxTrits,"trit limit");
    let bits=0;for(const t of a){need(t===-1||t===0||t===1,"not trits");bits+=t===0?1:2;}
    need(bits<=0xffffffff,"bit length");
    const out=new Uint8Array(4+Math.ceil(bits/8));
    new DataView(out.buffer).setUint32(0,bits,false);
    let p=0;const put=b=>{if(b)out[4+(p>>3)]|=1<<(7-(p&7));p++;};
    for(const t of a){put(t!==0);if(t!==0)put(t<0);}
    return out;
  }
  function unpack(bytes,l={}){
    l=limit(l);need(bytes instanceof Uint8Array&&bytes.length>=4,"frame");
    const n=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength).getUint32(0,false);
    need(n<=2*l.maxTrits&&bytes.length===4+Math.ceil(n/8),"frame length");
    const at=p=>(bytes[4+Math.floor(p/8)]>>(7-(p%8)))&1;
    for(let p=n;p<8*Math.ceil(n/8);p++)need(at(p)===0,"padding");
    const a=[];for(let p=0;p<n;){let x=at(p++);if(x){need(p<n,"truncated sign");x=at(p++)?-1:1;}a.push(x);need(a.length<=l.maxTrits,"trit limit");}
    return a;
  }
  const centered=x=>((x+2n)%5n+5n)%5n-2n;
  function evalTable(g){
    const t=[];let reads=0,updates=0,addWidth=0;
    const width=n=>{if(n<0n)n=-n;return n===0n?1:n.toString(2).length;};
    const add=(a,b)=>{addWidth+=Math.max(width(a),width(b));return a+b;};
    for(const c of g){
      if(Object.hasOwn(c,"a")){const x=BigInt(c.a);t.push(Object.freeze({r:x,m:x,w:0n,l:1n,n:1n,e:x*x}));}
      else{
        const a=t[c.l],b=t[c.r];reads+=2;
        const sum=add(a.r,b.r),r=centered(sum);
        t.push(Object.freeze({r,m:add(a.m,b.m),w:add(add(a.w,b.w),(sum-r)/5n),l:add(a.l,b.l),n:add(1n,add(a.n,b.n)),e:add(a.e,b.e)}));
      }updates++;
    }
    return {table:Object.freeze(t),updates,reads,addWidth};
  }
  // One declared evaluator per cache instance; no caller-supplied relabel.
  // Exact bytes compared on reuse, not hash equality. Cache stores table only
  // for one admitted graph/context, no unbounded attacker-controlled map.
  function admission(expected,l={}){
    const fixed={...expected};let last=null;
    return function(bytes,root){
      const a=unpack(bytes,l),{g,ctx}=decode(a,l);
      need(ctx.source===fixed.source&&ctx.law===fixed.law&&ctx.consumer===fixed.consumer,"context mismatch");
      need(Number.isSafeInteger(root)&&root>=0&&root<g.length,"root");
      let comparisons=0,hit=!!last&&last.bytes.length===bytes.length;
      if(hit)for(let i=0;i<bytes.length;i++){comparisons++;if(bytes[i]!==last.bytes[i]){hit=false;break;}}
      let cost={updates:0,reads:0,addWidth:0};
      if(!hit){const e=evalTable(g);last={bytes:bytes.slice(),table:e.table};cost={updates:e.updates,reads:e.reads,addWidth:e.addWidth};}
      return {value:last.table[root],hit,cost:{...cost,comparisons,wireBytes:bytes.length,wireTrits:a.length,rootReads:1}};
    };
  }
  return {digits,encode,decode,pack,unpack,evalTable,admission};
}
function regression(C){
  let checks=0;const ck=x=>{if(!x)throw Error("regression failed "+checks);checks++};
  const reject=f=>{let bad=false;try{f()}catch(e){bad=true}ck(bad)};
  const ctx={source:1n,law:2n,consumer:3n};let seed=91231;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(let k=0;k<400;k++){
    const g=[{a:rand(5)-2}];for(let i=1;i<32;i++)g.push(rand(3)===0?{a:rand(5)-2}:{l:rand(i),r:rand(i)});
    const a=C.encode(g,ctx),p=C.pack(a),r=C.decode(C.unpack(p));
    ck(eq(r.g,g));ck(r.ctx.source===1n&&r.ctx.law===2n&&r.ctx.consumer===3n);
    ck(eq(C.encode(r.g,r.ctx),a));ck(eq(Array.from(C.pack(C.unpack(p))),Array.from(p)));
    ck(p.length===4+Math.ceil(a.reduce((s,t)=>s+(t===0?1:2),0)/8));
    const admit=C.admission(ctx),x=admit(p,31),y=admit(p,0);
    ck(!x.hit&&x.cost.updates===32&&x.cost.reads===2*g.filter(c=>!("a"in c)).length);
    ck(y.hit&&y.cost.updates===0&&y.cost.comparisons===p.length);
    ck(x.value.m===x.value.r+5n*x.value.w);ck(y.value.m===BigInt(g[0].a));
    reject(()=>C.decode(a.slice(0,-1)));reject(()=>C.decode([...a,0]));
    reject(()=>C.unpack(p.slice(0,-1)));reject(()=>admit(p,32));
  }
  const g=[{a:2}];for(let i=1;i<=256;i++)g.push({l:i-1,r:i-1});
  const a=C.encode(g,ctx),p=C.pack(a),admit=C.admission(ctx),x=admit(p,256),y=admit(p,256);
  ck(x.value.l===1n<<256n);ck(x.value.e===4n*(1n<<256n));ck(x.cost.updates===257&&x.cost.reads===512);ck(y.hit&&y.cost.updates===0);
  reject(()=>admit(C.pack(C.encode(g,{...ctx,consumer:4n})),256));
  reject(()=>admit(C.pack(C.encode(g,{...ctx,law:4n})),256));
  reject(()=>admit(C.pack(C.encode(g,{...ctx,source:4n})),256));
  reject(()=>C.decode(a,{maxCells:10}));reject(()=>C.unpack(p,{maxTrits:10}));
  reject(()=>C.encode([{l:0,r:0}],ctx));
  // Zero-length frame with extra byte; nonzero padding; sign without payload.
  reject(()=>C.unpack(new Uint8Array([0,0,0,0,0])));
  reject(()=>C.unpack(new Uint8Array([0,0,0,1,1])));
  reject(()=>C.unpack(new Uint8Array([0,0,0,1,128])));
  // Header and count are valid; first cell fork references an absent node.
  const head=C.encode([],ctx);head.splice(head.length-1,1,1,0,1,1,0,0);
  reject(()=>C.decode(head));
  // Same shape and context, changed coefficient must miss.
  const p2=C.pack(C.encode([{a:-2},...g.slice(1)],ctx));
  const z=admit(p2,256);ck(!z.hit&&z.value.m===-x.value.m);
  return {checks,trits:a.length,bytes:p.length,updates:x.cost.updates,reads:x.cost.reads,addWidth:x.cost.addWidth,cacheComparisons:y.cost.comparisons};
}
const C=codec();
if(require.main===module) console.log(JSON.stringify(regression(C)));
module.exports=C;
