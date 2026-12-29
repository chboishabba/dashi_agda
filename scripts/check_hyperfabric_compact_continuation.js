// Independent executable semantic referee for source-written Agda codec.
// Logical trit counts and prefix-read counts, not physical time or FRACTRAN steps.
function check(){
 const need=(b,m)=>{if(!b)throw Error(m)};
 const tags={one:0,minus:1,zero:2,plus:3,empty:4,nilWords:5,consWords:6,nilFrames:7,consFrame:8};
 function word(n){
  need(typeof n==="bigint"&&n>=0n,"nonnegative");
  if(!n)return [tags.empty];let out=[];
  while(n!==1n){let r=n%3n;if(r===2n)r=-1n;out.push(Number(r)+2);n=(n-r)/3n}
  out.push(tags.one);return out;
 }
 function prefix(q,rs){return [tags.consFrame,...word(q),...rs.flatMap(w=>[tags.consWords,...word(w)]),tags.nilWords]}
 function pack(ts){return ts.flatMap(t=>[Math.floor(t/3)-1,t%3-1])}
 function reader(tape){
  let pos=0;return {get pos(){return pos},take(){need(pos+1<tape.length,"truncated pair");const a=tape[pos++],b=tape[pos++];need([-1,0,1].includes(a)&&[-1,0,1].includes(b),"invalid trit");return 3*(a+1)+b+1}};
 }
 function readWord(r){
  let ds=[];for(;;){const x=r.take();if(x===tags.empty){need(ds.length===0,"noncanonical zero");return 0n}if(x===tags.one){let n=1n;for(let i=ds.length-1;i>=0;i--)n=3n*n+BigInt(ds[i]);return n}
   need(x===tags.minus||x===tags.zero||x===tags.plus,"word tag");ds.push(x-2)}
 }
 function pop(tape,n){const r=reader(tape);need(r.take()===tags.consFrame,"underflow/frame tag");const q=readWord(r),rs=[];for(let i=0;i<n;i++){need(r.take()===tags.consWords,"register arity");rs.push(readWord(r))}
  need(r.take()===tags.nilWords,"register terminator");return {q,rs,read:r.pos}}
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 let words=0,frames=0,reads=0,refused=0,priority=0;
 for(let i=0n;i<256n;i++){const w=pack(word(i)),r=reader(w);need(readWord(r)===i&&r.pos===w.length,"word");words++}
 const empty=pack([tags.nilFrames]);let tape=empty,stack=[];
 // Larger-than-machine callsite controls distinguish digit width from value.
 for(let i=0;i<512;i++){const q=(1n<<BigInt(i%128))+BigInt(i),rs=Array.from({length:8},(_,j)=>BigInt((i*17+j*37)%256)),p=pack(prefix(q,rs));stack.push({q,rs,p});tape=p.concat(tape)}
 const trits=tape.length;
 for(let i=511;i>=0;i--){const f=stack[i],p=pop(tape,8);need(p.q===f.q&&eq(p.rs,f.rs)&&p.read===f.p.length,"frame");need(eq(tape.slice(0,p.read),f.p),"prefix");reads+=p.read;tape=tape.slice(p.read);frames++}
 need(eq(tape,empty),"empty stack");
 function reject(f){try{f()}catch{refused++;return}throw Error("accepted bad")}
 reject(()=>pop(empty,8));const good=pack(prefix(7n,[1n,2n]));
 reject(()=>pop(good,1));reject(()=>pop(good,3));reject(()=>pop(good.slice(0,-1),2));reject(()=>pop([2,...good.slice(1)],2));
 reject(()=>pop(pack([tags.consFrame,tags.minus,tags.empty,tags.nilWords]),0));
 let rng=369;const next=()=>{rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0};
 // Original ordinal and endpoint equality; control-filtered order is stable.
 for(let k=0;k<2048;k++){const rules=Array.from({length:1+next()%30},()=>({pc:next()%5,need:next()%12,delta:next()%4,target:next()%5})),s={pc:next()%5,v:next()%16};
 const apply=r=>r.pc===s.pc&&s.v>=r.need?{pc:r.target,v:s.v-r.need+r.delta}:null;
 const scan=rs=>{for(const [i,r] of rs){const t=apply(r);if(t)return [i,t.pc,t.v]}return null};
 const entries=rules.map((r,i)=>[i,r]),a=scan(entries),b=scan(entries.filter(([,r])=>r.pc===s.pc));need(JSON.stringify(a)===JSON.stringify(b),"priority");priority++}
 return {words,frames,trits,prefix_trits_read:reads,refused,priority,scope:"independent JS semantic referee, not native execution or kernel proof"};
}
if(typeof module!=="undefined")module.exports={check};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(check()));
