// Johl Brown / DASHI; compose existing physical Cook encoder with pinned CSLib word ABI, not a new tape simulator.
// Materialize only admitted words. Host-side ABI conversion is separately
// metered, not treated as one physical transition.
function wordToCookFrame(A,W,cap){
 if(!Number.isSafeInteger(cap)||cap<0||!Array.isArray(W))return {status:"REJECTED"};
 if(W.length>cap)return {status:"UNKNOWN",reason:"word-cap"};
 let d=A.dec(W);if(!d)return {status:"REJECTED"};
 let cells=2;
 for(let c of d.F){if(++cells>cap)return {status:"UNKNOWN",reason:"frame-cap"};for(let l of c){let k=Math.abs(l)+1;if(k>cap-cells)return {status:"UNKNOWN",reason:"frame-cap"};cells+=k}}
 if(cells>cap)return {status:"UNKNOWN",reason:"frame-cap"};
 let src=["B"];for(let c of d.F){src.push("C");for(let l of c){src.push(l>0?"+":"-");for(let j=1;j<Math.abs(l);j++)src.push("u");src.push("v")}}src.push("E");
 return {status:"FRAME",n:d.n,F:d.F,src,wordReads:W.length,frameCells:cells};
}

function physicalABI(A,P,K){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 let checks=0,bits=0,transitions=0,points=0,malformed=0,maxSteps=0;
 let seed=96369,rnd=n=>Math.floor(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/2**32)*n);
 function frame(W,cap){let d=wordToCookFrame(A,W,cap);return d.status==="FRAME"?d:null;}
 function run(W){
  let d=frame(W,100000);ck(d!==null,"admitted frame");
  let p=P.cookCNFLocal(),S=new Map(d.src.map((x,i)=>[i,x])),h=0,q=p.entry,t=0;
  let expected=P.originalCookFoldBits(d.F);
  let limit=12*(d.src.length+expected.length+1)**2;
  while(q!=="done"&&q!=="reject"){ck(h>=0&&t<limit,"physical source encoder bound");let z=p.delta(q,S.get(h)??"_");ck(z,"existing emitted row");q=z[0];S.set(h,z[1]);h+=z[2];t++}
  ck(q==="done"&&d.src.every((v,i)=>S.get(i)===v),"source retained");
  ck(expected.every((b,i)=>S.get(d.src.length+i)===String(b))&&S.get(d.src.length+expected.length)==="Z","exact Cook word");
  // Independently interpret actual emitted three-bit token stream, including empty formula/clause.
  let j=0,tokens=[];for(let i=0;i<expected.length;i+=3)tokens.push(4*Number(S.get(d.src.length+i))+2*Number(S.get(d.src.length+i+1))+Number(S.get(d.src.length+i+2)));
  function parse(x){let k=tokens[j++];if(k===2){let i=0;while(tokens[j]===1){j++;i++}ck(tokens[j++]===0&&i<d.n,"original index");return Boolean(x&(1n<<BigInt(i)))}if(k===3)return false;if(k===4)return true;if(k===5)return !parse(x);if(k===6||k===7){let l=parse(x),r=parse(x);return k===6?l&&r:l||r}throw Error("token");}
  for(let x=0n;x<1n<<BigInt(d.n);x++){j=0;ck(parse(x)===K.valid(d.F,x)&&j===tokens.length,"physical original semantics");points++}
  checks++;bits+=expected.length;transitions+=t;maxSteps=Math.max(maxSteps,t)
 }
 for(let n=0;n<=5;n++)for(let i=0;i<32;i++)run(A.enc(n,Array.from({length:rnd(6)},()=>Array.from({length:n?rnd(5):0},()=> (rnd(2)?1:-1)*(rnd(n)+1)))));
 for(let W of [[],[1,1],[1,1,2],[1,-1],[1,1,0.5]]){ck(frame(W,1000)===null,"malformed");malformed++}
 ck(frame(A.enc(4,[[4]]),1)===null,"materialization cap");
 ck(wordToCookFrame(A,[1,1,2],100).status==="REJECTED","invalid literal");
 ck(wordToCookFrame(A,A.enc(100,[[100]]),10).reason==="frame-cap","unary expansion charged");
 ck(wordToCookFrame(A,A.enc(0,[]),0).reason==="word-cap","word reads charged");
 return {checks,bits,transitions,points,maxSteps,malformed,status:"PASS"};
}
if(typeof module!=="undefined"){module.exports=physicalABI;module.exports.wordToCookFrame=wordToCookFrame;if(require.main===module)console.log(JSON.stringify(physicalABI(require('./check_pnp_cslib_wordram_abi_20261207.js'),require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_mixed_source_certificate_20261129.js')),null,2));}
