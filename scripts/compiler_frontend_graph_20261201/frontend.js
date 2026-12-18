// Clang LLVM and normalized Blaze MIR projection; restricted pure u8 graph. Classical compiler prior art; JMD/SFM direction; DASHI integration. Blaze source syntax/step blobs 7e03fc25f8f365f928e8d2d3371f0650e6f8e951 / 5aae08a2dc098a39b6dbe8b4687ac38d0f5e0932. #1559 wire framing donor dcdc9fa64c7ab0c21de60554884c8bf6b14bb727.
function frontend(){
 const require=(b,m)=>{if(!b)throw Error(m)};
 function graph(arity){
  const cells=Array.from({length:arity},(_,i)=>({kind:"input",a:i,b:0})),origins=cells.map((_,i)=>`arg:${i}`),constants=new Map();
  function atom(n,origin){require(Number.isInteger(n)&&n>=-128&&n<=255,"u8 literal");n=(n+256)%256;if(!constants.has(n)){constants.set(n,cells.length);cells.push({kind:"constant",a:n,b:0});origins.push(origin)}return constants.get(n)}
  function add(a,b,origin){let i=cells.length;cells.push({kind:"add",a,b});origins.push(origin);return i}
  function finish(root){require(root>=0&&root<cells.length,"return");return {arity,cells,root,origins}}
  return {atom,add,finish};
 }
 function llvm(text,name){
  require(/^[A-Za-z_][A-Za-z0-9_]*$/.test(name),"function name");
  const lines=text.split(/\r?\n/),heads=lines.map((x,i)=>[x,i]).filter(([x])=>x.startsWith("define ")&&x.includes("@"+name+"("));
  require(heads.length===1,"function definition");let [head,start]=heads[0];
  let sig=head.match(new RegExp("^define (?:dso_local |noundef |zeroext )*i8 @"+name+"\\(([^()]*)\\)(?: local_unnamed_addr)?(?: #\\d+)? \\{$"));
  require(sig,"unsupported signature");let args=sig[1].trim()?sig[1].split(",").map(x=>x.trim()):[];
  let g=graph(args.length),env=new Map();
  args.forEach((x,i)=>{let m=x.match(/^i8 (?:noundef |zeroext |returned )*(%[A-Za-z0-9_.-]+)$/);require(m&&!env.has(m[1]),"argument");env.set(m[1],i)});
  function operand(x,origin){if(/^%/.test(x)){require(env.has(x),"undefined SSA value");return env.get(x)}require(/^-?\d+$/.test(x),"operand");return g.atom(Number(x),origin)}
  let result=null,label=false,closed=false;
  for(let i=start+1;i<lines.length;i++){let s=lines[i].split(";")[0].trim();if(!s)continue;
   if(s==="}"){closed=true;break}require(result===null,"after return");
   if(/^[A-Za-z0-9_.-]+:$/.test(s)){require(!label&&i===start+1,"multiple blocks");label=true;continue}
   const o=`llvm:${name}:${i+1}`;
   let m=s.match(/^(%[A-Za-z0-9_.-]+) = add i8 (%[A-Za-z0-9_.-]+|-?\d+), (%[A-Za-z0-9_.-]+|-?\d+)$/);
   if(m){require(!env.has(m[1]),"duplicate SSA");env.set(m[1],g.add(operand(m[2],o),operand(m[3],o),o));continue}
   m=s.match(/^(%[A-Za-z0-9_.-]+) = shl i8 (%[A-Za-z0-9_.-]+|-?\d+), 1$/);
   if(m){require(!env.has(m[1]),"duplicate SSA");let x=operand(m[2],o);env.set(m[1],g.add(x,x,o));continue}
   m=s.match(/^ret i8 (%[A-Za-z0-9_.-]+|-?\d+)$/);
   if(m){result=operand(m[1],o);continue}
   throw Error("unsupported LLVM: "+s);
  }
  require(closed&&result!==null,"missing return");return g.finish(result);
 }
 // Explicit normalized AST projection of Blaze.Mir.Body, not a claim to
 // parse Lean source or invoke Blaze. Only whole-local copies and u8
 // wrapping binary add, use, nop/storage markers, and ret are admitted.
 function blaze(body){
  require(body&&Array.isArray(body.locals)&&body.locals.length>0&&body.locals.every(x=>x==="u8"),"local type");
  require(Number.isInteger(body.args)&&body.args>=0&&body.args<body.locals.length,"arity");
  require(Array.isArray(body.blocks)&&body.blocks.length===1,"single block");
  let g=graph(body.args),env=Array(body.locals.length).fill(undefined);
  for(let i=0;i<body.args;i++)env[i+1]=i;
  function place(p){require(p&&Number.isInteger(p.base)&&p.base>=0&&p.base<env.length&&Array.isArray(p.proj)&&p.proj.length===0,"place");return p.base}
  function operand(o,origin){require(o&&typeof o==="object","operand");if(o.tag==="copy"){let i=place(o.place);require(env[i]!==undefined,"uninitialized local");return env[i]}
   require(o.tag==="const"&&o.type==="u8"&&Number.isInteger(o.value)&&o.value>=0&&o.value<=255,"unsupported operand");return g.atom(o.value,origin)}
  let block=body.blocks[0];require(Array.isArray(block.stmts)&&block.terminator?.tag==="ret","terminator");
  block.stmts.forEach((s,i)=>{let o=`blaze:${body.name||"body"}:0:${i}`;
   if(s.tag==="nop")return;
   if(s.tag==="storageLive"||s.tag==="storageDead"){require(Number.isInteger(s.local)&&s.local>=0&&s.local<env.length,"storage local");return}
   require(s.tag==="assign","statement");let d=place(s.place),v=s.rv;require(v&&typeof v==="object","rvalue");
   if(v.tag==="use")env[d]=operand(v.operand,o);
   else {require(v.tag==="binary"&&v.op==="add","unsupported rvalue");env[d]=g.add(operand(v.left,o),operand(v.right,o),o)}
  });require(env[0]!==undefined,"return uninitialized");return g.finish(env[0]);
 }
 function evaluate(g,inputs){require(inputs.length===g.arity&&inputs.every(x=>Number.isInteger(x)&&x>=0&&x<=255),"input");
  let values=[],wraps=[];g.cells.forEach(c=>{let n=c.kind==="input"?inputs[c.a]:c.kind==="constant"?c.a:values[c.a]+values[c.b];values.push(n%256);wraps.push(n>=256?1:0)});return {value:values[g.root],values,wraps}}
 // #1559 signed prefix + support/sign packing, distinct compiler schema.
 function wire(g){let t=[1,1];function nat(n){require(Number.isSafeInteger(n)&&n>=0,"natural");let d=[];while(n){let r=n%3;if(r===2)r=-1;d.push(r);n=(n-r)/3}t.push(...d.map(()=>1),0,...d)}
  nat(g.arity);nat(g.cells.length);nat(g.root);
  g.cells.forEach((c,i)=>{if(c.kind==="input"){t.push(-1);nat(c.a)}else if(c.kind==="constant"){t.push(0);nat(c.a)}else {require(c.kind==="add"&&c.a<i&&c.b<i,"reference");t.push(1);nat(i-1-c.a);nat(i-1-c.b)}});
  require(t.length<=1000000,"wire budget");let bits=[];for(const x of t){bits.push(x===0?0:1);if(x)bits.push(x<0?1:0)}
  let n=bits.length,out=new Uint8Array(4+Math.ceil(n/8));for(let j=0;j<4;j++)out[j]=(n>>>(24-8*j))&255;bits.forEach((b,i)=>out[4+(i>>3)]|=b<<(7-i%8));return out;
 }
 return {llvm,blaze,evaluate,wire};
}
module.exports=frontend();
if(require.main===module){const fs=require("fs"),a=module.exports;const [kind,file,name,out]=process.argv.slice(2);if(!out||!["llvm","blaze"].includes(kind))throw Error("usage: node frontend.js llvm|blaze input function-or-unused output");const text=fs.readFileSync(file,"utf8");const g=kind==="llvm"?a.llvm(text,name):a.blaze(JSON.parse(text));fs.writeFileSync(out,a.wire(g));fs.writeFileSync(out+".json",JSON.stringify({source:file,kind,name,...g},null,2)+"\n");}
