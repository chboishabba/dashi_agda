'use strict';
// Johl Brown / DASHI, agent-assisted. Fixed one-tape counter instruction
// compilation and literal original standard selector decoder. Actual donor
// compileSamples.decode at f1c8e9e2. No host lookup in physical run.
function compiler(program,regs,io){
 // One-sided tape: H, fixed register headers + U* .*, I + input,
 // O + output, Z. Insertion shifts a suffix using one carried symbol.
 // Every instruction starts and ends at H; registers are unary.
 const H="H",U="U",sp=".",I="I",O="O",Z="Z",mark="M",tags=[...new Set(["_",H,U,sp,I,O,Z,...regs.map(r=>"R/"+r),...io,...io.map(x=>mark+x)])];
 const go=(q,s,d=0)=>[q,s,d],bad=s=>go("FAULT",s);
 function local(q,s){
  const [kind,ii,p,extra]=q.split("/"),i=Number(ii),op=program[i];
  const jump=j=>go("home/"+j,s,-1);
  if(kind==="home")return s===H?go("exec/"+i,s):go(q,s,-1);
  if(kind==="exec"){
   if(s!==H)return bad(s);
   if(op[0]==="halt")return go(op[1],s);
   if(op[0]==="jmp")return go("exec/"+op[1],s);
   return go("seek/"+i,s,1)
  }
  if(kind==="seek"){
   let target=op[0]==="read"?I:op[0]==="emit"?O:"R/"+op[1];
   return s===target?go("body/"+i,s,1):s===Z||s==="_"?bad(s):go(q,s,1)
  }
  if(kind==="body"){
   if(op[0]==="inc"){
    if(s===U)return go(q,s,1);
    if(s===sp)return go("home/"+op[2],U,-1);
    return go("carry/"+i+"/"+tags.indexOf(s),U,1)
   }
   if(op[0]==="dec"){
    if(s===U)return go("nonzero/"+i,s,1);
    return jump(op[2])
   }
   if(op[0]==="read"){
    if(s.startsWith(mark)&&io.includes(s.slice(1)))return go(q,s,1);
    if(s===O)return jump(op[1].EOF);
    if(!io.includes(s)||op[1][s]===undefined)return bad(s);
    return go("home/"+op[1][s],mark+s,-1)
   }
   if(op[0]==="emit")return s===Z?go("newZ/"+i,op[1],1):go(q,s,1);
  }
  if(kind==="nonzero")return s===U?go(q,s,1):go("erase/"+i,s,-1);
  if(kind==="erase")return s===U?go("home/"+op[3],sp,-1):bad(s);
  if(kind==="carry"){const c=tags[Number(p)];return c===Z?(s==="_"?go("home/"+op[2],Z,-1):bad(s)):go("carry/"+i+"/"+tags.indexOf(s),c,1)}
  if(kind==="newZ")return s==="_"?go("home/"+op[2],Z,-1):bad(s);
  return bad(s)
 }
 const states=["exec/0"],seen=new Set(states),rules=new Map(),term=new Set(["FAULT","DONE","REJECT"]);
 for(let i=0;i<states.length;i++)for(const s of tags){let z=local(states[i],s);if(!tags.includes(z[1])||![-1,0,1].includes(z[2]))throw Error("table");rules.set(states[i]+"|"+s,z);if(!term.has(z[0])&&!seen.has(z[0])){seen.add(z[0]);states.push(z[0])}}
 return {states,tags,rules,entry:"exec/0",frame:input=>[H,...regs.map(r=>"R/"+r),I,...input,O,Z]}
}
function decoderProgram(){
 const regs=["m","s","a","b","p","v","t","x","y","j"],io=["u","e","0","1","G","A","R","N","o"];
 const P=[],labels=new Map();let k=0;const fresh=()=>"$"+k++,label=l=>labels.set(l,P.length),put=(...z)=>P.push(z);
 const jump=l=>put("jmp",l),inc=(r)=>{let l=fresh();put("inc",r,l);label(l)},dec=(r,z,n)=>put("dec",r,z,n),emit=s=>{let l=fresh();put("emit",s,l);label(l)};
 const loop=(r,body)=>{let a=fresh(),b=fresh(),e=fresh();label(a);dec(r,e,b);label(b);body();jump(a);label(e)};
 const clear=r=>loop(r,()=>{}),copy=(a,b)=>{clear(b);clear("t");loop(a,()=>{inc(b);inc("t")});loop("t",()=>inc(a))};
 const add=(a,b)=>{clear("t");loop(a,()=>{inc(b);inc("t")});loop("t",()=>inc(a))};
 // branch if x<y, using copies, then restore original registers
 const lt=(a,b,yes,no)=>{copy(a,"x");copy(b,"y");let l=fresh(),r=fresh(),z=fresh(),n=fresh();label(l);dec("x",z,r);label(r);dec("y",no,l);label(z);dec("y",no,n);label(n);jump(yes)};
 const read=(map)=>put("read",map);
 function field(dest){
  clear("p");inc("p");clear("v");
  let start=fresh(),body=fresh(),end=fresh(),one=fresh(),zero=fresh(),dbl=fresh(),use=fresh(),clamp=fresh(),finish=fresh();
  label(start);lt("p","m",body,end);label(body);read({"0":zero,"1":one,EOF:"bad"});
  label(one);add("p","v");jump(dbl);label(zero);jump(dbl);label(dbl);copy("p","j");loop("j",()=>inc("p"));jump(start);
  label(end);lt("v","m",use,clamp);label(use);copy("v",dest);jump(finish);label(clamp);copy("m",dest);let d=fresh();dec(dest,"bad",d);label(d);label(finish)
 }
 function unary(r){loop(r,()=>emit("u"));emit("e")}
 // source n in unary, delimiter, s unary, delimiter, selector bits.
 label("n");read({u:"nadd",e:"s",EOF:"bad"});label("nadd");inc("m");jump("n");
 label("s");read({u:"sadd",e:"testn",EOF:"bad"});label("sadd");inc("s");jump("s");
 label("testn");dec("m","bad","restoreN");label("restoreN");inc("m");
 label("gate");dec("s","output","gateBody");label("gateBody");field("a");field("b");
 read({"0":"op0","1":"op1",EOF:"bad"});label("op0");read({"0":"AND","1":"NOT",EOF:"bad"});label("op1");read({"0":"OR","1":"NOT",EOF:"bad"});
 label("AND");emit("G");emit("A");jump("pair");label("OR");emit("G");emit("R");jump("pair");label("NOT");emit("G");emit("N");copy("a","b");
 label("pair");unary("a");unary("b");inc("m");jump("gate");
 label("output");field("a");read({EOF:"emitOut"});label("emitOut");emit("o");unary("a");put("halt","DONE");label("bad");put("halt","REJECT");
 const addr=x=>{if(!labels.has(x))throw Error("label "+x);return labels.get(x)};
 const program=P.map(z=>z[0]==="read"?[z[0],Object.fromEntries(Object.entries(z[1]).map(([a,b])=>[a,addr(b)]))]:z[0]==="inc"||z[0]==="emit"?[z[0],z[1],addr(z[2])]:z[0]==="dec"?[z[0],z[1],addr(z[2]),addr(z[3])]:z[0]==="jmp"?[z[0],addr(z[1])]:z);
 return {program,regs,io}
}
function execute(P,input,cap=100000000){
 const S=new Map(P.frame(input).map((s,i)=>[i+7,s]));S.set(6,"outside");let q=P.entry,h=7,t=0,extent=7;
 while(!["DONE","REJECT","FAULT"].includes(q)&&t<cap){if(h<7)throw Error("prefix");let z=P.rules.get(q+"|"+(S.get(h)??"_"));if(!z)throw Error("rule "+q);S.set(h,z[1]);q=z[0];h+=z[2];t++;extent=Math.max(extent,h)}
 if(S.get(6)!=="outside")throw Error("outside");
 let out=[],start=false;for(let i=7;i<=extent;i++){let s=S.get(i);if(s==="Z")break;if(start)out.push(s);if(s==="O")start=true}
 return {q,out,steps:t,extent:extent-7}
}
function campaign(K,Mix){
 const d=decoderProgram(),P=compiler(d.program,d.regs,d.io);let cases=0,invalid=0,maxSteps=0,maxExtent=0;
 const ck=(x,m)=>{if(!x)throw Error(m)};
 for(let n=1;n<=4;n++)for(let s=0;s<=2;s++){
  let B=new Mix.Work(100000000),A=K.compileSamples(n,s,[[0n,0]],B),q=A.inputs.length;
  let seeds=q<=6?Array.from({length:2**q},(_,i)=>BigInt(i)):[0n,1n,(1n<<BigInt(q))-1n,0xaan%(1n<<BigInt(q)),0x55n%(1n<<BigInt(q))];
  for(let seed of seeds){let bits=Array.from({length:q},(_,i)=>String(Number(seed>>BigInt(i)&1n))),input=[...Array(n).fill("u"),"e",...Array(s).fill("u"),"e",...bits],want=A.decode(A.extend(seed).x),z=execute(P,input);
   const expected=want.gates.flatMap(([op,a,b])=>["G",op===8?"A":op===14?"R":"N",...Array(a).fill("u"),"e",...Array(b).fill("u"),"e"]).concat(["o",...Array(want.out).fill("u"),"e"]);
   ck(z.q==="DONE"&&JSON.stringify(z.out)===JSON.stringify(expected),"original decode "+JSON.stringify({n,s,q,seed:String(seed),z,expected}));cases++;maxSteps=Math.max(maxSteps,z.steps);maxExtent=Math.max(maxExtent,z.extent)
  }
  for(let bits of [Array(Math.max(0,q-1)).fill("0"),Array(q+1).fill("0")]){if(bits.length===q)continue;let z=execute(P,[...Array(n).fill("u"),"e",...Array(s).fill("u"),"e",...bits]);ck(z.q==="REJECT"||z.q==="FAULT","invalid length");invalid++}
 }
 return {cases,invalid,maxSteps,maxExtent,states:P.states.length,alphabet:P.tags.length,rules:P.rules.size,program:d.program.length}
}

// Admitted primitive ABI: exact row count and independent frame update.
// All relative positions include H at zero and Z at the last cell.
function primitiveExpectation(op,frame,regs,io){
 const z=frame.length-1,a=frame.slice(),k=op[0];
 if(k==="jmp"||k==="halt")return {frame:a,steps:1,next:k==="jmp"?"exec/"+op[1]:op[1]};
 const header=k==="read"?"I":k==="emit"?"O":"R/"+op[1];
 let j=a.indexOf(header)+1;
 if(j===0)throw Error("missing header");
 if(k==="inc"||k==="dec"){
  while(a[j]==="U")j++;
  if(k==="inc"){
   if(a[j]==="."){a[j]="U";return {frame:a,steps:2*j+1,next:"exec/"+op[2]}}
   a.splice(j,0,"U");return {frame:a,steps:2*z+3,next:"exec/"+op[2]}
  }
  if(a[j-1]===header)return {frame:a,steps:2*j+1,next:"exec/"+op[2]};
  a[j-1]=".";return {frame:a,steps:2*j+1,next:"exec/"+op[3]}
 }
 if(k==="read"){
  while(a[j].startsWith("M")&&io.includes(a[j].slice(1)))j++;
  const symbol=a[j]==="O"?"EOF":a[j],next=op[1][symbol];
  if(next===undefined)throw Error("inadmissible read");
  if(symbol!=="EOF")a[j]="M"+a[j];
  return {frame:a,steps:2*j+1,next:"exec/"+next}
 }
 if(k==="emit"){a[z]=op[1];a.push("Z");return {frame:a,steps:2*z+3,next:"exec/"+op[2]}}
 throw Error("unknown primitive")
}
function primitiveRowCampaign(){
 const ck=(x,m)=>{if(!x)throw Error(m)},regs=["a","b"],io=["0","1","e"],ops=[
  ["inc","a",1],["inc","b",1],["dec","a",1,2],["dec","b",1,2],
  ["read",{"0":1,"1":2,e:1,EOF:2}],["emit","e",1],["jmp",1],["halt","DONE"]
 ];
 let cases=0,steps=0,maxExtent=0,counts={};
 for(const op of ops){
  const P=compiler([op,["halt","DONE"],["halt","REJECT"]],regs,io);
  for(let a=0;a<=3;a++)for(let ad=0;ad<=2;ad++)for(let b=0;b<=3;b++)for(let bd=0;bd<=2;bd++)
  for(const input of [[],["0"],["M0","1"],["M1","Me"],["M0","M1","e"]])
  for(const output of [[],["e","1"]]){
   const frame=["H","R/a",...Array(a).fill("U"),...Array(ad).fill("."),"R/b",...Array(b).fill("U"),...Array(bd).fill("."),"I",...input,"O",...output,"Z"];
   const want=primitiveExpectation(op,frame,regs,io),tape=frame.slice();let q="exec/0",h=0,t=0,extent=frame.length-1;
   do{
    const rule=P.rules.get(q+"|"+(tape[h]??"_"));ck(!!rule,"missing emitted row");
    tape[h]=rule[1];q=rule[0];h+=rule[2];t++;extent=Math.max(extent,h);
    ck(h>=0&&t<=2*want.frame.length+2,"primitive escaped admitted bound");
   }while(!q.startsWith("exec/")&&!["DONE","REJECT","FAULT"].includes(q));
   ck(q===want.next&&h===0&&t===want.steps&&JSON.stringify(tape)===JSON.stringify(want.frame),"primitive exact correspondence "+JSON.stringify({op,frame,q,h,t,want,tape}));
   ck(extent===want.frame.length-1&&t<=2*extent+1,"exact high-water bound");
   cases++;steps+=t;maxExtent=Math.max(maxExtent,extent);counts[op[0]]=(counts[op[0]]||0)+1;
  }
 }
 return {cases,steps,maxExtent,counts}
}

module.exports={compiler,decoderProgram,execute,campaign,primitiveExpectation,primitiveRowCampaign};
if(require.main===module){const M=require('./check_pnp_mixed_source_certificate_20261129.js');console.log(JSON.stringify(campaign(require('./check_pnp_section103_full_circuit_hit_20261202.js')(M),M)))}
