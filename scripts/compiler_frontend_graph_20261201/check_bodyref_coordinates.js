// Typed sidecar structure and source-incidence tests; synthetic capture.
const T=require("./bodyref_coordinates"),R=require("./extract_runtime_blaze");
const body="local _0: t0 return\nlocal _1: t0 arg 0\nlocal _2: t1 binding pat0\norigin 'o0\nmentions _2 'o0\nbb0:\n  _2 = borrow shared _1 L0 'o0\n  _0 = copy _2.*\n  dead _2\n  call fn ka<0,0>(copy _1) -> _0 then bb1 unwind continue\nbb1:\n  return\n";
const table="H\t3\t4\t1\t1\t1\t2\t5\nP\t0\t0\t-1\t0\t0\tbase\t0\t0\nP\t1\t1\t-1\t0\t0\tbase\t0\t0\nP\t2\t2\t-1\t0\t0\tbase\t0\t0\nP\t3\t2\t2\t1\t0\tderef\t0\t0\nL\t0\t1\tshared\t0\t0\nC\t0\tfn\ta\t0\t0\nB\t0\t0\t4\tNormal\nB\t1\t4\t5\tNormal\nD\t3\t0\n";
function check(){
 let passed=0,refused=0;const need=(b,m)=>{if(!b)throw Error(m)};
 need(T.crossCheck(T.parse(table),body),"typed incidence");passed++;
 need(T.crossCheck(T.parse(table),body.replace("  return","  return @1..2")),"span");passed++;
 function reject(t,b=body){let bad=false;try{T.crossCheck(T.parse(t),b)}catch(e){bad=true}need(bad,"expected refusal");refused++}
 reject(table.replace("H\t3\t4","H\t3\t5"));
 reject(table.replace("P\t3\t2\t2\t1","P\t3\t2\t1\t1"));
 reject(table.replace("P\t3\t2\t2\t1","P\t3\t2\t3\t1"));
 reject(table.replace("L\t0\t1\tshared","L\t0\t0\tshared"));
 reject(table.replace("L\t0\t1\tshared\t0\t0","L\t0\t1\tshared\t0\t1"));
 reject(table.replace("C\t0\tfn\ta","C\t0\tfn\tb"));
 reject(table.replace("C\t0\tfn\ta\t0\t0","C\t0\tfn\ta\t0\t1"));
 reject(table.replace("B\t1\t4\t5","B\t1\t3\t5"));
 reject(table.replace("D\t3\t0\n",""));
 reject(table+"D\t3\t0\n");
 reject(table,body.replace("borrow shared _1","borrow mut _1"));
 reject(table,body.replace("call fn ka","call fn kb"));
 reject(table,body.replace("  dead _2\n",""));
 const src=Buffer.from("fn probe() {}\n"),hex=x=>Buffer.from(x).toString("hex");
 const frames=["HF_BEGIN_V1","HF_SOURCE_V1\t"+src.toString("hex"),"HF_KEY_V1\thf-u8\t"+hex("probe")+"\ta",["HF_KEEP_V1","hf-u8",hex("probe"),"01",hex(body),hex("t0 Uint(U8)\n"),"refused",hex("unsupported")].join("\t"),["HF_TABLE_V1","hf-u8",hex("probe"),hex(table)].join("\t"),"HF_DONE_V1\t1\t0\t0","test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 4 filtered out;"];
 need(R.parse(frames.join("\n"),src,{requireTables:true}).records[0].coordinates.toString("utf8")===table,"exact framed sidecar");
 let framingRefusals=0;
 for(const f of [frames.filter((_,i)=>i!==4),frames.map((x,i)=>i===4?x.replace(hex("probe"),hex("other")):x),[...frames.slice(0,4),"HF_SKIP_V1\thf-u8\t"+hex("other")+"\t"+hex("skip"),...frames.slice(4)],[...frames.slice(0,5),frames[4],...frames.slice(5)]]){
  let bad=false;try{R.parse(f.join("\n"),src,{requireTables:true})}catch(e){bad=true}need(bad,"expected table frame refusal");framingRefusals++;
 }
 return {passed,refused,framingPass:1,framingRefusals};
}
module.exports={check,body,table};
if(require.main===module)console.log(JSON.stringify(check()));
