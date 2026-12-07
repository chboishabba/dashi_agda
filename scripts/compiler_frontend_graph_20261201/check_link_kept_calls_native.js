// Reproduce synthetic linker -> existing native widecfg differential.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process");
const {check,fixtures}=require("./check_link_kept_calls"),A=require("./check_linked_arity"),C=require("./cfg_wire");
const [native,out]=process.argv.slice(2);assert(native&&out);fs.mkdirSync(out);
const {g,h}=fixtures(),extra=A.fixtures(),rows=[];let calls=0;
function invoke(args){
 const x=cp.spawnSync(native,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 assert.equal(x.status,0,x.stderr||x.error?.message);calls++;return JSON.parse(x.stdout);
}
for(const [kind,graph,inputs] of [["nested",g,[0,1,2,7,42,127,128,255].map(x=>[x])],["recursive",h,[0,1,3,8,16,32,64].map(x=>[x])],["multi",extra.multi,[[0,7,42],[0,0,255],[127,128,255],[0,0,0]]],["zero",extra.zero,[[0],[255]]],["recur",extra.recur,[[0,42],[1,255],[8,42],[32,127]]]]){
 for(const input of inputs){
  const stem=path.join(out,kind+"-"+input.join("-")),wire=stem+".wire",ck=stem+".ck";
  fs.writeFileSync(wire,C.wire(graph,input));
  const want=C.evaluate(graph,input,10000);assert.equal(want.status,"halted");
  invoke(["init","widecfg",ck,wire]);
  const got=invoke(["resume","widecfg",ck,"10000"]),verified=invoke(["verify","widecfg",ck]);
  for(const k of ["pc","registers","memory","effects","wraps","source_steps","status","fault","stack"])assert.deepEqual(got[k],want[k]);
  assert.equal(got.microclock,verified.microclock);assert(BigInt(got.microclock)>0n);
  rows.push({kind,input,steps:got.source_steps,clock_bits:BigInt(got.microclock).toString(2).length,checkpoint_bytes:fs.statSync(ck).size});
 }
}
const receipt={scope:"synthetic Kept readout, native recursive execution and restart, not actual Blaze",link:check(),arity:A.check(),rows,calls,source_steps:rows.reduce((s,x)=>s+x.steps,0)};
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(receipt,null,2)+"\n");console.log(JSON.stringify(receipt));
