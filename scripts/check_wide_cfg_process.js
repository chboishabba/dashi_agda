// Same shared CLI as hf_run. Test separate-process restart, wide clocks
// as decimal strings and source status at the zero-step halt boundary.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process");
const [fixture,cli,out]=process.argv.slice(2);assert(fixture&&cli&&out);fs.mkdirSync(out);
let calls=0;
function invoke(bin,args,success=true){
 const x=cp.spawnSync(bin,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 fs.writeFileSync(path.join(out,"cmd-"+calls+++".json"),JSON.stringify({args,status:x.status,signal:x.signal,stdout:x.stdout,stderr:x.stderr,error:x.error?.message},null,2)+"\n");
 assert.equal(x.status,success?0:1,x.stderr||x.error?.message);return x.stdout;
}
const source=path.join(out,"fixture.bin"),ck=path.join(out,"wide.ck"),direct=path.join(out,"direct.ck");
invoke(fixture,["fixture",source]);
const run=(op,file,...args)=>JSON.parse(invoke(cli,[op,"widecfg",file,...args]));
const init=run("init",ck,source);assert.equal(init.microclock,"0");
const blocked=run("resume",ck,"1","0");assert.equal(blocked.budget_complete,false);assert.equal(blocked.source_steps,0);
const part=run("resume",ck,"40"),p=run("verify",ck);
assert.equal(part.source_steps,40);assert.equal(part.stack.length,10);
assert.equal(p.microclock,part.microclock);assert.deepEqual(p.stack,part.stack);
assert(BigInt(p.microclock)>2n**64n);
const end=run("resume",ck,"1000"),verify=run("verify",ck);
assert.equal(end.status,"halted");assert.equal(end.source_steps,101);
assert.deepEqual(end.registers,[16,42,17]);assert.deepEqual(end.memory,[91]);assert.deepEqual(end.stack,[]);
assert.deepEqual(end.effects,Array(16).fill(42));assert.equal(verify.microclock,end.microclock);
const micro=BigInt(end.microclock),point=run("point",ck,String(micro));
assert.equal(point.microclock,String(micro));assert.equal(point.pc,1);
assert.equal(run("source-point",ck,"100").status,"live_prefix");
assert.equal(run("source-point",ck,"101").status,"halted");
invoke(cli,["point","widecfg",ck,String(micro+1n)],false);
invoke(cli,["point","widecfg",ck,"00"],false);
run("init",direct,source);run("resume",direct,"1000");
assert.deepEqual(fs.readFileSync(direct),fs.readFileSync(ck));
const result={schema:"hf-wide-process-v1",calls,part_macros:part.source_steps,part_stack:part.stack.length,part_clock_bits:BigInt(part.microclock).toString(2).length,end_macros:end.source_steps,end_clock_bits:micro.toString(2).length,segments:end.segments,checkpoint_bytes:fs.statSync(ck).size,byte_equal_direct_restart:true,negative_controls:3};
fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(result,null,2)+"\n");console.log(JSON.stringify(result));
