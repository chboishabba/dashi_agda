// Native process-level acceptance of CFG and graph checkpoint continuity.
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
const C=require("./cfg_wire"),F=require("./frontend"),{g}=require("./check_kept_cfg");
const [hf,out]=process.argv.slice(2);assert(hf&&out);fs.mkdirSync(out);
let commands=0;
function call(...args){
 const r=cp.spawnSync(hf,args,{encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024});
 fs.writeFileSync(path.join(out,("000"+commands++).slice(-4)+".json"),JSON.stringify({args,status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr,error:r.error?.message},null,2)+"\n");
 assert.equal(r.status,0,r.stderr||r.error?.message);return JSON.parse(r.stdout);
}
function reject(...args){
 const r=cp.spawnSync(hf,args,{encoding:"utf8",timeout:90000});assert.equal(r.status,1,r.stderr||r.error?.message);
}
function eqSource(g,input,native,budget){const x=C.evaluate(g,input,budget);
 for(const k of Object.keys(x))assert.deepEqual(native[k],x[k],k)}
const wire=path.join(out,"cfg.bin"),ck=path.join(out,"cfg.ck");
fs.writeFileSync(wire,C.wire(g,[9,250]));
const init=call("init","cfg",ck,wire);eqSource(g,[9,250],init,0);
const blocked=call("resume","cfg",ck,"1","0");assert.equal(blocked.status,"macro_budget");assert.equal(blocked.source_steps,0);assert.equal(blocked.microclock,0);
const first=call("resume","cfg",ck,"4");eqSource(g,[9,250],first,4);
assert.equal(call("verify","cfg",ck).microclock,first.microclock);
assert.equal(call("point","cfg",ck,"0").microclock,0);
assert.equal(call("point","cfg",ck,String(first.microclock)).pc,first.pc);
const end=call("resume","cfg",ck,"1000");eqSource(g,[9,250],end,1000);
assert.equal(end.status,"halted");assert.equal(end.registers[0],39);
assert(end.microclock>2*end.segments);
assert.equal(call("verify","cfg",ck).microclock,end.microclock);
assert.deepEqual(call("point","cfg",ck,String(end.microclock)).lanes.slice(0,g.registers).map(d=>d.reduceRight((a,x)=>3*a+x,0)),end.registers);
assert.equal(call("resume","cfg",ck,"1").source_steps,end.source_steps);
const bad=path.join(out,"bad.ck");fs.copyFileSync(ck,bad);fs.appendFileSync(bad," junk");reject("verify","cfg",bad);
let tokens=fs.readFileSync(ck,"utf8").trim().split(/\s+/);tokens[tokens.length-1]="0";fs.writeFileSync(bad,tokens.join(" ")+"\n");reject("verify","cfg",bad);
const loop={registers:1,memory:0,args:0,entry:0,origins:["loop"],rows:[{op:"jump",dst:0,a:0,b:0,literal:0,yes:{target:0,phi:[]},no:{target:0,phi:[]}}]};
const lw=path.join(out,"loop.bin"),lc=path.join(out,"loop.ck");fs.writeFileSync(lw,C.wire(loop,[]));
call("init","cfg",lc,lw);const live=call("resume","cfg",lc,"100");assert.equal(live.status,"live_prefix");assert.equal(live.source_steps,100);assert.equal(call("verify","cfg",lc).microclock,live.microclock);
const graph={arity:2,root:2,cells:[{kind:"input",a:0,b:0},{kind:"input",a:1,b:0},{kind:"add",a:0,b:1}],origins:["a","b","add"]};
const gw=path.join(out,"graph.bin"),gc=path.join(out,"graph.ck");fs.writeFileSync(gw,F.wire(graph));
call("init","graph",gc,gw,"250","98");const gout=call("resume","graph",gc,"1");assert.equal(gout.output,92);assert.equal(call("verify","graph",gc).output,92);
const report={commands,cfg:end,live,graph:gout,negative_controls:3};fs.writeFileSync(path.join(out,"receipt.json"),JSON.stringify(report,null,2)+"\n");console.log(JSON.stringify(report));
