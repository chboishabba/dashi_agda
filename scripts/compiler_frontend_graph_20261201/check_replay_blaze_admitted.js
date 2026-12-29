// Synthetic log controls only; actual Blaze log and native replay are separate.
const assert=require("node:assert/strict"),R=require("./replay_blaze_admitted");
const hex=s=>Buffer.from(s).toString("hex");
const graph={arity:1,root:0,cells:[{kind:"input",a:0,b:0}],origins:["blaze-stmt:4294967295"]};
const rec=(name,tag,data,rung="hf-u8")=>["HF_KEEP_V1",rung,hex(name),"01",hex("body"),hex("types"),tag,hex(data)].join("\t");
const good=rec("hf_identity","graph",JSON.stringify(graph)),refused=rec("other","refused","unsupported","2-exit");
const done="HF_DONE_V1\t2\t1\t0",summary="test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 10 filtered out; finished in 0.01s";
const log=[good,refused,done,summary].join("\n"),p=R.plan(R.fromLog(log));
assert.equal(p.rows.length,1);assert.equal(p.rows[0].cases.length,8);assert.equal(p.refusals.length,1);assert.deepEqual(p.missing,["hf_literal"]);
let negatives=0;
for(const bad of [log.replace(summary,""),log.replace("1 passed","0 passed"),log.replace(done,"HF_DONE_V1\t2\t2\t0"),log.replace(good,rec("unknown","graph",JSON.stringify(graph))),log.replace(good,rec("hf_identity","graph",JSON.stringify({...graph,cells:[{kind:"input",a:0,b:0},{kind:"constant",a:0,b:0}],root:1,origins:["blaze-stmt:0","blaze-stmt:1"]}))),log.replace(good,rec("hf_identity","graph",JSON.stringify({...graph,arity:0}))),log+"\n"+summary]){
 assert.throws(()=>R.plan(R.fromLog(bad)));negatives++;
}
console.log(JSON.stringify({positive_cases:p.rows[0].cases.length,negatives,synthetic_log_only:true}));
