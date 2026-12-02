// Synthetic capture framing checks, not a Blaze execution or shell campaign.
const assert=require("node:assert/strict"),C=require("./blaze_kept_capture"),R=require("./extract_runtime_blaze");
const source=Buffer.from("fn probe() {}\n"),hex=s=>Buffer.from(s).toString("hex");
const rec=["HF_KEEP_V1","hf-u8",hex("probe"),"01",hex("body"),hex("types"),"refused",hex("unsupported")].join("\t");
const frame="HF_SOURCE_V1\t"+source.toString("hex"),done="HF_DONE_V1\t1\t0\t0",summary="test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 4 filtered out;";
const log=[frame,rec,done,summary].join("\n"),p=R.parse(log,source);
assert.equal(p.admitted,0);assert.equal(p.records.length,1);assert.equal(p.records[0].tag,"refused");
assert.throws(()=>C.extract(log));
for(const bad of [log.replace(frame,""),log.replace(frame,frame+"\n"+frame),log.replace(frame,"HF_SOURCE_V1\t00"),[rec,frame,done,summary].join("\n"),log.replace(summary,""),log.replace("1 passed","0 passed"),log.replace(done,"HF_DONE_V1\t2\t0\t0"),log.replace("hf-u8","2-exit")])assert.throws(()=>R.parse(bad,source));
assert.throws(()=>R.parse(log,Buffer.from("changed")));
console.log(JSON.stringify({positives:3,negatives:10,synthetic_only:true}));
