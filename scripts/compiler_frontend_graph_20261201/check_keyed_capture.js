// Synthetic framing controls. No actual Blaze or native execution claim.
const C=require("./blaze_kept_capture"),R=require("./extract_runtime_blaze");
function check(){
 const source=Buffer.from("fn probe() {}\n"),hex=x=>Buffer.from(x).toString("hex");
 const key=(name,id,rung="hf-u8")=>["HF_KEY_V1",rung,hex(name),id].join("\t");
 const body=(name,rung="hf-u8")=>["HF_KEEP_V1",rung,hex(name),"01",hex("bb0:\n  return\n"),hex("t0 Uint(U8)\n"),"refused",hex("unsupported")].join("\t");
 const begin="HF_BEGIN_V1",frame="HF_SOURCE_V1\t"+source.toString("hex"),done="HF_DONE_V1\t2\t0\t0";
 const summary="test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 4 filtered out;";
 const a=key("one","a"),b=key("two","b"),x=body("one"),y=body("two");
 const full=[begin,frame,a,x,b,y,done,summary],log=full.join("\n");
 let positives=0,negatives=0;
 const need=(b,m)=>{if(!b)throw Error(m);positives++};
 const reject=xs=>{let refused=false;try{R.parse(xs.join("\n"),source,{requireKeys:true})}catch(_){refused=true}if(!refused)throw Error("expected strict refusal");negatives++};
 const p=R.parse(log,source,{requireKeys:true});need(p.records[0].itemKey==="a","first");need(p.records[1].itemKey==="b","second");need(p.admitted===0,"diagnostic only");
 const old=[frame,x,y,done,summary];need(R.parse(old.join("\n"),source).records.length===2,"legacy");
 reject(old);reject([frame,a,x,b,y,done,summary]);reject([begin,begin,frame,a,x,b,y,done,summary]);
 reject([begin,a,frame,x,b,y,done,summary]);reject([begin,frame,a,y,b,x,done,summary]);
 reject([begin,frame,a,b,x,y,done,summary]);reject([begin,frame,a,x,key("two","a"),y,done,summary]);
 reject([begin,frame,key("one","0a"),x,b,y,done,summary]);reject([begin,frame,a,x,y,done,summary]);
 reject([begin,frame,a,x,b,y,key("three","c"),done,summary]);reject([begin,frame,a,x,b,y,summary,done]);
 reject([begin,frame,a,x,b,y,done,summary,"HF_UNEXPECTED_V1\t0"]);
 reject([begin,frame,key("one","a","2-exit"),x,b,y,done,summary]);
 reject([begin,frame,a,x,b,y,done,key("three","c"),summary]);
 return {positives,negatives,synthetic_only:true};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check()));
