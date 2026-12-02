// Synthetic Cargo artifact records and ELF headers; does not compile Blaze.
const assert=require("node:assert/strict"),fs=require("node:fs"),os=require("node:os"),path=require("node:path");
const S=require("./select_host_test");
const tmp=fs.mkdtempSync(path.join(os.tmpdir(),"hf-host-test-"));
let positives=0,negatives=0;
const eq=(a,b)=>{assert.deepEqual(a,b);positives++};
const reject=f=>{assert.throws(f);negatives++};
try{
 const src=path.join(tmp,"source"),cache=path.join(tmp,"target"),dir=path.join(cache,"x86_64-unknown-linux-gnu","debug","deps");
 fs.mkdirSync(src);fs.mkdirSync(dir,{recursive:true});
 function elf(machine=62,type=3){const b=Buffer.alloc(64);b.set([127,69,76,70,2,1,1]);b.writeUInt16LE(type,16);b.writeUInt16LE(machine,18);b.writeUInt32LE(1,20);return b}
 const bin=path.join(dir,"blaze_ladder-a"),other=path.join(dir,"blaze_ladder-b"),outside=path.join(tmp,"outside");
 fs.writeFileSync(bin,elf());fs.writeFileSync(other,elf());fs.writeFileSync(outside,elf());
 const art={reason:"compiler-artifact",target:{name:"blaze_ladder",kind:["lib"],src_path:path.join(src,"crates/blaze-ladder/src/lib.rs")},profile:{test:true},executable:bin};
 const done={reason:"build-finished",success:true};
 const log=(...xs)=>xs.map(x=>JSON.stringify(x)).join("\n");
 eq(S.select(log(art,done),src,cache),bin);
 eq(S.select(log({...art,profile:{test:false}},art,art,done),src,cache),bin);
 eq(S.inspect(bin),{format:"ELF64-LE",machine:"x86_64",type:3});
 eq(S.elfHeader(elf(62,2)).type,2);
 for(const rows of [
 [art],[art,{...done,success:false}],[done],[art,done,done],
 [{...art,executable:other},art,done],
 [{...art,executable:outside},done],
 [{...art,target:{...art.target,src_path:path.join(src,"other.rs")}},done],
 [{...art,profile:{test:false}},done],
 [{...art,executable:"relative"},done]
 ])reject(()=>S.select(log(...rows),src,cache));
 reject(()=>S.select("warning\n"+log(art,done),src,cache));
 reject(()=>S.elfHeader(elf(183))); // AArch64
 reject(()=>S.elfHeader(elf(62,1))); // relocatable
 const wrong=elf();wrong[5]=2;reject(()=>S.elfHeader(wrong));
 reject(()=>S.elfHeader(Buffer.alloc(63)));
 reject(()=>S.elfHeader(Buffer.alloc(64)));
 const link=path.join(dir,"escaped");fs.symlinkSync(outside,link);reject(()=>S.select(log({...art,executable:link},done),src,cache));
}finally{fs.rmSync(tmp,{recursive:true,force:true})}
console.log(JSON.stringify({positives,negatives,scope:"synthetic Cargo messages and ELF admission only"}));
