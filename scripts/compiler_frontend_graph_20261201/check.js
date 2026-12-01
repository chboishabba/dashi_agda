const fs=require("fs"),cp=require("child_process"),path=require("path"),os=require("os"),assert=require("assert/strict");
const a=require("./frontend"),tmp=fs.mkdtempSync(path.join(os.tmpdir(),"hf-compiler-"));
const run=(cmd,args,encoding)=>cp.execFileSync(cmd,args,{encoding,timeout:90000,maxBuffer:8*1024*1024});
try{
 const ir=run("clang",["-O1","-S","-emit-llvm","-fno-discard-value-names",path.join(__dirname,"fixture.c"),"-o","-"],"utf8");
 run("clang",["-O1",path.join(__dirname,"fixture.c"),path.join(__dirname,"driver.c"),"-o",tmp+"/ref"]);
 const ref=run(tmp+"/ref",[]),g=a.llvm(ir,"shared"),h=a.llvm(ir,"chain");
 let n=0;
 for(let x=0;x<256;x++)for(let y=0;y<256;y++){
  assert.equal(a.evaluate(g,[x,y,x^y]).value,ref[n++]);
  assert.equal(a.evaluate(h,[x,y]).value,ref[n++]);
 }
 assert.equal(n,ref.length);
 fs.writeFileSync(tmp+"/graph.bin",a.wire(g));
 const native=path.resolve(__dirname,"../../fracdash-impl/native");
 run("g++",["-std=c++20","-O2","-Wall","-Wextra","-Werror",native+"/hf_run.cpp","-o",tmp+"/hf"]);
 const exec=(...args)=>JSON.parse(run(tmp+"/hf",args,"utf8"));
 const ck=tmp+"/graph.ck";
 assert.equal(exec("init","graph",ck,tmp+"/graph.bin","250","98","10").status,"live_prefix");
 const first=exec("resume","graph",ck,"1");assert.equal(first.source_adds,1);assert.equal(first.status,"live_prefix");
 assert.equal(exec("verify","graph",ck).microclock,first.microclock);
 assert.equal(exec("point","graph",ck,"0").microclock,0);
 const end=exec("resume","graph",ck,"100");assert.equal(end.status,"halted");assert.equal(end.output,a.evaluate(g,[250,98,10]).value);
 assert.equal(exec("verify","graph",ck).output,end.output);
 assert.equal(exec("resume","graph",ck,"10").microclock,end.microclock);
 assert.equal(exec("point","graph",ck,String(end.microclock)).microclock,end.microclock);
 fs.appendFileSync(ck," junk");
 assert.throws(()=>exec("verify","graph",ck));
 console.log(JSON.stringify({individual_native_comparisons:n,checkpoint:end,negative:"appended junk refused"}));
}finally{fs.rmSync(tmp,{recursive:true,force:true});}
