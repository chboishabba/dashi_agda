// Strict shape adapter for the two admitted Clang O0 fixtures; not generic LLVM.
const cp=require('child_process'),fs=require('fs'),os=require('os'),path=require('path'),assert=require('assert/strict');
const d=__dirname,tmp=fs.mkdtempSync(path.join(os.tmpdir(),'hf-frontend-'));
const exec=(p,a)=>cp.execFileSync(p,a,{encoding:'utf8',timeout:90000});
try {
const ir=exec('clang',['-S','-emit-llvm','-O0','-Xclang','-disable-O0-optnone',d+'/fixture.c','-o','-']);
function parse(name){
 const match=ir.match(new RegExp('define [^\\n]*@'+name+'\\(([^\\n]*)\\)[^\\n]*\\{\\n([\\s\\S]*?)\\n\\}'));assert(match);
 const lines=match[2].split('\n').map(x=>x.split(';')[0].trim()).filter(Boolean);
 const labels=lines.filter(x=>/^\d+:$/.test(x));assert.equal(labels.length,3);
 const ops=lines.filter(x=>!/^\d+:$/.test(x));
 const patterns=[/^(%\d+) = alloca i32, align 4$/,/^(%\d+) = alloca i32, align 4$/,/^store i32 (%0), ptr (%\d+), align 4$/,/^store i32 (%1|0), ptr (%\d+), align 4$/,/^br label %(\d+)$/,/^(%\d+) = load i32, ptr (%\d+), align 4$/,/^(%\d+) = icmp ne i32 (%\d+), 0$/,/^br i1 (%\d+), label %(\d+), label %(\d+)$/,/^(%\d+) = load i32, ptr (%\d+), align 4$/,/^(%\d+) = add i32 (%\d+), -1$/,/^store i32 (%\d+), ptr (%\d+), align 4$/,/^(%\d+) = load i32, ptr (%\d+), align 4$/,/^(%\d+) = add i32 (%\d+), ([12])$/,/^store i32 (%\d+), ptr (%\d+), align 4$/,/^br label %(\d+)(?:, !llvm.loop !\d+)?$/,/^(%\d+) = load i32, ptr (%\d+), align 4$/,/^ret i32 (%\d+)$/];
 assert.equal(ops.length,patterns.length);const m=ops.map((x,i)=>{const a=x.match(patterns[i]);assert(a,x);return a});
 const eq=(a,b)=>assert.equal(a,b);
 for(const i of [2,5,8,10])eq(m[i][2],m[0][1]);
 for(const i of [3,11,13,15])eq(m[i][2],m[1][1]);
 eq(m[6][2],m[5][1]);eq(m[7][1],m[6][1]);eq(m[9][2],m[8][1]);eq(m[10][1],m[9][1]);eq(m[12][2],m[11][1]);eq(m[13][1],m[12][1]);eq(m[16][1],m[15][1]);eq(m[14][1],m[4][1]);eq(labels[0],m[4][1]+':');eq(labels[1],m[7][2]+':');eq(labels[2],m[7][3]+':');
 eq(lines[5],labels[0]);eq(lines[9],labels[1]);eq(lines[17],labels[2]);
 const zero=m[3][1]==='0';eq(match[1].split(',').length,zero?1:2);return {k:Number(m[12][3]),zero};
}
exec('clang',[d+'/fixture.c',d+'/driver.c','-o',tmp+'/reference']);
exec('g++',['-std=c++20','-O2','-Wall','-Wextra','-Werror',d+'/native_adapter.cpp','-o',tmp+'/adapter']);
let cases=0,receipts=0;
for(const name of ['transfer','double_it']){
 const p=parse(name);
 for(let a=0;a<=16;a++)for(let b=0;b<=(p.zero?0:8);b++){
 const ref=exec(tmp+'/reference',[name,String(a),String(b)]).trim();
 const [got,n]=exec(tmp+'/adapter',[String(p.k),String(a),String(b)]).trim().split(' ');
 assert.equal(got,ref);receipts+=Number(n);cases++;
 }}
console.log(JSON.stringify({cases,receipts}));
} finally {fs.rmSync(tmp,{recursive:true,force:true});}
