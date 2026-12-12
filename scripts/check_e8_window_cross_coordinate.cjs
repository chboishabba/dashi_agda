// Johl Brown / DASHI. Cross-coordinate replay: original cyclic and
// literal Table-I source receivers, with exact projection agreement.
const fs=require('node:fs'),path=require('node:path');
const {audit:coxeter}=require('./check_e8_coxeter_golden_phase_weld.cjs');
const {audit:window}=require('./check_e8_elser_sloane_window.cjs');
const {receiver:literal}=require('./e8_literal_window_receiver.cjs');
const audit=function audit(source,coxeter,window,literal,data,three,cyc){
 const ok=(p,m)=>{if(!p)throw Error(m)},I=Array.from({length:8},(_,i)=>i),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),mm=(a,b)=>a.map(r=>I.map(j=>r.reduce((s,x,k)=>s+x*b[k][j],0))),transpose=a=>I.map(i=>I.map(j=>a[j][i])),eye=I.map(i=>I.map(j=>+(i===j)));
 const {G,roots}=coxeter(source,true),S=data.sourceChart,H=[[4,7,10,8,6,4,2,5],[7,14,20,16,12,8,4,10],[10,20,30,24,18,12,6,15],[8,16,24,20,15,10,5,12],[6,12,18,15,12,8,4,9],[4,8,12,10,8,6,3,6],[2,4,6,5,4,3,2,3],[5,10,15,12,9,6,3,8]];
 ok(eq(mm(H,G),eye)&&eq(mm(G,H),eye),"Gram inverse");
 const back=mm(H,transpose(S));ok(eq(mm(back,S),eye.map(r=>r.map(v=>4*v))),"source inverse");
 const a=window(source,coxeter,{receiver:true}),b=literal(data),{q,mv,M,source:sourcePoint,classify,vs}=b;
 const convert=m=>m.map(row=>row.map(v=>q(v,0,4)));
 const backward=convert(back),normal=x=>x.kind==="outside"?"exterior":x.kind;
 const read=x=>x.map(t=>t.map(String)),counts={interior:0,boundary:0,exterior:0},rootCounts={interior:0,boundary:0,exterior:0};
 function compare(label,y,expected,root=false){
  const x=mv(backward,y),c=a.classifyInternal(read(x)),d=classify(y);
  ok(c.kind===normal(d),label+" disagrees "+c.kind+" "+d.kind);
  if(expected)ok(c.kind===expected,label+" expected "+expected+" got "+c.kind);
  // Check chart intertwining on the projected point, independently of
  // classification, via the same exact source coordinate comparison.
  const py=a.project(read(x)).map(t=>q(...t));const check=mv(S.map(r=>r.map(n=>q(n))),py);
  ok(check.every((t,i)=>b.eq(t,y[i])),label+" internal projection disagreement");
  counts[c.kind]++;if(root)rootCounts[c.kind]++;
 }
 for(const [i,r] of roots.entries())compare("root "+i,mv(M,sourcePoint(r)),null,true);
 for(const t of three.receipts)compare(t.label,t.y.map(z=>q(...z)),t.kind==="outside"?"exterior":t.kind);
 for(const t of cyc.tests.filter(t=>t.vertex)){const [n,d]=t.scale;compare("source radial "+t.vertex+" "+n+"/"+d,mv(M,t.vertex.map(v=>q(v*n,0,6*d))),t.kind)}
 ok(rootCounts.interior+rootCounts.boundary===120,"accepted root count");
 return {comparisons:roots.length+three.receipts.length+cyc.tests.filter(t=>t.vertex).length,counts,rootCounts,sourceChartProjectionComparisons:roots.length+three.receipts.length+cyc.tests.filter(t=>t.vertex).length,scope:"both exact LP coordinate receivers; no prover kernel run"};
};
const read=p=>fs.readFileSync(path.join(__dirname,p),'utf8');
if(require.main===module)console.log(JSON.stringify(audit(read('exceptional_e8_centralizer_transport.py'),coxeter,window,literal,JSON.parse(read('../outputs/e8_elser_sloane_window_exact_receipt.json')),JSON.parse(read('../Docs/receipts/E8LiteralWindowThreeWay20261207.json')),JSON.parse(read('../outputs/e8_elser_sloane_window_membership_receipt.json'))),null,2));
module.exports={audit};
