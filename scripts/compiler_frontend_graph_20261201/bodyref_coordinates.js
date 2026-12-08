// Typed coordinate sidecar from the pinned verified BodyRef, not a
// substitute for the actual kept record or a complete MIR semantics.
const need=(b,m)=>{if(!b)throw Error(m)};
const n=(s,cap=1000000)=>{need(/^(0|[1-9]\d*)$/.test(s)&&Number(s)<=cap,"table coordinate");return +s};
const key=s=>/^(0|[1-9a-f][0-9a-f]{0,31})$/.test(s);
function parse(raw){
 need(typeof raw==="string"&&raw.length<=1048576&&raw.endsWith("\n"),"table framing");
 const rows=raw.slice(0,-1).split("\n").map(s=>s.split("\t"));
 const h=rows.shift();need(h.length===8&&h[0]==="H","table header");
 const [locals,places,loans,origins,callees,blocks,stmts]=h.slice(1).map(x=>n(x));
 need(locals>0&&blocks>0&&stmts>0,"empty table");
 const P=[],L=[],C=[],B=[],D=new Map();let phase=0;
 for(const f of rows){
  const tag=f[0],order=["P","L","C","B","D"].indexOf(tag);
  need(order>=phase,"table ordering");phase=order;
  if(tag==="P"){
   need(f.length===9&&n(f[1])===P.length,"place ordinal");
   const local=n(f[2],locals-1),parent=f[3]==="-1"?null:n(f[3],places-1),depth=n(f[4]),drop=n(f[5],1),kind=f[6],x=n(f[7]),y=n(f[8]);
   need(["base","deref","index","field","other"].includes(kind),"place kind");
   need(kind==="index"?x<locals&&y===0:kind==="field"||x===0&&y===0,"projection coordinate");
   need((kind==="base")===(parent===null)&&(parent===null)===(depth===0),"place root");
   P.push({local,parent,depth,drop,kind,x,y});
  }else if(tag==="L"){
   need(f.length===6&&n(f[1])===L.length&&["shared","mut","2ph","shallow"].includes(f[3]),"loan ordinal or kind");
   L.push({place:n(f[2],places-1),kind:f[3],origin:n(f[4],origins-1),at:n(f[5],stmts-1)});
  }else if(tag==="C"){
   need(f.length===6&&n(f[1])===C.length&&["fn","other"].includes(f[2])&&key(f[3]),"callee row");
   const start=n(f[4]),len=n(f[5]);need(f[2]==="fn"||f[3]==="0"&&start===0&&len===0,"opaque callee");
   C.push({kind:f[2],key:f[3],start,len});
  }else if(tag==="B"){
   need(f.length===5&&n(f[1])===B.length&&["Normal","Cleanup"].includes(f[4]),"block row");
   const start=n(f[2],stmts),end=n(f[3],stmts);need(start<end,"empty block");B.push({start,end,kind:f[4]});
  }else if(tag==="D"){
   need(f.length===3,"call incidence");const at=n(f[1],stmts-1),callee=n(f[2],callees-1);
   need(!D.has(at),"duplicate call incidence");D.set(at,callee);
  }else throw Error("unknown table row");
 }
 need(P.length===places&&L.length===loans&&C.length===callees&&B.length===blocks,"table counts");
 for(const p of P)if(p.parent!==null){const parent=P[p.parent];need(parent.local===p.local&&parent.depth+1===p.depth,"place parent/depth");}
 const ranges=B.slice().sort((a,b)=>a.start-b.start);let next=0;for(const b of ranges){need(b.start===next,"statement partition");next=b.end}need(next===stmts,"statement coverage");
 return {locals,origins,stmts,P,L,C,B,D};
}
function place(t,id){
 const p=t.P[id];need(p&&!p.drop,"unsupported drop place");
 if(p.kind==="base")return "_"+p.local;
 const parent=place(t,p.parent);
 if(p.kind==="deref")return parent+".*";
 if(p.kind==="index")return parent+"[_"+p.x+"]";
 if(p.kind==="field")return parent+"."+p.x+":t"+p.y;
 throw Error("unsupported direct projection");
}
// Check the actual call-site incidence and direct loan issuance against
// the diagnostic text consumed by the existing admitted frontend.
// Other statements still use the original strict grammar; no generic
// instance-resolution or full original-state refinement is asserted.
function statementChart(t,body){
 const statements=new Map(),locations=new Map(),seen=new Set();let block=null,at=0;
 for(const raw of body.split(/\r?\n/)){
  const b=raw.match(/^bb(\d+)( cleanup)?:$/);
  if(b){if(block!==null)need(at===t.B[block].end,"printed block end");
   block=n(b[1],t.B.length-1);need(!seen.has(block),"duplicate printed block");seen.add(block);const x=t.B[block];need((x.kind==="Cleanup")===!!b[2],"printed block kind");at=x.start;continue}
  if(!raw.trim()||block===null)continue;
  const m=raw.match(/^  (.+)$/);need(m&&at<t.B[block].end&&!statements.has(at),"printed statement");
  locations.set("blaze:bb"+block+":"+(at-t.B[block].start),at);
  statements.set(at++,m[1].split(" ; ")[0].replace(/ @\d+\.\.\d+$/,""));
 }
 need(block!==null&&at===t.B[block].end&&statements.size===t.stmts&&seen.size===t.B.length,"printed statement coverage");
 return {statements,locations};
}
function crossCheck(t,body){
 const {statements}=statementChart(t,body),issued=new Set();
 for(const [at,s] of statements){
  const c=t.D.get(at),call=s.match(/^call fn k([0-9a-f]+)<(\d+),(\d+)>/);
  if(c!==undefined){
   const k=t.C[c];need(k.kind==="fn"&&call&&call[1]===k.key&&+call[2]===k.start&&+call[3]===k.len,"call table/text mismatch");
  }else need(!s.startsWith("call "),"unbound printed call");
  const borrow=s.match(/^_(\d+) = borrow (shared|mut) (.+) L(\d+) 'o(\d+)$/);
  if(borrow){
   const id=+borrow[4],l=t.L[id];need(l&&!issued.has(id)&&l.at===at&&l.kind===borrow[2]&&l.origin===+borrow[5]&&place(t,l.place)===borrow[3],"loan table/text mismatch");
   need(+borrow[1]<t.locals&&t.P.some(p=>p.kind==="base"&&p.local===+borrow[1]&&!p.drop),"loan holder place");
   issued.add(id);
  }else need(!/\bborrow\b/.test(s),"unsupported printed borrow");
  // Every printed scalar dereference must have an actual direct
  // projected place. Unsupported nested/reborrow paths remain refused
  // by the guarded adapter; this is not a generic operand export.
  for(const m of s.matchAll(/_(\d+)\.\*/g)){
   need(t.P.some(p=>p.kind==="deref"&&p.depth===1&&p.local===+m[1]&&!p.drop&&
     t.P[p.parent]?.kind==="base"&&!t.P[p.parent].drop),"unbound printed dereference");
  }
 }
 for(let i=0;i<t.L.length;i++){
  const l=t.L[i],s=statements.get(l.at);
  need(issued.has(i)&&s?.endsWith(" L"+i+" 'o"+l.origin),"unbound loan issuance");
 }
 return true;
}
// Dense execution coordinates are a bijection on retained source block IDs.
 // Entry is original bb0, never the first arbitrary printed label.
function blockLabel(s){
 need(typeof s==="string"&&/^(0|[1-9]\d*)$/.test(s)&&Number(s)<=1000000,"source block label");
 return Number(s);
}
function blockChart(byLabel){
 need(byLabel instanceof Map&&byLabel.size>0&&byLabel.has(0),"missing entry bb0");
 const labels=[...byLabel.keys()].sort((a,b)=>a-b);
 const dense=new Map(labels.map((id,i)=>[id,i]));
 return {labels,blocks:labels.map(id=>byLabel.get(id)),target(s){
  const i=dense.get(blockLabel(s));need(i!==undefined,"unknown source block target bb"+s);return i;
 }};
}
module.exports={parse,crossCheck,statementChart,blockLabel,blockChart};
