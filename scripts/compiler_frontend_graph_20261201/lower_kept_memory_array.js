// Narrow adapter for the actual one-slot u8 array body emitted by Blaze.
// It is intentionally separate from lower_kept_cfg.js until its shape is
// generalized. Unsupported shapes refuse rather than becoming memory=0.
const {validate}=require("./cfg_wire");
const need=(b,m)=>{if(!b)throw Error(m)};

function lower(body,table){
  const types=new Map(), locals=[], constants=[], blocks=new Map();
  for(const raw of table.split(/\r?\n/)){
    if(!raw.trim())continue;
    let m=raw.match(/^t(\d+) (.+)$/); if(m){types.set(+m[1],m[2]);continue;}
    need(/^l\d+ .+$/.test(raw),"type row");
  }
  const type=id=>types.get(Number(id));
  let current=null,args=0,header=false;
  const local=s=>{const n=Number(s);need(Number.isInteger(n)&&n>=0&&n<locals.length,"local");return n;};
  const cn=s=>{const n=Number(s);need(Number.isInteger(n)&&n>=0&&n<constants.length,"constant");return n;};
  for(const raw of body.split(/\r?\n/)){
    if(!raw.trim())continue;
    let m=raw.match(/^bb(\d+):$/);
    if(m){const id=Number(m[1]);need(!blocks.has(id),"duplicate block");current=[];blocks.set(id,current);continue;}
    if(current!==null){m=raw.match(/^  (.+?)(?: @(\d+)\.\.(\d+))?$/);need(m,"statement");current.push({s:m[1],origin:m[2]===undefined?"unspanned":m[2]+".."+m[3]});continue;}
    if(/^types t\d+ l\d+$/.test(raw)){need(!header&&!locals.length,"type header");header=true;continue;}
    if(/^tylists(?: t\d+)+$/.test(raw)){need(header&&!locals.length,"type lists");continue;}
    m=raw.match(/^ty t(\d+) = (.+)$/);if(m){types.set(+m[1],m[2]);continue;}
    m=raw.match(/^local _(\d+): t(\d+) (return|arg \d+|binding pat\d+|temp e\d+ value)(?: mut)?$/);
    if(m){need(+m[1]===locals.length,"local order");if(!locals.length)need(m[3]==="return","return local");if(m[3].startsWith("arg ")){need(locals.length===args+1&&m[3]==="arg "+args,"arg order");args++;}locals.push({type:+m[2],kind:m[3]});continue;}
    m=raw.match(/^const c(\d+) = scalar 0x([0-9a-f]+): t(\d+)$/);
    if(m){need(+m[1]===constants.length,"constant order");constants.push({bits:parseInt(m[2],16),type:+m[3]});continue;}
    throw Error("unsupported declaration: "+raw);
  }
  need(locals.length&&blocks.size&&blocks.has(0),"missing body");
  for(let i=0;i<blocks.size;i++)need(blocks.has(i),"block numbering");
  const array=locals.findIndex(x=>/^Array\(/.test(type(x.type)));
  need(array>=0,"missing array local");
  need(/^Array\(PTy\(0\), PTy\(2\)\)$/.test(type(locals[array].type)),"not one-slot u8 array");
  const known=new Map(), scratch=locals.length+constants.length;
  const reg=s=>local(s);
  const constant=(n)=>{const c=constants[cn(n)];need(c.bits>=0&&c.bits<=255,"constant range");return c.bits;};
  const indexOf=s=>{const i=local(s);need(known.has(i),"dynamic array index");const v=known.get(i);need(v===0,"array index outside fixed address");return 0;};
  const copy=s=>{let m=s.match(/^copy _(\d+)$/);if(m)return {kind:"reg",reg:reg(m[1])};m=s.match(/^move _(\d+)$/);if(m)return {kind:"reg",reg:reg(m[1])};m=s.match(/^const c(\d+)$/);if(m)return {kind:"const",value:constant(m[1])};throw Error("unsupported operand "+s);};
  const arrayOperand=s=>{const m=s.match(/^copy _(\d+)\[_(\d+)\]$/);need(m,"array operand");need(Number(m[1])===array,"wrong array");indexOf(m[2]);return true;};
  const parsed=[];
  for(const [bid,lines] of blocks){
    const ops=[];
    for(const {s,origin} of lines){
      const o="blaze:bb"+bid+"@"+origin; let m;
      if(/^(live|dead) _\d+$/.test(s)||/^_\d+ = tuple t\d+\(\)$/.test(s)){ops.push({op:"jump",origin});continue;}
      m=s.match(/^_(\d+) = const c(\d+)$/);if(m){const d=reg(m[1]),v=constant(m[2]);known.set(d,v);ops.push({op:"constant",dst:d,literal:v,origin});continue;}
      m=s.match(/^_(\d+) = repeat\(const c(\d+), c(\d+)\)$/);if(m){need(Number(m[1])===array,"repeat destination");need(constant(m[2])===0&&constant(m[3])===1,"one-slot repeat");ops.push({op:"jump",origin});continue;}
      m=s.match(/^_(\d+) = len _(\d+)$/);if(m){need(Number(m[2])===array,"len array");known.set(reg(m[1]),1);ops.push({op:"constant",dst:reg(m[1]),literal:1,origin});continue;}
      m=s.match(/^_(\d+) = lt\(copy _(\d+), copy _(\d+)\)$/);if(m){need(known.get(reg(m[2]))===0&&known.get(reg(m[3]))===1,"bounds proof");known.set(reg(m[1]),1);ops.push({op:"jump",origin});continue;}
      m=s.match(/^assert (?:move|copy) _(\d+) == true, bounds\(copy _(\d+), copy _(\d+)\) then bb(\d+) unwind continue$/);if(m){need(known.get(reg(m[1]))===1,"bounds assertion");ops.push({op:"goto",target:Number(m[4]),origin});continue;}
      m=s.match(/^_(\d+)\[_(\d+)\] = copy _(\d+)$/);if(m){need(Number(m[1])===array,"store array");indexOf(m[2]);ops.push({op:"store",dst:0,a:reg(m[3]),origin});continue;}
      m=s.match(/^_(\d+) = checked add\(copy _(\d+)\[_(\d+)\], copy _(\d+)\)$/);if(m){need(arrayOperand(`copy _${m[2]}[_${m[3]}]`),"load array");ops.push({op:"load",dst:scratch,a:0,origin});ops.push({op:"add",dst:reg(m[1]),a:scratch,b:reg(m[4]),origin});continue;}
      m=s.match(/^assert copy _(\d+)\.1:t\d+ == false, overflow_add\(copy _(\d+)\[_(\d+)\], copy _(\d+)\) then bb(\d+) unwind continue$/);if(m){need(Number(m[2])===array,"overflow array");indexOf(m[3]);ops.push({op:"goto",target:Number(m[5]),origin});continue;}
      m=s.match(/^_(\d+) = copy _(\d+)\.0:t\d+$/);if(m){known.set(reg(m[1]),known.get(reg(m[2])));ops.push({op:"jump",phi:[[reg(m[1]),reg(m[2])]],origin});continue;}
      m=s.match(/^_(\d+) = copy _(\d+)\[_(\d+)\]$/);if(m){need(Number(m[2])===array,"load array");indexOf(m[3]);ops.push({op:"load",dst:scratch, a:0,origin});ops.push({op:"jump",phi:[[reg(m[1]),scratch]],origin});continue;}
      m=s.match(/^goto bb(\d+)$/);if(m){ops.push({op:"goto",target:Number(m[1]),origin});continue;}
      if(s==="return"){ops.push({op:"halt",origin});continue;}
      throw Error("unsupported statement: "+s);
    }
    parsed[bid]=ops;
  }
  const starts=[];let cursor=constants.length;for(let i=0;i<parsed.length;i++){starts[i]=cursor;cursor+=parsed[i].length;}
  const rows=[],origins=[];const edge=(target=0,phi=[])=>({target,phi});const row=(op,dst=0,a=0,b=0,literal=0,yes=edge(),no=edge())=>({op,dst,a,b,literal,yes,no});
  for(let i=0;i<constants.length;i++){rows.push(row("constant",locals.length+i,0,0,constants[i].bits,edge(i+1)));origins.push("blaze:constant:"+i);}
  for(let bid=0;bid<parsed.length;bid++)for(let i=0;i<parsed[bid].length;i++){
    const x=parsed[bid][i],next=edge(rows.length+1);let out;
    if(x.op==="constant")out=row("constant",x.dst,0,0,x.literal,next);
    else if(x.op==="load")out=row("load",x.dst,x.a,0,0,next);
    else if(x.op==="store")out=row("store",x.dst,x.a,0,0,next);
    else if(x.op==="add")out=row("add",x.dst,x.a,x.b,0,next);
    else if(x.op==="jump")out=row("jump",0,0,0,0,x.phi?edge(next.target,x.phi):next);
    else if(x.op==="goto")out=row("jump",0,0,0,0,edge(starts[x.target]));
    else if(x.op==="halt")out=row("halt");
    else throw Error("unreachable op");
    rows.push(out);origins.push(x.origin);
  }
  return validate({registers:scratch+1,memory:1,args,entry:0,rows,origins});
}
module.exports={lower};
