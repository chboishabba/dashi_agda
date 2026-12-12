// Source-driven table parity; finite evidence, not Lean or Agda acceptance.
// Run node scripts/check_hyperfabric_cryptids_20261202.js from repo root.
const fs = require("node:fs");
function audit(raw,generated,name,n,limit){
  const fail=m=>{throw Error(name+": "+m)};
  const table=raw.trim().split(/\r?\n/).map(line=>line.trim().split(/\s+/).map(s=>{if(s==="---")return null;const m=/^([01])([LR])(\d+)$/.exec(s);if(!m)fail("invalid token");return [+m[1],m[2],+m[3]]}));
  if(table.length!==n||table.some(row=>row.length!==2||row.some(t=>t&&t[2]>=n)))fail("table shape");
  if(generated){const region=generated.split(name+" =\n")[1].split("\n  []")[0];const rows=region.trim().split("\n").map(s=>{const tokens=s.match(/nothing|\(just \(TM\.standard-transition \d+ T\.(?:pos|zer) L\.move(?:Left|Right)\)\)/g);if(tokens.length!==3||tokens[0]!=="nothing")fail("extra trit");return tokens.slice(1).map(t=>{if(t==="nothing")return null;let m=/transition (\d+) T\.(pos|zer) L\.move(Left|Right)/.exec(t);return [m[2]==="pos"?1:0,m[3]==="Left"?"L":"R",+m[1]]})});if(JSON.stringify(rows)!==JSON.stringify(table))fail("Agda table mismatch")}
  let sparse=new Set(),q=0,h=0,l=[],r=[],scan=0,zq=0,zh=0,steps=0,checks=0,stopped=false;
  const full=()=>{let z=new Set();if(scan)z.add(zh);for(let i=0;i<l.length;i++)if(l[l.length-1-i])z.add(zh-1-i);for(let i=0;i<r.length;i++)if(r[r.length-1-i])z.add(zh+1+i);if(z.size!==sparse.size||[...z].some(x=>!sparse.has(x)))fail("full tape");checks++};
  for(let t=0;t<limit;t++){const a=sparse.has(h)?1:0;if(q!==zq||h!==zh||a!==scan)fail("local state");const x=table[q][a],y=table[zq][scan];if(!x||!y){if(x!==y)fail("stop mismatch");stopped=true;break}const [b,d,j]=x;if(b)sparse.add(h);else sparse.delete(h);h+=d==="L"?-1:1;q=j;const [zb,zd,zj]=y;if(zd==="L"){r.push(zb);scan=l.pop()??0;zh--}else{l.push(zb);scan=r.pop()??0;zh++}zq=zj;steps++;if((t&1023)===0)full()}
  full();return {name,states:n,defined:table.flat().filter(Boolean).length,steps,fullTapeChecks:checks,stopped,ones:sparse.size,state:q,head:h};
}
const src=fs.readFileSync("DASHI/ComputerScience/HyperfabricCryptidsMachineWeldExact.agda","utf8");
const results=[
audit(fs.readFileSync("vendor/cryptids/goldbach_21.machine.txt","utf8"),src,"goldbach21",21,250000),
audit(fs.readFileSync("vendor/cryptids/riemann_95.machine.txt","utf8"),src,"riemann95",95,250000),
audit("0R0 1R0\n",null,"growing-blank",1,10000),
audit("--- ---\n",null,"immediate-halt",1,5)];
if(results[2].stopped||!results[3].stopped)throw Error("controls");
console.log(JSON.stringify(results,null,2));
