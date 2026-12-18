// Johl Brown / DASHI, ChatGPT-assisted. Literal source serialization
// checker for the existing canonical quadratic-window Lean receiver.
// This checks source values and actual JS certificate semantics, not
// Lean proof elaboration or kernel acceptance.
function audit(data,receiver,formal,replay,old){
 const a=receiver(data),rows=[...formal.matchAll(/!\[(-?\d+(?:,-?\d+){7})\]/g)].map(m=>m[1].split(",").map(BigInt));
 if(rows.length!==240||rows.some((row,i)=>row.some((x,j)=>!a.eq(a.q(x),a.roots[i][j]))))throw Error("root ordering mismatch");
 const matches=line=>[...line.matchAll(/⟨\((-?\d+) : ℚ\) \/ (\d+), \((-?\d+) : ℚ\) \/ (\d+)⟩/g)].map(m=>a.q(BigInt(m[1])*BigInt(m[4]),BigInt(m[3])*BigInt(m[2]),BigInt(m[2])*BigInt(m[4])));
 const equal=(a1,b)=>a1.length===b.length&&a1.every((x,i)=>a.eq(x,b[i]));
 let triples=0,indices=0,certs=0;
 for(const [i,c] of old.receipts.entries()){
  const line=prefix=>replay.split("\n").find(l=>l.startsWith(prefix));
  const v=c.y.map(t=>a.q(...t));if(!equal(matches(line(`def receipt${i}Y :`)),v))throw Error("Y "+i);triples+=8;
  const cert={kind:c.kind};
  if(c.lift){cert.lift=c.lift.map(t=>a.q(...t));if(!equal(matches(line(`def receipt${i}U :`)),cert.lift))throw Error("U "+i);triples+=8}
  if(c.margin){cert.margin=a.q(...c.margin);const start=replay.indexOf(`theorem receipt${i} :`),th=replay.slice(start,start+900).split("\n\n")[0];if(!matches(th).some(t=>a.eq(t,cert.margin)))throw Error("margin "+i);triples++}
  if(c.weights){cert.weights=new Map(c.weights.map(([j,t])=>[j,a.q(...t)]));const rline=line(`def receipt${i}R :`),j=[...rline.matchAll(/!\[([0-9, ]+)\]/g)][0][1].split(",").map(Number);
   if(j.join(",")!==c.weights.map(w=>w[0]).join(","))throw Error("root indices "+i);
   if(!equal(matches(line(`def receipt${i}W :`)),[...cert.weights.values()]))throw Error("W "+i);indices+=j.length;triples+=j.length}
  a.verify(v,cert);certs++;
 }
 return {rootRows:rows.length,rootCoordinates:rows.length*8,fieldTriples:triples,supportIndices:indices,certificates:certs};
}
module.exports={audit};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path"),read=p=>fs.readFileSync(path.join(__dirname,"..",p),"utf8");
 console.log(JSON.stringify(audit(JSON.parse(read("outputs/e8_elser_sloane_window_exact_receipt.json")),require("./e8_literal_window_receiver.cjs").receiver,read("proofs/lean/T5E8WindowQuadraticCertificate.lean"),read("proofs/lean/T5E8WindowReceiptReplay.lean"),JSON.parse(read("Docs/receipts/E8LiteralWindowThreeWay20261207.json"))),null,2));
}
