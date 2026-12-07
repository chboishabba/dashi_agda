// Johl Brown / DASHI. Replay and adversarially corrupt actual serialized receipts.
const fs=require('node:fs'),path=require('node:path');
const {receiver}=require('./e8_literal_window_receiver.cjs');
const audit=function audit(data,receipt,receiver){
 const a=receiver(data),ok=(b,m)=>{if(!b)throw Error(m)},tests=receipt.receipts,clone=x=>JSON.parse(JSON.stringify(x));let accepted=0,rejected=0;
 for(const {label,y,...c} of tests){ok(a.verifySerialized(y,c),label);accepted++}
 const interior=tests.find(t=>t.kind==="interior"),boundary=tests.find(t=>t.kind==="boundary"),outside=tests.find(t=>t.kind==="outside");
 function reject(label,t,edit){const {label:_,y,...c}=clone(t);edit(y,c);let r=false;try{a.verifySerialized(y,c)}catch(e){r=true}ok(r,label);rejected++}
 reject("trailing coordinate",interior,(y,c)=>y.push(["0","0","1"]));
 reject("short vector",interior,(y,c)=>y.pop());
 reject("trailing lift",interior,(y,c)=>c.lift.push(["0","0","1"]));
 reject("noncanonical zero",interior,(y,c)=>y[0]=["0","0","2"]);
 reject("negative denominator",interior,(y,c)=>y[0]=["0","0","-1"]);
 reject("leading zeros",interior,(y,c)=>y[0]=["00","0","1"]);
 reject("wrong margin",interior,(y,c)=>c.margin=["0","0","1"]);
 reject("mixed classification",interior,(y,c)=>c.weights=[]);
 reject("duplicate index",boundary,(y,c)=>c.weights.push(c.weights[0]));
 reject("out of range root",outside,(y,c)=>c.weights[0][0]=240);
 reject("negative mass",outside,(y,c)=>c.weights[0][1]=["-1","0","1"]);
 reject("zero support",outside,(y,c)=>c.weights=[]);
 reject("wrong point",outside,(y,c)=>{for(let i=0;i<8;i++)y[i]=["0","0","1"]});
 reject("boundary as outside",boundary,(y,c)=>{c.kind="outside";delete c.lift});
 reject("outside as boundary",outside,(y,c)=>{c.kind="boundary";c.lift=y});
 return {serializedReceipts:accepted,rejectedMalformedOrFalse:rejected,scope:"actual committed serialized receipts; exact arithmetic verifier, no prover kernel"};
};
if(require.main===module)console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(path.join(__dirname,'../outputs/e8_elser_sloane_window_exact_receipt.json'),'utf8')),JSON.parse(fs.readFileSync(path.join(__dirname,'../Docs/receipts/E8LiteralWindowThreeWay20261207.json'),'utf8')),receiver),null,2));
module.exports={audit};
