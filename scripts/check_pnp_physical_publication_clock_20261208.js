'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Existing physical transition owners; exact local clock formula controls.
function campaign(P,R,S,T,A){
 const ck=(x,m)=>{if(!x)throw Error(m)},rows=[],sym=i=>["G","A","u","e","o"][i%5];
 function run(delta,q,tape,h,terms,obs=null){let t=0;while(!terms.includes(q)){ck(h>=0&&t<1e7,"run "+q);if(obs)obs(q);let z=delta(q,tape[h]??"_");ck(z,"row");tape[h]=z[1];q=z[0];h+=z[2];t++}return {q,h,t}}
 let overlaps=0;
 for(let a of [0,3,9])for(let hg of [3,7,13])for(let og of [2,5,11])for(let m of [0,1,2,7,16]){
  let h=a+hg,o=h+og,z=o+m+1,word=Array.from({length:m},(_,i)=>sym(i)),tape=Array(z+1).fill("filler");tape[a]="Q/AH";tape[h]="H";tape[o]="O";word.forEach((s,i)=>tape[o+1+i]=s);tape[z]="Z";
  let K=P.retirement(),r=run(K.delta,K.entry,tape,h,["DONE","FAULT"]);
  if(m+1>=o-a){ck(r.q==="FAULT","overlap");overlaps++;continue}
  let expected=o-h+(2*m+5)*(o-a)+2*m+3;
  ck(r.q==="DONE"&&r.t===expected&&r.h===a&&JSON.stringify(tape.slice(a,a+m+2))===JSON.stringify(["Q/inc",...word,"Q/incEnd"])&&tape.slice(a+m+2).every(x=>x==="_")&&tape.slice(0,a).every(x=>x==="filler"),"retire "+JSON.stringify({r,expected,a,h,o,m}));
  rows.push({kind:"retire",a,h,o,m,steps:r.t,expected})
 }
 const F={entry:"stub",controlStates:["stub"],delta(q,s){return ["DONE",s,0]}},alphabet=["H","Q/inc","Q/incEnd","filler",..."G A R N u e o".split(" ")];
 for(let n=1;n<=7;n++)for(let s of [0,1,3])for(let oldSize of [2,7,13])for(let m of [0,2,9])for(let address of [0,2**n-1,2**n-2]){
  let bits=Array.from({length:n},(_,i)=>address>>i&1),base=["W/H",...bits.map(b=>"W/"+b),"W/e",...Array(s).fill("W/S"),"W/e","W/old",...Array(oldSize).fill("W/c:o"),"W/end"],a=base.indexOf("W/old"),p=base.length,word=Array.from({length:m},(_,i)=>sym(i)),tape=[...base,"W/sourceHome",...word,"Q/incEnd"].map(x=>"D:"+x),K=R.local(F,["H"],alphabet,s);
  let r=run((q,v)=>K.delta(q,v,0),"commitLeft",tape,p-1,["done","unknown"]);let j=bits.indexOf(0)+1,carry=j?2*j:2*n+2,expected=(2*m+4)*(p-a)+p+2*m+2+carry;
  ck(r.q==="done"&&r.t===expected&&r.h===0&&tape[0]===(j?"D:W/H":"D:W/full")&&JSON.stringify(tape.slice(1,n+1))===JSON.stringify(Array.from({length:n},(_,i)=>"D:W/"+((address+1)>>i&1)))&&JSON.stringify(tape.slice(a,a+m+2))===JSON.stringify(["D:W/old",...word.map(x=>"D:W/c:"+x),"D:W/end"])&&tape.slice(a+m+2).every(x=>x==="_"),"commit "+JSON.stringify({n,s,oldSize,m,address,r,expected}));
  rows.push({kind:"commit",n,s,oldSize,m,address,a,p,steps:r.t,expected})
 }
 const selector=[];
 for(let relation=0;relation<16;relation++){
  const M={states:33,alphabet:3,blank:2,zero:0,one:1,initial:0,accept:31,step(q,a){if(q>=31)return [q,a,0];if(a===2)return null;if(q<7)return [2*q+1+a,a,1];if(q<15){let w=2*(q-7)+a,e0=w>>3&1,b0=w>>2&1,e1=w>>1&1,b1=w&1,yes=false;for(let z=0;z<4;z++)if((relation>>z&1)&&(!e0||b0===(z>>1&1))&&(!e1||b1===(z&1)))yes=true;return [yes?31:32,a,0]}return null}};
  let C=A.canonicalStandardCall(M,4,0),P=T.templateMachine(C,0),K=S.selectorMachine(P),W={width:4,bits:Array.from({length:4},(_,i)=>({i,neg:false}))},raw=T.frame(W,0n),tape=raw.map((x,i)=>x+"@"+([1,3].includes(i)?"U":"-")),segments=[];
  let z=run((q,s)=>K.rules.get(q+"|"+(s==="_"?"_@-":s)),K.entry,tape,0,["WITNESS","EMPTY","FAULT","UNKNOWN"],q=>{if(/^ready[ANI]$/.test(q))segments.push(0);if(/^(ready[ANI]|check\/|final\/|backNext$|next$|zeroTrial$|backCall$)/.test(q))segments[segments.length-1]++});
  ck(z.q===(relation?"WITNESS":"EMPTY")&&segments.length===(relation?3:1)&&segments.every(v=>v<=28)&&tape.slice(raw.length).every(x=>x===undefined||x==="_@-"||x==="_"),"selector");
  selector.push({relation,calls:segments.length,overhead:segments.reduce((a,b)=>a+b,0),segments,steps:z.t})
 }
 return {retirement:rows.filter(r=>r.kind==="retire").length,commit:rows.filter(r=>r.kind==="commit").length,overlaps,overlappingCommits:rows.filter(r=>r.kind==="commit"&&r.m+1>=r.p-r.a).length,selectorCases:selector.length,steps:rows.reduce((s,r)=>s+r.steps,0)+selector.reduce((s,r)=>s+r.steps,0),selector,rows}
}
module.exports={campaign};
if(require.main===module)console.log(JSON.stringify(campaign(...["check_pnp_physical_archive_publish_bridge.js","check_pnp_physical_archive_recurrent_bridge.js","check_pnp_physical_guarded_selector.js","check_pnp_physical_mismatch_template.js","check_pnp_terminal_archive_compiler.js"].map(n=>require('./'+n))),null,2));
