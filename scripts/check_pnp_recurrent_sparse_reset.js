'use strict';
// Johl Brown / DASHI, agent-assisted. Original sparse source/compact Cook
// physical pipeline from §§63–65. Source donors PEqualNP a4d76e17,
// Edouard Bonnet cook-levin 905f2da2; original DASHI/JMD provenance retained.
// Valid completed physical call contract only. Does not compile the nested
// MCSP verifier or a general selector; no timeout-as-NO semantics.
function resetMachine(P,C,sparseCallMachine){
 const K=sparseCallMachine(P,C),tags=K.tags, rules=new Map(K.rules);
 const ck=(x,m)=>{if(!x)throw Error(m)};
 // Valid completed calls have a contiguous scratch block after the original E;
 // B is the original compact frame's left boundary and is not overwritten.
 // The receipt is carried in finite control through the entire reset.
 const phases=["seekB","erase","back","restore"],outcomes=["A","N","I"];
 for(const a of outcomes)for(const p of phases)for(const s of tags){
   let q="r/"+a+"/"+p,z=["broken",s,0];
   const go=(v,w=s,d=0)=>["r/"+a+"/"+v,w,d];
   if(p==="seekB")z=s==="B"?go("erase","B",0):s==="I"?z:go(p,s,-1);
   if(p==="erase")z=s==="_"?go("back","_",-1):go(p,"_",1);
   if(p==="back")z=s==="E"?go("restore","E",-1):s==="_"?go(p,s,-1):z;
   if(p==="restore"){
     if(s==="I")z=["ready"+a,s,0];
     else if(/^t[01]$/.test(s))z=go(p,s[1],-1);
     else if(/^[SD][01]:/.test(s))z=go(p,"1",-1);
     else if(["v","C0","C1"].includes(s))z=go(p,"0",-1);
   }
   ck(tags.includes(z[1]),"reset alphabet");rules.set(q+"|"+s,z);
 }
 // Valid source and successfully packed call contract only: invalid input
 // reject is not routed into reset. Early compiler failure is not SAT NO.
 for(const [key,z] of K.rules)if(/^done[ANI]$/.test(z[0]))
   rules.set(key,key.startsWith("c/core:exit")?
      ["r/"+z[0].at(-1)+"/seekB",z[1],z[2]]:["compilerFault",z[1],z[2]]);
 for(const a of outcomes)rules.set("ready"+a+"|I",["s/start","I",0]);
 return {tags,rules,states:K.states+phases.length*outcomes.length,entry:"s/start"};
}
function campaign(archive,sparse,word){
 const ck=(x,m)=>{if(!x)throw Error(m)};
 let seed=71001,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 const P=sparse.sparseFrameMachine();
 let fixtures=0,calls=0,sourceBits=0,maxSteps=0,maxReset=0,maxExtent=0,counts={readyA:0,readyN:0,readyI:0};
 let maxStates=0,maxRules=0;
 for(let k=0;k<6;k++){
   const tab=Array.from({length:3},()=>Array.from({length:3},()=>rnd(6)===0?null:[rnd(3),rnd(3),rnd(3)-1]));
   const M={states:3,alphabet:3,zero:k%3,one:(k+1)%3,blank:(k+2)%3,initial:rnd(3),accept:rnd(3),step:(i,j)=>tab[i][j]};
   const c=1+k%2,d=k%2,C=archive.canonicalStandardCall(M,c,d),K=resetMachine(P,C,sparse.sparseCallMachine);
   maxStates=Math.max(maxStates,K.states);maxRules=Math.max(maxRules,K.rules.size);
   for(let t=0;t<12;t++){
     let names=Array.from({length:1+rnd(3)},(_,i)=>Array.from({length:t<8?i:40+i},()=>rnd(2)));
     for(const a of names)if(a.length)a[a.length-1]=1;
     const F=Array.from({length:rnd(4)},()=>Array.from({length:rnd(3)},()=>({sign:rnd(2),digits:names[rnd(names.length)]})));
     const w=word.encode(F),r=word.compact(w),bits=archive.originalCookFoldBits(r.out),T=c*(bits.length+1)**d;
     const sim=new Map(bits.map((v,i)=>[i,v?M.one:M.zero]));let q=M.initial,h=0,valid=true;
     for(let i=0;i<T;i++){const z=tab[q][sim.get(h)??M.blank];if(!z){valid=false;break}q=z[0];sim.set(h,z[1]);h+=z[2]}
     const want=!valid?"readyI":q===M.accept?"readyA":"readyN";
     // Nonlocal prefix is deliberately nonempty and never read or modified.
     const start=13, end=start+w.length+1, tape=new Map([[start-1,"OUTSIDE"],[start,"I"],...w.map((v,i)=>[start+i+1,String(v)]),[end,"E"]]);
     let state=K.entry,head=start,steps=0,reset=0,extent=end,round=0,resetCost=null;
     // Two recurrent calls on the same literal tape. No host serialization
     // or tape initialization between calls; ready states dispatch to entry.
     while(round<2){
       ck(head>=start&&steps<10000000,"physical bound "+state);
       if(/^ready[ANI]$/.test(state)){
         ck(state===want&&head===start,"receipt and home");
         ck(tape.get(start-1)==="OUTSIDE"&&tape.get(end)==="E","boundary preservation");
         ck(w.every((v,i)=>tape.get(start+i+1)===String(v)),"exact raw source reset");
         ck([...tape].every(([p,s])=>p<=end||s==="_"),"all scratch retired");
         ck(reset===resetCost&&reset<=4*(extent-start+2),"exact linear reset cost");
         calls++;counts[state]++;sourceBits+=w.length;maxReset=Math.max(maxReset,reset);round++;
         if(round===2)break;
         // Direct finite-control dispatch: preserve tape and head.
         reset=0;resetCost=null;
       }
       if(state.startsWith("r/")&&reset===0){
         const B=end+1;let R=B;while((tape.get(R)??"_")!=="_")R++;
         ck(head>=B&&head<=R&&[...tape].every(([p,s])=>p<R||s==="_"),"completed contiguous frame");
         resetCost=head-B+2*(R-B)+w.length+4;
       }
       const z=K.rules.get(state+"|"+(tape.get(head)??"_"));ck(z&&z[0]!=="broken"&&z[0]!=="reject"&&z[0]!=="compilerFault","valid call "+state+" "+head);
       if(state.startsWith("r/"))reset++;
       tape.set(head,z[1]);state=z[0];head+=z[2];steps++;extent=Math.max(extent,head);
     }
     fixtures++;maxSteps=Math.max(maxSteps,steps);maxExtent=Math.max(maxExtent,extent-start);
   }
 }
 return {fixtures,calls,sourceBits,counts,maxSteps,maxReset,maxExtent,maxStates,maxRules};
}
module.exports={resetMachine,campaign};
if(require.main===module)console.log(JSON.stringify(campaign(require('./check_pnp_terminal_archive_compiler.js'),require('./check_pnp_terminal_sparse_frame_physical.js'),require('./check_pnp_terminal_pequalnp_sparse_word.js'))));
