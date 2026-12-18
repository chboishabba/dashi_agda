'use strict';
// Johl Brown / DASHI, ChatGPT assisted. Original palette interception and independent certificate controls.
function cohort(G,K,P,Q,R,A,M,H,T){
 const stats={cases:0,routes:{},status:{},baseline:{},work:0,baseWork:0,maxWork:0,points:0,certs:0,prior:{},cells:0,baseCells:0},calls=[];
 const wrapped={...M,affineFlatSolve(n,F,limit,...args){
  const q=M.affineFlatSolve(n,F,limit,...args),caps={work:limit,cells:5e6,width:8,coarse:4,gaussEquations:3};
  const S=K.compile(n,F,limit),base=S.status==="SYSTEM"?K.hyperfabricSource(S,{...caps,work:limit-S.work,goal:"witness"}):{status:"UNKNOWN",work:0,cells:0};
  const a=G.portfolio(n,F,K,P,Q,R,caps);let yes=false;
  for(let j=0;j<2**n;j++){stats.points++;if(F.every(c=>c.some(l=>Boolean(j>>Math.abs(l)-1&1)===(l>0))))yes=true}
  if(a.status!=="UNKNOWN"&&(a.status==="WITNESS")!==yes)throw Error("portfolio oracle");
  if(base.status!=="UNKNOWN"&&(base.status==="WITNESS")!==yes)throw Error("baseline oracle");
  if(a.work>limit||a.cells>caps.cells)throw Error("budget");
  stats.cases++;stats.routes[a.route]=(stats.routes[a.route]??0)+1;stats.status[a.status]=(stats.status[a.status]??0)+1;
  stats.baseline[base.status]=(stats.baseline[base.status]??0)+1;stats.prior[q.status]=(stats.prior[q.status]??0)+1;
  stats.work+=a.work;stats.baseWork+=base.work+S.work;stats.cells+=a.cells;stats.baseCells+=base.cells;
  stats.maxWork=Math.max(stats.maxWork,a.work);stats.certs+=+(a.verification==="VERIFIED_EMPTY");
  calls.push({n,clauses:F.length,expected:yes?"WITNESS":"EMPTY",status:a.status,route:a.route,work:a.work,baseWork:base.work+S.work,cells:a.cells,baseCells:base.cells,limit,contraction:a.contraction,verification:a.verification});return q;
 }};
 const wrap={...A,paletteAcquire(n,F,caps,M0,O){const a=A.paletteAcquire(n,F,caps,M0,O);if(caps.secondAnchor!==false&&a.status==="UNKNOWN")A.paletteAcquire(n,F,{...caps,affineResidual:true},wrapped,O);return a}};
 const base=T.campaign(wrap,M,H);if(stats.cases!==48)throw Error("cohort size");
 return {stats,base,calls};
}

function certificateCampaign(G){
 let seed=369117,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n,stats={cases:0,points:0,witness:0,empty:0,unknown:0,verifiedEmpty:0,verifiedResidual:0};
 for(let n=1;n<=8;n++)for(let j=0;j<50;j++){
  const H=Array.from({length:rnd(7)},()=>Array.from({length:n},()=>rnd(3))),a=G.certifiedContract(H,n),v=G.replay(H,n,a.steps);
  let want=false;for(let t=0;t<2**n;t++){stats.points++;let x=Array.from({length:n},(_,i)=>1+(t>>i&1));if(H.every(r=>r.reduce((s,b,i)=>s+b*x[i],0)%3===0))want=true}
  if(a.status==="WITNESS"){if(!want||!a.word.every(x=>x===1||x===2)||!H.every(r=>r.reduce((s,b,i)=>s+b*a.word[i],0)%3===0))throw Error("witness oracle");stats.witness++}
  else if(a.status==="EMPTY"){if(want||v.status!=="VERIFIED_EMPTY")throw Error("negative oracle/replay");stats.empty++;stats.verifiedEmpty++}
  else {stats.unknown++;if(a.reason==="fixed point"){if(v.status!=="VERIFIED_RESIDUAL")throw Error("residual replay");stats.verifiedResidual++;for(let t=0;t<2**n;t++){let x=Array.from({length:n},(_,i)=>1+(t>>i&1)),sat=rows=>rows.every(r=>r.reduce((s,b,i)=>s+b*x[i],0)%3===0);if(sat(H)!==sat(v.rows))throw Error("residual preservation")}}}
  stats.cases++;
 }
 let L=[[1,0,2,0,1],[1,2,0,2,1],[1,2,2,2,2],[0,1,2,2,1],[1,1,2,0,2],[1,0,1,2,1],[1,2,1,0,0]],H=L.map((v,i)=>[...v,...L.map((_,j)=>i===j?2:0)]);
 let a=G.certifiedContract(H,12),v=G.replay(H,12,a.steps);
 if(v.status!=="VERIFIED_EMPTY")throw Error("fixture");
 const mutations=[
  s=>s[0].cuts[0].coeff[0]=(s[0].cuts[0].coeff[0]+1)%3,
  s=>s[0].cuts[0].row[0]=(s[0].cuts[0].row[0]+1)%3,
  s=>s[0].chart.pivots[0].coeff[0]=(s[0].chart.pivots[0].coeff[0]+1)%3,
  s=>s[0].chart.B[0][0]=(s[0].chart.B[0][0]+1)%3,
  s=>s[0].end="zero"
 ];
 for(let mutate of mutations){let s=JSON.parse(JSON.stringify(a.steps));mutate(s);if(G.replay(H,12,s).status!=="REJECTED")throw Error("tamper accepted")}
 return {...stats,tamperRejected:mutations.length,fixture:{work:a.work,cells:a.cells,replayWork:v.work,replayCells:v.cells}};
}
module.exports={cohort,certificateCampaign};
if(require.main===module){const names=['check_pnp_certified_anchor_portfolio_20261208.js','check_pnp_f3_functional_motif_20261208.js','check_pnp_projective_column_witness_20261208.js','check_pnp_simultaneous_quadratic_fibre_20261208.js','check_pnp_quadratic_row_span_20261208.js','check_pnp_palette_language_20261208.js','check_pnp_mixed_source_certificate_20261129.js','pnp_renamable_horn_20261208.js','check_pnp_second_anchor_20261208.js'];const args=names.map(n=>require('./'+n));console.log(JSON.stringify({certificates:certificateCampaign(args[0]),cohort:cohort(...args)},null,2));}
