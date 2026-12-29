// DASHI extension: conditional harmonic identifiability diagnostic, not physical driver proof.
// Johl Brown / DASHI; GPT-6.2 assisted implementation. 2026-12-13.
// Classical floating-mean harmonic regression: Zechmeister & Kuerster (2009),
// DOI 10.1051/0004-6361:200811296; VanderPlas (2018), DOI 10.3847/1538-4365/aab766.
// External hypothesis: Nicolas Spicocchi, https://www.instagram.com/reel/DgwX_BNtEzZ/
// Physical prior: Lei et al. 2008, DOI 10.1029/2008GL033875.
// No data in this file. All selftest data synthetic. Columns must share same original timestamps.
// Unique reductions are descriptive, not p-values or causal effects. Supply actual driver columns;
// nominal sinusoids are candidate clocks only. Rank-deficient designs refuse.
function fit(t,y,columns){
 const n=t.length;if(n!==y.length||n<12||columns.some(c=>c.length!==n)||t.some((v,i)=>!Number.isFinite(v)||(i>0&&v<=t[i-1]))||y.some(v=>!Number.isFinite(v)))throw Error("invalid ordered finite observations");
 const q=[], coef=[];let residual=y.slice();
 for(const c of [t.map(()=>1),...columns]){
 if(c.some(v=>!Number.isFinite(v)))throw Error("nonfinite driver");
 let u=c.slice();for(const z of q){const d=u.reduce((s,v,i)=>s+v*z[i],0);u=u.map((v,i)=>v-d*z[i]);}
 const norm=Math.hypot(...u);if(norm<1e-9*Math.max(1,Math.hypot(...c)))throw Error("unidentifiable columns");
 u=u.map(v=>v/norm);q.push(u);const a=residual.reduce((s,v,i)=>s+v*u[i],0);coef.push(a);residual=residual.map((v,i)=>v-a*u[i]);
 }
 return residual.reduce((s,v)=>s+v*v,0);
}
function harmonic(t,p){return [t.map(v=>Math.cos(2*Math.PI*v/p)),t.map(v=>Math.sin(2*Math.PI*v/p))];}
function compare(t,y,solar,lunar,controls=[]){
 const base=fit(t,y,controls),s=fit(t,y,[...controls,...solar]),l=fit(t,y,[...controls,...lunar]),both=fit(t,y,[...controls,...solar,...lunar]);
 return {base,solarOnly:s,lunarOnly:l,both,solarUnique:l-both,lunarUnique:s-both};
}
function selftest(){
 const t=Array.from({length:365},(_,i)=>i).filter(i=>i%7!==0),s=harmonic(t,8.8),l=harmonic(t,29.53059/3),c=[t.map(v=>v/365)];
 const synth=(a,b)=>t.map((v,i)=>7.8+0.2*c[0][i]+a*s[0][i]+b*l[1][i]);
 const a=compare(t,synth(1,0),s,l,c),b=compare(t,synth(0,1),s,l,c),m=compare(t,synth(1,0.5),s,l,c);
 if(!(a.solarUnique>100&&Math.abs(a.lunarUnique)<1e-9&&b.lunarUnique>100&&Math.abs(b.solarUnique)<1e-9&&m.solarUnique>100&&m.lunarUnique>30&&m.both<1e-9))throw Error("separation failure");
 let refused=false;try{compare(t,synth(1,0),s,s,c)}catch(e){refused=true}if(!refused)throw Error("alias accepted");
 return {synthetic:true,solar:a,lunar:b,mixed:m,aliasRefused:refused};
}
export {fit,harmonic,compare,selftest};
console.log(JSON.stringify(selftest(),null,2));
