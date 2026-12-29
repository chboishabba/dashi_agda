// Johl Brown / DASHI, ChatGPT-assisted. Arithmetic branch 41476aa8 actual f_T relation and PD obstruction; Brox CP087-O original monic orders; classical divided powers. Iterated integral coefficient classification on one retained relation, not a filtered prismatic equivalence.
function suite(){
 const ok=(b,m)=>{if(!b)throw Error(m)},v=(x,p)=>{if(x===0n)return Infinity;let n=0;while(x%p===0n){x/=p;n++}return n},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},pow=(a,b)=>a**BigInt(b);
 let stats={charts:0,coefficients:0,actualP5:0,obstructedIterates:0,cutoffInvisible:0,quotientChecks:0,unitControls:0,actualExamples:[]};
 for(let p0 of [2,3,5,7,11])for(let r=1;r<=5;r++)for(let N of [2,3,4,6,8])for(let J of [2,3,5,6,8,12,20,35,65]){
  let p=BigInt(p0),q=pow(p,r),mod=pow(p,N),co=1n,norm=1n,nonzero=[],bad=[];
  for(let j=1;j<J;j++){let jj=BigInt(j);co*=q-jj+1n;if(j>1)norm*=q-jj+1n;ok(co===q*norm,"canonical normalized coefficient");
   // Independent coefficient identity via binomial recursion in ordinary powers.
   let bin=1n,fac=1n;for(let i=1;i<=j;i++){bin=bin*(q-BigInt(i)+1n)/BigInt(i);fac*=BigInt(i)}ok(bin*fac===co,"binomial PD coefficient");
   let ideal=gcd(jj,mod),scaled=gcd(q*jj,mod);let a=norm%ideal!==0n,b=co%scaled!==0n;
   if(a)nonzero.push(j);if(b)bad.push(j);if(a){ok((p*norm)%ideal===0n,"exact order p");stats.unitControls++}
   let expected=j<=Number(q)&&(j===p0||(p0===2&&j===4))&&v(norm,p)<Math.min(v(jj,p),N);
   ok(a===expected,"classification");
   if(r<N)ok(b===(j<=Number(q)&&(j===p0||(p0===2&&j===4))&&r+v(norm,p)<Math.min(r+v(jj,p),N)),"scaled obstruction classification");
   stats.coefficients++;stats.quotientChecks+=2;
  }
  if(p0===5){stats.actualP5++;if(r<N&&J>=6){ok(bad.includes(5),"actual monic relation persistent");stats.obstructedIterates++}if(J<=5){ok(!nonzero.length&&!bad.length,"cutoff loses class");stats.cutoffInvisible++}}
  if(p0===5&&N===3&&J===6)stats.actualExamples.push({r,normalized:nonzero,scaled:bad});
  stats.charts++;
 }
 return stats
}
console.log(JSON.stringify(suite(),null,2));
