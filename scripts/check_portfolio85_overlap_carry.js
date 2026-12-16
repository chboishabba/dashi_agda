// Johl Brown / DASHI, ChatGPT-assisted. Jose Brox project CP087-O, O2-O8, source blob d0378581e128f7c07ef249701857caf06e737fdb. New canonical low-block carry functional and strict composition crosswalk. Exact integer group algebra coordinates, not syntomic computation.
function suite(){
 const ok=(b,m)=>{if(!b)throw Error(m)},sum=x=>x.reduce((s,v)=>s+v,0),q=(u,h)=>Array.from({length:h},(_,j)=>u.reduce((s,x,i)=>s+(i%h===j?x:0),0)),carry=(u,h)=>-u.reduce((s,x,i)=>s+Math.floor(i/h)*x,0);
 function inv(u){ok(sum(u)===0,"augmentation");let s=0;return u.map(x=>s+=x)}
 function diff(v){return v.map((x,i)=>x-v[(i+v.length-1)%v.length])}
 let counts={vectors:0,exactMaps:0,composition:0,extensionBasis:0,nonzeroWild:0,negativeControls:0};let seed=85369,rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let [G,h,l] of [[9,3,1],[27,9,3],[81,27,9],[25,5,1],[125,25,5],[125,5,1],[64,16,4],[18,6,3]]){for(let k=0;k<400;k++){let u=Array.from({length:G},()=>rng(15)-7);u[G-1]-=sum(u);let v=inv(u),uh=q(u,h),vh=inv(uh),vg=q(v,h),c=carry(u,h);ok(diff(v).every((x,i)=>x===u[i]),"canonical lift");ok(vg.every((x,i)=>x===vh[i]+c),"exact norm component");ok(q(uh,l).every((x,i)=>x===q(u,l)[i]),"quotient");ok(carry(u,l)===(h/l)*c+carry(uh,l),"composition");counts.vectors++;counts.exactMaps++;counts.composition++}
 for(let i=0;i<h;i++)for(let a=1;a<G/h;a++){let u=Array(G).fill(0);u[i]=1;u[i+a*h]=-1;ok(q(u,h).every(x=>x===0),"kernel");let v=q(inv(u),h);ok(v.every(x=>x===a)&&carry(u,h)===a,"extension basis");counts.extensionBasis++;if(a===1&&h%5===0){ok(carry(u,h)%5!==0,"wild extension");counts.nonzeroWild++}}
 }
 // Separate homology maps see zero on kernel of H0, while original phase lift returns norm.
 let u=[1,0,0,0,0,-1,...Array(19).fill(0)];ok(q(u,5).every(x=>x===0)&&carry(u,5)===1,"CP087 O6/O8");counts.negativeControls++;
 return counts
}
console.log(JSON.stringify(suite(),null,2));
