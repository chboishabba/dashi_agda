// Johl Brown / DASHI: original 243+antipodal-five chart symmetry audit.
// Prior art: Conway--Sloane tetracode; Laurent Manivel, J Algebra 304 (2006), 457--486, doi:10.1016/j.jalgebra.2006.04.029.
// The character grading and E6+A2 branching are classical; chart-specific tests are DASHI integration.
// Read actual matrix/generators from the pinned repository donor. No CI.
const fs=require('node:fs'),path=require('node:path');
function phaseAudit(source){
 const ok=(x,m)=>{if(!x)throw Error(m)},mod=x=>(x%3+3)%3,key=x=>x.join(","),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),prod=n=>n===0?[[]]:prod(n-1).flatMap(x=>[0,1,2].map(t=>[...x,t]));
 const G1=source.match(/G1 = \(([^)]+)\)/)[1].split(",").map(Number),G2=source.match(/G2 = \(([^)]+)\)/)[1].split(",").map(Number);
 const M=[...source.match(/M = \(\n([\s\S]*?)\n\)/)[1].matchAll(/\(([^)]+)\)/g)].map(m=>m[1].split(",").map(Number));
 const small=[];for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)small.push([a,b]);const norm=([a,b])=>a*a-a*b+b*b,res=([a,b])=>mod(a+b);
 const units=small.filter(z=>norm(z)===1&&res(z)===1),axial=small.filter(z=>norm(z)===3&&res(z)===0&&(z[0]>0||z[0]===0&&z[1]>0)),dirs=prod(2).filter(z=>z.find(x=>x!==0)===1);
 const rows=[],idx=new Map();
 for(const x of prod(5)){const t=x[4],[u,v,a,b]=x.slice(0,4).map(y=>mod(y-t));if(!u&&!v&&!a&&!b)continue;
 const c=G1.map((g,i)=>mod(u*g+v*G2[i]));let z=Array.from({length:4},()=>[0,0]);
 if(u||v){let j=0;for(let i=0;i<4;i++)if(c[i]){let s=c[i]===1?1:-1;z[i]=units[mod(s*[a,b,t][j++])].map(q=>s*q)}}
 else{let s=(a||b)===1?1:-1;let d=dirs.findIndex(q=>key(q)===key([mod(s*a),mod(s*b)]));z[d]=axial[mod(s*t)].map(q=>s*q)}
 const r=M.map(row=>{let n=dot(row,z.flat());ok(n%3===0,"division");return n/3});
 idx.set(key(x),rows.length);rows.push({x,r,g:[u,v],z,c});}
 ok(rows.length===240&&new Set(rows.map(q=>key(q.r))).size===240,"root count");
 const counts=prod(2).map(g=>rows.filter(q=>key(q.g)===key(g)).length+(g.every(v=>v===0)?8:0));ok(counts[0]===32&&counts.slice(1).every(n=>n===27),"grade mult");
 let chars=[];for(const p of prod(2)){let m=[0,0,0];prod(2).forEach((g,i)=>m[mod(dot(p,g))]+=counts[i]);ok(p.every(v=>!v)?m[0]===248&&m[1]===0&&m[2]===0:m[0]===86&&m[1]===81&&m[2]===81,"character");chars.push({p,m,trace:[m[0]-m[2],m[1]-m[2]]})}
 let lines=[];for(const p of dirs){let fixed=rows.filter(q=>mod(dot(p,q.g))===0);ok(fixed.length===78,"fixed roots");let seen=new Set(),comps=[];
 for(let i=0;i<fixed.length;i++)if(!seen.has(i)){let todo=[i];seen.add(i);let comp=[];while(todo.length){let j=todo.pop();comp.push(j);for(let k=0;k<fixed.length;k++)if(!seen.has(k)&&dot(fixed[j].r,fixed[k].r)!==0){seen.add(k);todo.push(k)}}comps.push(comp)}
 let sizes=comps.map(c=>c.length).sort((a,b)=>a-b);ok(key(sizes)==="6,72","fixed E6 A2 root components");lines.push({p,rootComponents:sizes,fixedDimension:86});}
 const perm=a=>a.length===0?[[]]:a.flatMap((v,i)=>perm(a.filter((_,j)=>j!==i)).map(p=>[v,...p]));
 let survivors=[];for(const p of perm([0,1,2,3,4]))for(const s of [1,-1]){const map=rows.map(q=>idx.get(key(p.map(j=>mod(s*q.x[j])))));ok(map.every(i=>i!==undefined)&&new Set(map).size===240,"native permutation");let pass=true;outer:for(let i=0;i<240;i++)for(let j=i+1;j<240;j++)if(dot(rows[i].r,rows[j].r)!==dot(rows[map[i]].r,rows[map[j]].r)){pass=false;break outer}if(pass)survivors.push({p,s});}
 // Independently recover coordinate rotations of each Eisenstein block.
 const byZ=new Map(rows.map((q,i)=>[key(q.z.flat()),i]));let blockPerms=[];
 for(let d=0;d<4;d++){let p=rows.map(q=>{let z=q.z.map(v=>v.slice()),[a,b]=z[d];z[d]=[-b,a-b];return byZ.get(key(z.flat()))});ok(p.every(i=>i!==undefined)&&new Set(p).size===240,"rotation perm");for(let i=0;i<240;i++){ok(p[p[p[i]]]===i,"order3");ok(key(rows[i].g)===key(rows[p[i]].g),"grade rotation");for(let j=i+1;j<240;j++)ok(dot(rows[i].r,rows[j].r)===dot(rows[p[i]].r,rows[p[j]].r),"rotation isometry")}blockPerms.push(p)}
 const orbit=new Set();for(const e of prod(4)){let p=rows.map((_,i)=>i);for(let d=0;d<4;d++)for(let t=0;t<e[d];t++)p=p.map(i=>blockPerms[d][i]);orbit.add(key(p))}
 ok(orbit.size===81,"rotation rank");for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let i=0;i<240;i++)ok(blockPerms[d][blockPerms[e][i]]===blockPerms[e][blockPerms[d][i]],"commuting block actors");
 return {gradeDimensions:counts,characters:chars,fixedLines:lines,nativeSignedCoordinateCandidates:240,gramPreserving:survivors,commutingEisensteinBlockRotations:orbit.size};
}
console.log(JSON.stringify(phaseAudit(fs.readFileSync(path.join(__dirname,'check_tetracode_e8_explicit_map.py'),'utf8')),null,2));
