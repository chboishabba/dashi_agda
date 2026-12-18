// Independent standard NEGF graph-port audit; Canyellas et al. DOI 10.1038/s41567-024-02551-8.
// QCD donor only for frame-covariant graph algebra; SO(3) subgroup of SU(3), not physical color.
function transport(R){
 let {cell,graph,matrix,zero,sub,reduce,inverse,mul,delta}=R, checks=0,worst=0,rows=[];
 function check(v,t=1e-8){if(!Number.isFinite(v)||v>t)throw Error("failed "+v);checks++;worst=Math.max(worst,v)}
 function phase(a,b,t){return [a*Math.cos(t)-b*Math.sin(t),a*Math.sin(t)+b*Math.cos(t)]}
 // Arbitrary site-local SU(3) orbital frame changes: basis, NOT physical QCD.
 function rot(a,b){return [[Math.cos(a),-Math.sin(a)*Math.cos(b),Math.sin(a)*Math.sin(b)],[Math.sin(a),Math.cos(a)*Math.cos(b),-Math.cos(a)*Math.sin(b)],[0,Math.sin(b),Math.cos(b)]]}
 function trans(m,frames){let out=zero(m.length);for(let i=0;i<frames.length;i++)for(let j=0;j<frames.length;j++)for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let x=0;x<3;x++)for(let y=0;y<3;y++){let v=frames[i][a][x]*frames[j][b][y];out[3*i+a][2*(3*j+b)]+=v*m[3*i+x][2*(3*j+y)];out[3*i+a][2*(3*j+b)+1]+=v*m[3*i+x][2*(3*j+y)+1]}return out}
 function traceTransmission(g,i,j,gamma){let s=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++){let r=g[3*i+a][2*(3*j+b)],v=g[3*i+a][2*(3*j+b)+1];s+=r*r+v*v}return gamma*gamma*s}
 for(let gen of [0,1,2]){let c=cell(gen),g=graph(c),n=g.pts.length,sites=c.corners.slice(0,2),l=g.pts.indexOf(sites[0]),r=g.pts.indexOf(sites[1]),gamma=.1,frames=g.pts.map((p,i)=>rot(.31*Math.sin(i),.47*Math.cos(i)));
 for(let lambda of [0,.1])for(let E of [0,.138,.22]){let M=matrix(g,[E,.0001],1,lambda);for(let i of [l,r])for(let a=0;a<3;a++)M[3*i+a][2*(3*i+a)+1]+=gamma/2;let full=inverse(M),v=traceTransmission(full,l,r,gamma),red=reduce(g.pts,M,sites),small=inverse(red.a),w=traceTransmission(small,red.pts.indexOf(sites[0]),red.pts.indexOf(sites[1]),gamma);
 check(Math.abs(v-w));check(Math.max(0,-v,v-3));let rotated=trans(M,frames),rf=inverse(rotated),rr=reduce(g.pts,rotated,sites);check(Math.abs(traceTransmission(rf,l,r,gamma)-v));check(delta(rr.a,trans(red.a,red.pts.map(p=>frames[g.pts.indexOf(p)]))));
 let dis=M.map(a=>a.slice());for(let i=0;i<n;i++)for(let a=0;a<3;a++)dis[3*i+a][2*(3*i+a)]-=.05*Math.sin(17*i+1);let vd=traceTransmission(inverse(dis),l,r,gamma);check(Math.max(0,-vd,vd-3));rows.push({gen,lambda,E,T:v,Tdis:vd});}}
 return {checks,worst,rows,scope:"single spin, two synthetic wide-band corner leads, positive imaginary regulator (absorptive); no physical contact calibration or topology claim"};
}
console.log(JSON.stringify(transport(require('./bi_fractal_369_reference.cjs')),null,2));
