// Canyellas et al., Nature Physics 20 (2024), doi:10.1038/s41567-024-02551-8, Methods and Extended Data Table 1.
// Independent implementation; ideal point-glued thick triangular cells, not the experimental coordinates.
// Run: node scripts/bi_fractal_369_reference.cjs
function cell(g,s=3,x=0,y=0){let L=s*2**g;return {g,s,x,y,L,corners:[[x,y],[x+L,y],[x,y+L]].map(p=>p.join(","))}}

function children(c){let {g,s,x,y,L}=c,h=L/2;return [cell(g-1,s,x,y),cell(g-1,s,x+h,y),cell(g-1,s,x,y+h)]}

function leaf(c){let pts=[],edges=[];for(let a=0;a<=c.s;a++)for(let b=0;b<=c.s-a;b++)pts.push([c.x+a,c.y+b].join(","));let set=new Set(pts);for(let p of pts){let [x,y]=p.split(",").map(Number);for(let [a,b] of [[1,0],[0,1],[-1,1]]){let q=[x+a,y+b].join(",");if(set.has(q))edges.push([p,q])}}return {pts,edges}}

function graph(c){if(!c.g)return leaf(c);let gs=children(c).map(graph);return {pts:[...new Set(gs.flatMap(a=>a.pts))],edges:gs.flatMap(a=>a.edges)}}

function zero(n,m=n){return Array.from({length:n},()=>Array(2*m).fill(0))}

function copyblock(a,i,j,b,k,l,scale=1){for(let u=0;u<3;u++)for(let v=0;v<6;v++)a[3*i+u][6*j+v]+=scale*b[3*k+u][6*l+v]}

function onsite(z,spin,lambda){let a=zero(3);for(let j=0;j<3;j++){a[j][2*j]=z[0]-(j?0.0366:0);a[j][2*j+1]=z[1]}a[1][5]=spin*lambda;a[2][3]=-spin*lambda;return a}

function hop(p,q){let [a,b]=p.split(",").map(Number),[c,d]=q.split(",").map(Number),m=(d-b)*Math.sqrt(3)/2,l=c-a+(d-b)/2,ss=.072,sp=-.105,pp=-.174,pi=.0421;return [[ss,l*sp,m*sp],[-l*sp,pi+l*l*(pp-pi),l*m*(pp-pi)],[-m*sp,l*m*(pp-pi),pi+m*m*(pp-pi)]]}

function matrix(g,z,spin,lambda){let a=zero(3*g.pts.length),ix=new Map(g.pts.map((p,i)=>[p,i])),o=onsite(z,spin,lambda);for(let i=0;i<g.pts.length;i++)copyblock(a,i,i,o,0,0);for(let [p,q] of g.edges){let i=ix.get(p),j=ix.get(q),t=hop(p,q);for(let u=0;u<3;u++)for(let v=0;v<3;v++){a[3*i+u][2*(3*j+v)]-=t[u][v];a[3*j+v][2*(3*i+u)]-=t[u][v]}}return a}

function sub(a,rs,cs){return rs.map(i=>cs.flatMap(j=>[a[i][2*j],a[i][2*j+1]]))}

function solve(a,b){let n=a.length;if(!n)return [];let m=b[0].length/2,w=a.map((r,i)=>r.concat(b[i]));for(let k=0;k<n;k++){let p=k;for(let i=k+1;i<n;i++)if(Math.hypot(w[i][2*k],w[i][2*k+1])>Math.hypot(w[p][2*k],w[p][2*k+1]))p=i;[w[k],w[p]]=[w[p],w[k]];let r=w[k][2*k],s=w[k][2*k+1],d=r*r+s*s;if(!(d>1e-24))return null;for(let j=k;j<n+m;j++){let u=w[k][2*j],v=w[k][2*j+1];w[k][2*j]=(u*r+v*s)/d;w[k][2*j+1]=(v*r-u*s)/d}for(let i=0;i<n;i++)if(i!==k){let u=w[i][2*k],v=w[i][2*k+1];for(let j=k;j<n+m;j++){let r=w[k][2*j],s=w[k][2*j+1];w[i][2*j]-=u*r-v*s;w[i][2*j+1]-=u*s+v*r}}}return w.map(r=>r.slice(2*n))}

function mul(a,b){let n=a.length,m=b[0].length/2,k=b.length,c=zero(n,m);for(let i=0;i<n;i++)for(let j=0;j<m;j++)for(let t=0;t<k;t++){let u=a[i][2*t],v=a[i][2*t+1],r=b[t][2*j],s=b[t][2*j+1];c[i][2*j]+=u*r-v*s;c[i][2*j+1]+=u*s+v*r}return c}

function ids(ps,keep){let S=new Set(keep);return ps.flatMap((p,i)=>S.has(p)?[3*i,3*i+1,3*i+2]:[])}

function reduce(ps,a,keep){let b=ids(ps,keep),i=ids(ps,ps.filter(p=>!keep.includes(p)));if(!i.length)return {pts:ps,a,held:0};let x=solve(sub(a,i,i),sub(a,i,b));if(!x)return {pts:ps,a,held:1};let c=mul(sub(a,b,i),x),s=sub(a,b,b);return {pts:ps.filter(p=>keep.includes(p)),a:s.map((r,j)=>r.map((v,k)=>v-c[j][k])),held:0}}

function compact(c,z,spin,lambda,target=null,cache=new Map()){let key=JSON.stringify([c.g,c.s,z,spin,lambda]);if(target===null&&cache.has(key)){let f=cache.get(key);return {pts:f.pts.map(p=>{let [x,y]=p.split(",").map(Number);return [x+c.x,y+c.y].join(",")}),a:f.a,held:f.held}}let keep=[...c.corners,...(target===null?[]:[target])],out;if(!c.g){let g=leaf(c);out=reduce(g.pts,matrix(g,z,spin,lambda),keep)}else{let ch=children(c).map(k=>{let p=target===null?null:target.split(",").map(Number);let t=p&&p[0]>=k.x&&p[1]>=k.y&&p[0]+p[1]<=k.x+k.y+k.L?target:null;return compact(k,z,spin,lambda,t,cache)});let ps=[...new Set(ch.flatMap(k=>k.pts))],ix=new Map(ps.map((p,i)=>[p,i])),a=zero(3*ps.length),seen=new Set(),o=onsite(z,spin,lambda);for(let k of ch){for(let i=0;i<k.pts.length;i++){let p=k.pts[i],u=ix.get(p);if(seen.has(p))copyblock(a,u,u,o,0,0,-1);seen.add(p);for(let j=0;j<k.pts.length;j++)copyblock(a,u,ix.get(k.pts[j]),k.a,i,j)}}out=reduce(ps,a,keep);out.held+=ch.reduce((s,k)=>s+k.held,0)}if(target===null)cache.set(key,{pts:out.pts.map(p=>{let [x,y]=p.split(",").map(Number);return [x-c.x,y-c.y].join(",")}),a:out.a,held:out.held});return out}

function inverse(a){let i=zero(a.length);for(let j=0;j<a.length;j++)i[j][2*j]=1;return solve(a,i)}

function ldos(a,i){return -[0,1,2].reduce((s,k)=>s+a[3*i+k][2*(3*i+k)+1],0)/Math.PI}

function delta(a,b){return Math.max(...a.map((r,i)=>Math.max(...r.map((v,j)=>Math.abs(v-b[i][j])))))}

function run(){let checks=0,worst=0,rows=[];function check(ok,label){if(!ok)throw Error(label);checks++}for(let g=0;g<=2;g++){let c=cell(g),G=graph(c);for(let lambda of [0,.1])for(let E of [0,.138,.22]){let z=[E,.04],a=matrix(G,z,1,lambda),f=inverse(a),q=compact(c,z,1,lambda);let ref=reduce(G.pts,a,c.corners),perm=ids(ref.pts,q.pts); // order is not guaranteed; use explicit point permutation
let order=q.pts.flatMap(p=>{let j=ref.pts.indexOf(p);return [3*j,3*j+1,3*j+2]});let d=delta(q.a,sub(ref.a,order,order));worst=Math.max(worst,d);check(d<1e-9,"boundary");check(q.held===0,"broadening guard");let down=inverse(matrix(G,z,-1,lambda));for(let p of [...new Set([...c.corners,G.pts[Math.floor(G.pts.length/2)]])]){let t=compact(c,z,1,lambda,p),u=ldos(inverse(t.a),t.pts.indexOf(p)),v=ldos(f,G.pts.indexOf(p));d=Math.abs(u-v);worst=Math.max(worst,d);check(d<1e-8,"local LDOS");check(Math.abs(v-ldos(down,G.pts.indexOf(p)))<1e-8,"spin conjugacy");check(v>=0,"nonnegative LDOS")}rows.push({g,sites:G.pts.length,lambda,E,corner:ldos(f,G.pts.indexOf(c.corners[0])),mean:G.pts.reduce((s,p,i)=>s+ldos(f,i),0)/G.pts.length})}}let singular=reduce(["0,0","1,0"],zero(6),["0,0"]);check(singular.held===1&&singular.pts.length===2,"singular fail closed");let c=cell(8),cache=new Map(),q=compact(c,[.138,.04],1,.1,null,cache);check(q.pts.length===3&&cache.size===9,"depth8 compact");return {checks,worst,rows,depth8:{boundarySites:q.pts.length,uniqueLevels:cache.size,idealSites:((10-1.5)*3**8+1.5)}}}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={cell,graph,matrix,zero,sub,solve,mul,reduce,inverse,ldos,delta,hop};
