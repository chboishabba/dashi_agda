// Replay the original IGRF13 internal-field trace. Not a magnetospheric model.
// node scripts/solar_earth_p0_igrf_trace.mjs [coefficients] [reference] [output]
import fs from 'node:fs';
const cp=process.argv[2]||'Artifacts/solar-earth-inputs-20261126/igrf13coeffs.txt';
const rp=process.argv[3]||'Artifacts/solar-earth-supplemental-20261202/igrf13_event_reference_grid.json';
const op=process.argv[4]||'igrf_trace.json';
const ref=JSON.parse(fs.readFileSync(rp,'utf8')),year=ref.date_decimal,t=(year-2015)/5;
if(!(t>=0&&t<=1))throw Error('2015-2020 only');
const g=Array.from({length:14},()=>Array(14).fill(0)),h=g.map(a=>a.slice());let count=0;
for(const line of fs.readFileSync(cp,'utf8').split('\n')){if(!/^[gh]\s/.test(line)||line.startsWith('g/h'))continue;const a=line.trim().split(/\s+/),n=+a[1],m=+a[2];(a[0]==='g'?g:h)[n][m]=(1-t)*+a[26]+t*+a[27];count++}
if(count!==195)throw Error('coefficient coverage');
const norm=g.map((a,n)=>a.map((_,m)=>{let p=1;for(let k=n-m+1;k<=n+m;k++)p/=k;return Math.sqrt(p*(m?2:1))}));
const add=(a,b,s=1)=>a.map((v,i)=>v+s*b[i]),dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),mag=a=>Math.hypot(...a),unit=a=>a.map(v=>v/mag(a));
function B(x){
 let rr=mag(x),z=x[2]/rr,st=Math.hypot(x[0],x[1])/rr;if(st<1e-10)throw Error('polar chart');
 const p=Math.atan2(x[1],x[0]),ct=z,cp=Math.cos(p),sp=Math.sin(p);
 let P=g.map(a=>a.map(()=>0)),D=P.map(a=>a.slice());P[0][0]=1;
 for(let m=0;m<=13;m++){if(m){P[m][m]=(2*m-1)*st*P[m-1][m-1];D[m][m]=(2*m-1)*(ct*P[m-1][m-1]+st*D[m-1][m-1])}
 if(m<13){P[m+1][m]=(2*m+1)*ct*P[m][m];D[m+1][m]=(2*m+1)*(-st*P[m][m]+ct*D[m][m])}
 for(let n=m+2;n<=13;n++){P[n][m]=((2*n-1)*ct*P[n-1][m]-(n+m-1)*P[n-2][m])/(n-m);D[n][m]=((2*n-1)*(-st*P[n-1][m]+ct*D[n-1][m])-(n+m-1)*D[n-2][m])/(n-m)}}
 let br=0,bt=0,bp=0;
 for(let n=1;n<=13;n++){let fac=rr**(-n-2);for(let m=0;m<=n;m++){let c=Math.cos(m*p),s=Math.sin(m*p),a=g[n][m]*c+h[n][m]*s,k=fac*norm[n][m];br+=(n+1)*k*a*P[n][m];bt-=k*a*D[n][m];bp-=k*m*(-g[n][m]*s+h[n][m]*c)*P[n][m]/st}}
 return [br*st*cp+bt*ct*cp-bp*sp,br*st*sp+bt*ct*sp+bp*cp,br*ct-bt*st]
}
const rad=Math.PI/180;let err=0;
for(const a of ref.grid){let p=a.lat_deg*rad,l=a.lon_deg*rad,N=6378.137/Math.sqrt(1-0.00669437999014*Math.sin(p)**2);let x=[(N+a.alt_km)*Math.cos(p)*Math.cos(l),(N+a.alt_km)*Math.cos(p)*Math.sin(l),(N*(1-0.00669437999014)+a.alt_km)*Math.sin(p)].map(z=>z/6371.2),b=B(x);let ned=[dot(b,[-Math.sin(p)*Math.cos(l),-Math.sin(p)*Math.sin(l),Math.cos(p)]),dot(b,[-Math.sin(l),Math.cos(l),0]),-dot(b,[Math.cos(p)*Math.cos(l),Math.cos(p)*Math.sin(l),Math.sin(p)])];err=Math.max(err,mag(add(ned,a.B_ned_nT,-1)))}
if(err>0.05)throw Error('reference mismatch '+err);
const R=1+150/6371.2,cap=4;
function trace(lat,lon,ds){
 let p=lat*rad,l=lon*rad,x=[R*Math.cos(p)*Math.cos(l),R*Math.cos(p)*Math.sin(l),R*Math.sin(p)];
 const b0=B(x),sign=dot(x,b0)>0?1:-1,vel=x=>unit(B(x)).map(v=>v*sign);
 let length=0,maxr=R,status='step_limit',pts=[x],minB=mag(b0);
 for(let k=0;k<2200;k++){let a=vel(x),b=vel(add(x,a,ds/2)),c=vel(add(x,b,ds/2)),d=vel(add(x,c,ds));let y=x.map((v,i)=>v+ds*(a[i]+2*b[i]+2*c[i]+d[i])/6);let rr=mag(y);
 if((rr<R&&k>0)||rr>cap){let target=rr<R?R:cap,lo=0,hi=1;for(let j=0;j<30;j++){let m=(lo+hi)/2,z=mag(add(x,add(y,x,-1),m));if((z>target)===(mag(x)>target))lo=m;else hi=m}let u=(lo+hi)/2;y=add(x,add(y,x,-1),u);length+=ds*u;status=rr<R?'returned_to_shell':'radius_cap';pts.push(y);minB=Math.min(minB,mag(B(y)));maxr=Math.max(maxr,mag(y));x=y;break}
 length+=ds;x=y;maxr=Math.max(maxr,rr);minB=Math.min(minB,mag(B(x)));if(k%8===0)pts.push(x)}
 return {lat,lon,status,length_RE:length,max_radius_RE:maxr,endpoint:x,footpoint_B_nT:mag(b0),min_B_nT:minB,points:pts.map(p=>p.map(v=>+v.toFixed(7)))}
}
let rows=[],dmax=0,lmax=0,classes=0;
for(const lat of [20,35,50,60])for(let lon=0;lon<360;lon+=30){let a=trace(lat,lon,.02),b=trace(lat,lon,.01);if(a.status===b.status){classes++;dmax=Math.max(dmax,mag(add(a.endpoint,b.endpoint,-1)));lmax=Math.max(lmax,Math.abs(a.length_RE-b.length_RE))}rows.push(b)}
let counts={};for(const x of rows)counts[x.status]=(counts[x.status]||0)+1;
const receipt={scope:'IGRF13_INTERNAL_MAIN_FIELD_TRACE_NOT_MAGNETOSPHERE',year,coefficient_count:count,reference_grid_points:ref.grid.length,max_reference_error_nT:err,shell_radius_RE:R,cap_radius_RE:cap,seed_coordinates:'geocentric latitude/longitude; 150 km above reference sphere',trace_step_RE:.01,coarse_step_RE:.02,classes,counts,max_endpoint_step_difference_RE:dmax,max_length_step_difference_RE:lmax,rows,physical_admission:false};
fs.writeFileSync(op,JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify({...receipt,rows:undefined},null,2));
