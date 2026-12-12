#!/usr/bin/env node
// Independent literal integer FRACTRAN and signed exponent differential test.
function campaign(){
const assert=(x,m)=>{if(!x)throw Error(m)}, eq=(a,b)=>a===null?b===null:b!==null&&a.every((v,i)=>v===b[i]);
const primes=[];for(let n=5n;primes.length<256;n+=2n){let p=true;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n){p=false;break}if(p)primes.push(n)}
const tag=(q,h)=>primes[q*3+h],value=(s)=>tag(s[0],s[1])*2n**s[2]*3n**s[3];
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const isa=[["i",0],["i",1]];for(let q=0;q<=3;q++)isa.push(["d",0,q],["d",1,q]);
const compile=(p)=>{let rs=[];const pair=(q,h,j,inc,dec)=>{rs.push({q,h:0,j:q,k:h,inc,dec});rs.push({q,h,j,k:0,inc:-1,dec:-1})};p.forEach((i,q)=>{if(i[0]==="i")pair(q,1,q+1,i[1],-1);else {pair(q,1,i[2],-1,i[1]);pair(q,2,q+1,-1,-1)}});return rs.map(r=>{let num=tag(r.j,r.k)*(r.inc===0?2n:r.inc===1?3n:1n),den=tag(r.q,r.h)*(r.dec===0?2n:r.dec===1?3n:1n);assert(gcd(num,den)===1n,"guard cancellation");return {...r,num,den}})};
const ref=(p,s)=>{const [q,h,a,b]=s,i=p[q];if(!i)return null;if(i[0]==="i")return [q+1,0,a+(i[1]===0?1n:0n),b+(i[1]===1?1n:0n)];if(i[1]===0)return a?[i[2],0,a-1n,b]:[q+1,0,a,b];return b?[i[2],0,a,b-1n]:[q+1,0,a,b]};
function enc(n){let ds=[];while(n){let r=n%3n;if(r===2n)r=-1n;ds.push(Number(r));n=(n-r)/3n}return ds}
function dec(ds){return ds.reduceRight((a,d)=>3n*a+BigInt(d),0n)}
function inc(ds){let x=ds.slice(),i=0;while(i<x.length&&x[i]===1)x[i++]=-1;if(i===x.length)x.push(1);else x[i]++;return x}
function sub(ds){let x=ds.slice(),i=0;while(x[i]===-1)x[i++]=1;x[i]--;while(x.length&&x.at(-1)===0)x.pop();return x}
const native=(rs,s)=>{let [q,h,a,b]=s;for(let i=0;i<rs.length;i++){let r=rs[i];if(r.q!==q||r.h!==h||(r.dec===0&&!a.length)||(r.dec===1&&!b.length))continue;return {i,s:[r.j,r.k,r.inc===0?inc(a):r.dec===0?sub(a):a,r.inc===1?inc(b):r.dec===1?sub(b):b]}}return null};
const numeric=(rs,n)=>{for(let i=0;i<rs.length;i++){let r=rs[i];if(n*r.num%r.den===0n)return {i,n:n*r.num/r.den}}return null};
const stats={programs:0,macroChecks:0,microChecks:0,haltChecks:0,positiveDec:0,zeroFallback:0,selfJumps:0,largeCounters:0,historyMacros:0,selectedRuleChecks:0,blockedPrefixChecks:0,integerDecodes:0,maxIntegerBits:0};
function integerDecode(n){let a=0n,b=0n;while(n%2n===0n){n/=2n;a++}while(n%3n===0n){n/=3n;b++}const i=primes.indexOf(n);assert(i>=0,"missing prime");return [Math.floor(i/3),i%3,a,b]}
function micro(rs,s,n){let ns=native(rs,s),nr=numeric(rs,n);stats.microChecks++;assert((ns===null)===(nr===null),"halt parity");if(!ns)return null;assert(ns.i===nr.i,"first index");stats.selectedRuleChecks++;for(let k=0;k<nr.i;k++){assert(n*rs[k].num%rs[k].den!==0n,"earlier applicable");stats.blockedPrefixChecks++}let d=[ns.s[0],ns.s[1],dec(ns.s[2]),dec(ns.s[3])];assert(value(d)===nr.n,"integer mismatch");assert(eq(integerDecode(nr.n),d),"decode mismatch");stats.integerDecodes++;stats.maxIntegerBits=Math.max(stats.maxIntegerBits,nr.n.toString(2).length);return {s:ns.s,n:nr.n,d}}
function macro(p,rs,s){let n=value(s),nativeS=[s[0],s[1],enc(s[2]),enc(s[3])],r=ref(p,s),first=micro(rs,nativeS,n);stats.macroChecks++;if(!r){assert(!first,"false live");stats.haltChecks++;return null}assert(first&&first.d[1]!==0,"missing intermediate");let next=micro(rs,first.s,first.n);assert(next&&eq(next.d,r),"source macro mismatch");const i=p[s[0]];if(i[0]==="d"){if(s[i[1]+2]===0n)stats.zeroFallback++;else stats.positiveDec++}if(r[0]===s[0])stats.selfJumps++;return next.d}
for(const i of isa)for(const j of isa)for(const k of isa){let p=[i,j,k],rs=compile(p);stats.programs++;for(let q=0;q<=3;q++)for(let a=0n;a<=4n;a++)for(let b=0n;b<=4n;b++)macro(p,rs,[q,0,a,b]);for(let s of [[0,0,0n,0n],[0,0,2n,3n],[0,0,257n,129n]]){for(let t=0;t<24;t++){stats.historyMacros++;s=macro(p,rs,s);if(!s)break}}}
for(let a of [0n,1n,80n,256n,1024n,4096n])for(let b of [0n,1n,127n,256n]){let p=[["d",0,0],["d",1,1],["i",0]],rs=compile(p);for(let q=0;q<=3;q++){macro(p,rs,[q,0,a,b]);stats.largeCounters++}}
return stats}
console.log(JSON.stringify(campaign(),null,2));
