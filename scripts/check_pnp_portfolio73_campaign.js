'use strict';
// Replay the optional standalone Portfolio73 experiment on the pinned donor source.
// Usage: node scripts/check_pnp_portfolio73_campaign.js
const fs=require('fs'),crypto=require('crypto'),path=require('path');
const {pull}=require('./pnp_portfolio73_costed_pull.js');
let src=fs.readFileSync(path.join(__dirname,'check_pnp_bidi_partition_synthesis_20261214.js'),'utf8');
let hash=crypto.createHash('sha1').update('blob '+Buffer.byteLength(src)+'\0').update(src).digest('hex');
if(hash!=='a59a66ce677c7c5595564f42ae694a97571e6252')throw Error('donor blob changed; recover the pinned source at ac05284b4d21024686a6ce475e9917b535b8c51e');
function load(s){let m={exports:{}};new Function('module','require',s)(m,p=>p==='./pnp_portfolio73_costed_pull.js'?{pull}:require(p));return m.exports}
let marker='retain(y);reset(y)}else reset(z.X);';
if(src.split(marker).length!==2)throw Error('ambiguous hook');
let changed=src.replace(marker,'if(opt.costedPull&&steps%(opt.costedPeriod??128)===0&&y.length<k&&y.length>=k-5){let W=require("./pnp_portfolio73_costed_pull.js"),v=W.pull(S,X,R,join,Math.min(opt.costedCap??15000,cap-work),pay);if(v.X&&v.X.length>y.length)y=v.X} '+marker);
let opt={seed:371,extend:true,bankPeriod:256,bankCap:120000,pool:18,retainAll:true};
let summarize=xs=>({solved:xs.filter(x=>x.status==='WITNESS').length,totalWork:xs.reduce((n,x)=>n+x.work,0),largest:xs.filter(x=>x.n===192).map(x=>x.best),cases:xs.map(({n,d,t,status,best,work})=>({n,d,t,status,best,work}))});
console.log(JSON.stringify({base:summarize(load(src).wideCampaign(opt,2000000)),test:summarize(load(changed).wideCampaign({...opt,costedPull:true,costedPeriod:128,costedCap:15000},2000000))},null,2));
