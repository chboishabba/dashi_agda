"use strict";
// §164 literal canonical dense wire and terminal recovery. Global bank,
// one real alternative per original exclusive owner row, no skip.
const M=require("./check_pnp_fixed_owner_tape_20261210.js"),I=require("./check_pnp_canonical_incidence_tape_20261210.js"),C=require("./check_pnp_canonical_cook_cover_20261210.js"),O=require("./check_pnp_occurrence_output_tape_20261210.js");
const {ownerTrace}=require('./check_pnp_dense_bank_macro_20261212.js');
const ck=(b,m)=>{if(!b)throw Error(m)};
function compile(rootGuard=false,forward=false,reverse=false,prefix=false,lazy=false,priority=false,unate=false,masked=false){
 ck((!forward&&!reverse||rootGuard)&&!(forward&&reverse),'guarded policy');ck(!prefix||reverse,'prefix policy');ck(!unate||priority&&lazy,'unate scheduling');ck(!masked||unate,'masked policy');ck((!lazy&&!priority)||prefix,'prefix scheduling');
 const old=I.compile(),out=O.compile(false),os=new Set(old.states),term=new Set(["DONE","FAULT","EMPTY"]);
 const alts=old.symbols.filter(s=>/^GA[01]+$/.test(s)),extra=["WH","WR","WG","WX","WI","WD","W0","W1","Wq","Wused","WU","WT","Wtarget","Wsep",...alts.flatMap(s=>["wa/"+s,"wd/"+s,"wc/"+s])];
 const symbols=[...new Set([...old.symbols,...out.symbols,...extra,...(forward?['GF','AF','AF2']:[]),...(reverse?['GV0','GV1','GVA0','GVA1','SV0','SV1']:[]),...(priority?['GC',...['GV','GVA','SV'].flatMap(t=>['0','1','u'].map(b=>t+'r'+b))]:[]),...(unate?['GVp','GVn','GVm','PQ','PU','Qdone',...['GV1','GVp','GVn','GVm'].map(x=>'pol/'+x),...['GV','GVA','SV'].flatMap(t=>['0','1'].map(b=>t+'f'+b)),...Array.from({length:6},(_,i)=>i+2).flatMap(t=>['0','1'].flatMap(b=>Array.from({length:3},(_,k)=>'PS/'+t+'/'+b+'/'+k))),...Array.from({length:6},(_,i)=>'PC/'+(i+2)), 'PV/0','PV/1','PV/u','PSP/0','PSP/1','PMP/0','PMP/1','PG0','PLU','PRU','PL/0','PL/1','PR/0','PR/1',...['6','7'].flatMap(t=>['0','1'].flatMap(b=>['PG/'+t+'/'+b,'PX/'+t+'/'+b])),...Array.from({length:6},(_,i)=>i+2).flatMap(t=>['0','1'].map(b=>'PM/'+t+'/'+b))]:[]),...(prefix?['GVu','GVAu','SVu',...Array.from({length:16},(_,i)=>'K/'+[3,2,1,0].map(j=>i>>j&1).join('/'))]:[])])];
 function delta(q,s){
  if(os.has(q)){let r=old.rules.get(q+"|"+s);return !r?["FAULT",s,0]:r[0]==="DONE"?["w164/start",r[1],r[2]]:r}

  // Reversible forward compatibility: an accepted current alternative
  // remains selected. Probe every later owner against the unchanged
  // bank. No candidate contributes a payment, and all marks are reset.
  // Final flags are relaxed to overlap-only for these future probes:
  // intermediate owners may still pay currently uncovered rows.
  if(forward&&q==="solve/endAlt/T/0"&&s==="A1")return ["fc/seek",s,1];
  if(forward&&q.startsWith("fc/")){
   const [k,e,v]=q.slice(3).split("/"),[ty,a,b,c]=s.split("/"),go=(p,d=0,w=s)=>[p.startsWith("solve/")||p==="FAULT"?p:"fc/"+p,w,d],next=d=>[q,s,d],bad=()=>go("FAULT");
   const datum=(mark)=>"D/"+a+"/"+b+"/"+mark,bank=(mark)=>"B/"+a+"/"+mark;
   switch(k){
    case "seek":return s==="G0"?go("find",1,"GF"):s==="E"?go("returnOK",-1):next(1);
    case "find":return s==="A0"?go("home",-1,"AF"):s==="G0"||s==="E"?go("failClear",-1):ty==="D"||s==="AF2"?next(1):bad();
    case "home":return s==="H"?go("bank/0",1):s==="_"?bad():next(-1);
    case "bank":return s==="I"?go("resetGroup/"+e,1):ty==="B"&&b==="0"?go("toGroup/"+e+"/"+a,1,bank(1)):bad();
    case "toGroup":return s==="GF"?go("toAlt/"+e+"/"+v,1):s==="E"||s==="_"?bad():next(1);
    case "toAlt":return s==="AF"?go("data/"+e+"/"+v,1):ty==="D"||s==="AF2"||s==="A0"?next(1):bad();
    case "data":{
     if(ty!=="D")return bad();if(c==="1")return next(1);
     if(!["0","1","2","3","7"].includes(a)||b!=="0")return bad();
     const ok=a!=="0"&&(v==="0"||a==="3"||a==="7");
     return go("back/"+Number(e==="1"||!ok),-1,datum(1));
    }
    case "back":return ty==="B"&&b==="1"?go("bank/"+e,1,bank(0)):s==="H"||s==="_"?bad():next(-1);
    case "resetGroup":return s==="GF"?go("resetAlt/"+e,1):s==="E"||s==="_"?bad():next(1);
    case "resetAlt":return s==="AF"?go("resetData/"+e,1):ty==="D"||s==="AF2"||s==="A0"?next(1):bad();
    case "resetData":return ty==="D"&&c==="1"?go(q.slice(3),1,datum(0)):s==="A0"||s==="G0"||s==="E"?go("endProbe/"+e,-1):bad();
    case "endProbe":return ty==="D"?next(-1):s==="AF"?e==="0"?go("passClear",-1,"A0"):go("find",1,"AF2"):bad();
    case "passClear":return s==="GF"?go("seek",1,"G0"):s==="AF2"?go(q.slice(3),-1,"A0"):ty==="D"?next(-1):bad();
    case "failClear":return s==="GF"?go("returnFail",-1,"G0"):s==="AF2"?go(q.slice(3),-1,"A0"):ty==="D"?next(-1):bad();
    case "returnOK":return s==="G1"?go("solve/nextGroup",1,"G2"):s==="H"||s==="_"?bad():next(-1);
    case "returnFail":return s==="G1"?go("current",1):s==="H"||s==="_"?bad():next(-1);
    case "current":return s==="A1"?go("solve/home/R/0",-1):ty==="D"||s==="A0"||s==="A2"?next(1):bad();
    default:return bad();
   }
  }

  // Reverse functional acquisition: final pin and shared-variable owners
  // precede syntax in execution order, never in the original wire order.


  // Original preorder polarity scan. PS retains original token, sign
  // and remaining direct children; nearest open ancestor owns next node.
  // Consume occurrence rank records in their original order.
  if(unate&&q.startsWith("pol/")){
   const [k,a,b]=q.slice(4).split("/"),go=(p,d=0,w=s)=>[p.startsWith("pr/")||term.has(p)?p:"pol/"+p,w,d],next=d=>[q,s,d],bad=()=>go("FAULT");
   const ps=s.split("/"),gv=/^GV[1pnm]$/.test(s),marked=s.startsWith("pol/GV");
   switch(k){
    case "start":return s==="H"?go("scan",1):bad();
    case "scan":return /^T[2-7]$/.test(s)?go("parent/"+s[1],-1,"PC/"+s[1]):s==="E"?go("pairHome",-1):next(1);
    case "parent":if(ps[0]==="PS"&&Number(ps[3])>0)return go("child/"+a+"/"+(ps[1]==="5"?1-Number(ps[2]):ps[2]),1,"PS/"+ps[1]+"/"+ps[2]+"/"+(Number(ps[3])-1));
     return s==="H"?go("child/"+a+"/1",1):next(-1);
    case "child":return s==="PC/"+a?go("scan",1,"PS/"+a+"/"+b+"/"+(a==="5"?1:Number(a)>=6?2:0)):next(1);

    // Exact complementary siblings on the actual source: (x, not x)
    // or (not x, x). Match the original unary labels, then use the
    // original preorder ordinal to retire only incompatible gate rows.
    case "pairHome":return s==="H"?go("pairScan",1):next(-1);
    case "pairScan":return ps[0]==="PS"&&["6","7"].includes(ps[1])?go("pairFirst",1,"PG/"+ps[1]+"/"+ps[2]):s==="E"?go("occHome",-1):next(1);
    case "pairFirst":if(ps[0]==="PS")return ps[1]==="2"?go("pairAfterL/0",1,"PL/"+ps[2]):ps[1]==="5"?go("pairNeedL",1):go("pairAbort",-1);
     return s==="E"?go("pairAbort",-1):next(1);
    case "pairNeedL":return ps[0]==="PS"?ps[1]==="2"?go("pairAfterL/1",1,"PL/"+ps[2]):go("pairAbort",-1):s==="E"?go("pairAbort",-1):next(1);
    case "pairAfterL":if(ps[0]==="PS")return masked&&["6","7"].includes(ps[1])?go("pairMaskHead/"+a+"/"+ps[1],1):a==="0"&&ps[1]==="5"?go("pairNeedR",1):a==="1"&&ps[1]==="2"?go("cmpHome",-1,"PR/"+ps[2]):go("pairAbort",-1);
     return s==="E"?go("pairAbort",-1):next(1);
    case "pairMaskHead":return ps[0]==="PS"?a==="0"&&ps[1]==="5"?go("pairMaskVar/"+b,1):a==="1"&&ps[1]==="2"?go("pairMaskTail/"+b,1,"PR/"+ps[2]):go("pairAbort",-1):s==="E"?go("pairAbort",-1):next(1);
    case "pairMaskVar":return ps[0]==="PS"?ps[1]==="2"?go("pairMaskTail/"+a,1,"PR/"+ps[2]):go("pairAbort",-1):s==="E"?go("pairAbort",-1):next(1);
    case "pairMaskTail":return ps[0]==="PS"?ps[1]===(a==="6"?"4":"3")?go("cmpHome",-1):go("pairAbort",-1):s==="E"?go("pairAbort",-1):next(1);
    case "pairNeedR":return ps[0]==="PS"?ps[1]==="2"?go("cmpHome",-1,"PR/"+ps[2]):go("pairAbort",-1):s==="E"?go("pairAbort",-1):next(1);
    case "pairAbort":return ps[0]==="PL"||ps[0]==="PR"?go(q.slice(4),-1,"PS/2/"+ps[1]+"/0"):ps[0]==="PG"?go("pairScan",1,"PS/"+ps[1]+"/"+ps[2]+"/0"):s==="H"?bad():next(-1);
    case "cmpHome":return ps[0]==="PL"?go("cmpLeft",1):next(-1);
    case "cmpLeft":return s==="T1"?go("cmpRightHome",1,"PLU"):s==="T0"?go("cmpEndHome",1):next(1);
    case "cmpRightHome":return ps[0]==="PR"?go("cmpRight",1):next(1);
    case "cmpRight":return s==="T1"?go("cmpHome",-1,"PRU"):s==="T0"?go("cmpRestore/0",-1):next(1);
    case "cmpEndHome":return ps[0]==="PR"?go("cmpEnd",1):next(1);
    case "cmpEnd":return s==="T0"?go("cmpRestore/1",-1):s==="T1"?go("cmpRestore/0",-1):next(1);
    case "cmpRestore":
     if(s==="PLU"||s==="PRU")return go(q.slice(4),-1,"T1");
     if(ps[0]==="PL"||ps[0]==="PR")return go(q.slice(4),-1,a==="1"?"PSP/"+ps[1]:"PS/2/"+ps[1]+"/0");
     return ps[0]==="PG"?a==="1"?go("ordHome",-1):go("pairScan",1,"PS/"+ps[1]+"/"+ps[2]+"/0"):next(-1);
    case "ordHome":return s==="H"?go("ordScan",1):next(-1);
    case "ordScan":return ps[0]==="PSP"?go("ordWire/0",1,"PMP/"+ps[1]):ps[0]==="PS"?go("ordWire/0",1,"PM/"+ps[1]+"/"+ps[2]):ps[0]==="PG"?go("ordWire/1",1):s==="E"?bad():next(1);
    case "ordWire":return s==="WH"?go("ordGroup/"+a,1):next(1);
    case "ordGroup":return s==="G0"?a==="1"?go("gateAlt/0",1,"PG0"):go("ordHome",-1,"PG0"):s==="E"?bad():next(1);
    case "gateAlt":return s==="A0"?go("gateData/"+a,1):bad();
    case "gateData":if(/^D\/[01237]\/0\/0$/.test(s))return go(q.slice(4),1,a==="0"||a==="3"?"D/0/0/0":s);
     if(s==="A0"&&Number(a)<3)return go("gateData/"+(Number(a)+1),1);
     return a==="3"&&(s==="G0"||gv||s==="E")?go("gateRestore",-1):bad();
    case "gateRestore":return s==="PG0"?go(q.slice(4),-1,"G0"):s==="WH"?go("ordRestore",-1):next(-1);
    case "ordRestore":return ps[0]==="PG"?go(q.slice(4),-1,"PX/"+ps[1]+"/"+ps[2]):ps[0]==="PM"?go(q.slice(4),-1,"PS/"+ps[1]+"/"+ps[2]+"/0"):ps[0]==="PMP"?go(q.slice(4),-1,"PSP/"+ps[1]):s==="H"?go("ordResume",1):next(-1);
    case "ordResume":return ps[0]==="PX"?go("pairScan",1,"PS/"+ps[1]+"/"+ps[2]+"/0"):next(1);
    case "occHome":return s==="H"?go("occScan",1):next(-1);
    case "occScan":return ps[0]==="PSP"?go("rankFind/u",1,"PV/u"):ps[0]==="PS"&&ps[1]==="2"?go("rankFind/"+ps[2],1,"PV/"+ps[2]):s==="E"?go("sourceRestore",-1):next(1);
    case "rankFind":return s==="Q"?go("rank/"+a,1,"PQ"):s==="ER"?bad():next(1);
    case "rank":return s==="PU"?next(1):s==="U"?go("wire/"+a,1,"PU"):s==="J"?go("targetWire/"+a,1):bad();
    case "wire":return s==="WH"?go("group/"+a,1):s==="_"?bad():next(1);
    case "group":return gv?go("rankHome/"+a,-1,"pol/"+s):s==="E"||s==="_"?bad():next(1);
    case "rankHome":return s==="PQ"?go("rank/"+a,1):next(-1);
    case "targetWire":return s==="WH"?go("targetEnd/"+a,1):s==="_"?bad():next(1);
    case "targetEnd":return gv||s==="E"?go("targetBack/"+a,-1):s==="_"?bad():next(1);
    case "targetBack":if(marked){const old=s.slice(4),sign=a==="1"?"p":"n",out=a==="u"?old:old==="GV1"||old==="GV"+sign?"GV"+sign:"GVm";return go("groupRestore/"+a,-1,out)}
     return s==="WH"?bad():next(-1);
    case "groupRestore":return marked?go(q.slice(4),-1,s.slice(4)):s==="WH"?go("rankRestore",-1):next(-1);
    case "rankRestore":return s==="PU"?go("rankRestore",-1,"U"):s==="PQ"?go("occRestore",-1,"Qdone"):next(-1);
    case "occRestore":return s.startsWith("PV/")?go("occScan",1,"T2"):next(-1);
    case "sourceRestore":return ps[0]==="PS"?go(q.slice(4),-1,"T"+ps[1]):s==="H"?go("finishSource",1):next(-1);
    case "finishSource":return s==="Qdone"?go(q.slice(4),1,"Q"):s==="WH"?go("fix",1,"H"):s==="_"?bad():next(1);
    case "fix":return gv?go(q.slice(4),1,s==="GVp"?"GVf1":s==="GVn"?"GVf0":s==="GVm"?"GVr1":"GVf1"):s==="E"?go("home",-1):s==="_"?bad():next(1);
    case "home":return s==="H"?go("pr/start",0):next(-1);
    default:return bad();
   }
  }

  // Partial original variable prefix: bottom-up intersection of every
  // compatible alternative's payment mask. A K row retains the old
  // must-payment, running meet, candidate payment, and sweep mark.
  // No false branch is pruned unless a relaxed owner has no support.
  if(prefix&&q.startsWith("pr/")){
   const [k,v,h,e,x]=q.slice(3).split("/"),[ty,a,b,c,d]=s.split("/");
   const go=(p,m=0,w=s)=>[p.startsWith("rev/")||p.startsWith("revT/")||term.has(p)?p:"pr/"+p,w,m],next=m=>[q,s,m],bad=()=>go("FAULT");
   const isK=/^K\/[01]\/[01]\/[01]\/[01]$/.test(s),isD=/^D\/[01237]\/[01]\/[01]$/.test(s),isB=/^B\/[01]\/[01]$/.test(s);
   const active=s==="G1"||/^GVA(?:r|f)?[01u]$/.test(s),boundary=s==="G2"||/^SV(?:r|f)?[01u]$/.test(s)||s==="E";
   const K=(old,meet,trial,mark)=>"K/"+[old,meet,trial,mark].join("/"),D=mark=>"D/"+a+"/"+b+"/"+mark;
   switch(k){
    case "start":return s==="H"?go(priority&&!unate?"classify":"unknown",1):bad();
    // First shared alternative pays its owner and one row per occurrence.
    // Saturated count >=3 detects repeated labels from the actual incidence.
    case "classify":return s==="GVu"||s==="GV1"?go("classAlt",1,"GC"):s==="E"?go("classHome",-1):s==="_"?bad():next(1);
    case "classAlt":return s==="A0"?go("classRows/0",1):bad();
    case "classRows":return isD?go("classRows/"+Math.min(3,Number(v)+Number(a==="2")),1):s==="A0"?go("classReturn/"+Number(v==="3"),-1):bad();
    case "classReturn":return s==="GC"?go("classSkip",1,"GV"+(v==="1"?"r":"")+(lazy?"1":"u")):s==="H"||s==="_"?bad():next(-1);
    case "classSkip":return s==="GVu"||s==="GV1"||s==="G0"||s==="E"?go("classify",0):s==="_"?bad():next(1);
    case "classHome":return s==="H"?go("unknown",1):s==="_"?bad():next(-1);
    case "unknown":return /^GV(?:r)?u$/.test(s)?go("seekEnd",1):s==="E"?go("rev/previous",-1):s==="_"?bad():next(1);
    case "seekEnd":return s==="E"?go("previous",-1):s==="_"?bad():next(1);
    case "previous":return s==="G0"?go("initHome/s",-1,"G1"):/^GV(?:r|f)?[01u]$/.test(s)?go("initHome/"+s.slice(2),-1,"GVA"+s.slice(2)):s==="I"?go("successEnd",1):s==="H"||s==="_"?bad():next(-1);
    case "initHome":return s==="H"?go("initBank/"+v,1):s==="_"?bad():next(-1);
    case "initBank":return isB&&b==="0"?go(q.slice(3),1,K(a,1,0,0)):s==="I"?go("initGroup/"+v,1):bad();
    case "initGroup":return active?go(v.endsWith("1")?"skipFirst/"+v:"find/"+v+"/0",1):s==="E"||s==="_"?bad():next(1);
    case "skipFirst":return s==="A0"?go("find/"+v+"/0",1):isD?next(1):bad();
    case "find":return s==="A0"?go("probeHome/"+v+"/"+h,-1,"A1"):isD||s==="A2"?next(1):boundary?go(h==="1"?"finishHome/"+v:"failEnd",-1):bad();
    case "probeHome":return s==="H"?go("bank/"+v+"/"+h+"/0",1):s==="_"?bad():next(-1);
    case "bank":return s==="I"?go("merge/"+v+"/"+h+"/"+e,-1):isK&&d==="0"?go("toGroup/"+v+"/"+h+"/"+e+"/"+a,1,K(a,b,c,1)):bad();
    case "toGroup":return active?go("toAlt/"+v+"/"+h+"/"+e+"/"+x,1):s==="E"||s==="_"?bad():next(1);
    case "toAlt":return s==="A1"?go("data/"+v+"/"+h+"/"+e+"/"+x,1):isD||s==="A0"||s==="A2"?next(1):bad();
    case "data":{
     if(!isD||b!=="0")return bad();if(c==="1")return next(1);
     const bit=Number(a==="1"||a==="2"),err=Number(e==="1"||a==="0"||x==="1"&&bit===1);
     return go("back/"+v+"/"+h+"/"+err+"/"+bit,-1,D(1));
    }
    case "back":return isK&&d==="1"?masked&&e==="1"?go("abortBank/"+v+"/"+h,-1,K(a,b,0,0)):go("bank/"+v+"/"+h+"/"+e,1,K(a,b,x,0)):s==="H"||s==="_"?bad():next(-1);
    case "abortBank":return isK&&d==="0"?go(q.slice(3),-1,K(a,b,0,0)):s==="H"?go("resetGroup/"+v+"/"+h+"/1",1):bad();
    case "merge":return isK&&d==="0"?go(q.slice(3),-1,K(a,e==="0"?Number(b==="1"&&c==="1"):b,0,0)):s==="H"?go("resetGroup/"+v+"/"+h+"/"+e,1):bad();
    case "resetGroup":return active?go("resetAlt/"+v+"/"+h+"/"+e,1):s==="E"||s==="_"?bad():next(1);
    case "resetAlt":return s==="A1"?go("resetData/"+v+"/"+h+"/"+e,1):isD||s==="A0"||s==="A2"?next(1):bad();
    case "resetData":return isD&&c==="1"?go(q.slice(3),1,D(0)):masked&&isD&&e==="1"?next(1):s==="A0"||boundary?go("endProbe/"+v+"/"+h+"/"+e,-1):bad();
    case "endProbe":if(isD)return next(-1);if(s!=="A1")return bad();
     return /[01]$/.test(v)?go(e==="0"?"finishHome/"+v:"failEnd",e==="0"?-1:1,"A2"):go("find/"+v+"/"+Number(h==="1"||e==="0"),1,"A2");
    case "finishHome":return s==="H"?go("finishBank/"+v,1):s==="_"?bad():next(-1);
    case "finishBank":return isK&&d==="0"?go(q.slice(3),1,"B/"+Number(a==="1"||b==="1")+"/0"):s==="I"?go("finishGroup/"+v,1):bad();
    case "finishGroup":return active?go("clearRight",1,v==="s"?"G2":"SV"+v):s==="E"||s==="_"?bad():next(1);
    case "clearRight":return s==="A2"?go(q.slice(3),1,"A0"):boundary?go("clearLeft",-1):isD||s==="A0"?next(1):bad();
    case "clearLeft":return s==="G2"||/^SV(?:r|f)?[01u]$/.test(s)?go("previous",-1):isD||s==="A0"?next(-1):bad();
    case "successEnd":return s==="E"?go("reset/extend",-1):s==="_"?bad():next(1);
    case "failEnd":return s==="E"?go("reset/back",-1):s==="_"?bad():next(1);
    case "reset":{
     if(s==="H")return v==="back"?(priority?go("backRepeatEnd",1):go("EMPTY")):v==="repeat"?go("EMPTY"):v==="extend"?go(priority?"extendRepeat":"extend",1):go("unknown",1);
     if(/^(GV|GVA|SV)(?:r|f)?[01u]$/.test(s)){
      const bit=s.at(-1),rep=s.at(-2)==="r",fixed=s.at(-2)==="f";if(fixed)return go(q.slice(3),-1,"GVf"+bit);const change=v==="back"&&(!priority||!rep)||v==="repeat"&&rep,out=change?bit==="1"?"0":"u":bit;
      return go("reset/"+(change&&bit==="1"?"resume":v),-1,"GV"+(rep?"r":"")+out);
     }
     if(s==="G1"||s==="G2")return go(q.slice(3),-1,"G0");
     if(s==="A1"||s==="A2")return go(q.slice(3),-1,"A0");
     if(isD)return go(q.slice(3),-1,"D/"+a+"/0/0");
     if(isB||isK)return go(q.slice(3),-1,"B/0/0");
     return s==="G0"||s==="A0"||s==="I"?next(-1):bad();
    }
    case "backRepeatEnd":return s==="E"?go("reset/repeat",-1):s==="_"?bad():next(1);
    case "extendRepeat":return s==="GVru"?go("restartHome",-1,"GVr1"):s==="E"?go("extendHome",-1):s==="_"?bad():next(1);
    case "extendHome":return s==="H"?go("extend",1):s==="_"?bad():next(-1);
    case "extend":return s==="GVu"?go("restartHome",-1,"GV1"):s==="E"||s==="_"?bad():next(1);
    case "restartHome":return s==="H"?go("unknown",1):s==="_"?bad():next(-1);
    default:return bad();
   }
  }
  if(reverse&&q.startsWith("revT/")){
   const p=q.indexOf("/",5),kind=q.slice(5,p),oldq=q.slice(p+1);
   const [ty,a,b,c]=s.split("/");
   if(oldq==="endAlt/T/0"&&s==="A1")return ["rev/commit/"+kind,s,-1];
   if(oldq==="endAlt/R/0"&&s==="A1")return [kind==="s"?"rev/find/s":"rev/resetSeekEnd","A2",1];
   let z=s;
   if(/^GV(?:r|f)?[01]$/.test(s))z="G0";
   else if(/^GVA(?:r|f)?[01]$/.test(s))z="G1";
   else if(/^SV(?:r|f)?[01]$/.test(s))z="G2";
   if(oldq.startsWith("resetData/")&&z==="G2")z="G0";
   if(ty==="D"&&(a==="1"||a==="3"))z="D/"+(a==="1"?2:7)+"/"+b+"/"+c;
   const r=out.rules.get(oldq+"|"+z);if(!r||r[0]==="FAULT")return ["FAULT",s,0];
   let w=r[1]===z?s:r[1];
   if(ty==="D"&&w.startsWith("D/")){const d=w.split("/");w="D/"+a+"/"+d[2]+"/"+d[3]}
   return ["revT/"+kind+"/"+r[0],w,r[2]];
  }
  if(reverse&&q.startsWith("rev/")){
   const [k,v]=q.slice(4).split("/"),[ty,a,b,c]=s.split("/"),go=(p,d=0,w=s)=>[p.startsWith("revT/")||p.startsWith("solve/")||term.has(p)?p:"rev/"+p,w,d],next=d=>[q,s,d],bad=()=>go("FAULT");
   switch(k){
    case "start":return s==="H"?go("seekEnd",1):bad();
    case "seekEnd":return s==="E"?go("previous",-1):s==="_"?bad():next(1);
    case "previous":return s==="G0"?go("find/s",1,"G1"):/^GV(?:r|f)?[01]$/.test(s)?go(s.endsWith("0")?"find/v"+s.slice(2):"skipFirst/v"+s.slice(2),1,"GVA"+s.slice(2)):s==="I"?go("validateHome",-1):s==="H"||s==="_"?bad():next(-1);
    case "skipFirst":return s==="A0"?go("find/"+v,1):ty==="D"?next(1):bad();
    case "find":return s==="A0"?go("revT/"+v+"/home/T/0",-1,"A1"):ty==="D"||s==="A2"?next(1):s==="G2"||/^SV(?:r|f)?[01]$/.test(s)||s==="E"?go("resetSeekEnd",0):bad();
    case "commit":return v==="s"&&s==="G1"?go("previous",-1,"G2"):v!=="s"&&s==="GVA"+v.slice(1)?go("previous",-1,"SV"+v.slice(1)):s==="H"||s==="_"?bad():next(-1);
    case "validateHome":return s==="H"?go("validate",1):ty==="B"?next(-1):bad();
    case "validate":return ty==="B"&&a==="1"&&b==="0"?go(q.slice(4),1,"B/0/0"):s==="I"?go("publish",1):bad();
    case "publish":return s==="E"?go("solve/outStart",0):/^SV(?:r|f)?[01]$/.test(s)?go(q.slice(4),1,"G2"):s==="_"?bad():next(1);
    case "resetSeekEnd":return s==="E"?(prefix?["pr/reset/back",s,-1]:go("reset/1",-1)):s==="_"?bad():next(1);
    case "reset":{
     if(s==="H")return v==="1"?go("EMPTY"):go("seekEnd",1);
     if(/^(GV|GVA|SV)[01]$/.test(s)){
      const x=Number(s.at(-1)),borrow=Number(v),y=x^borrow,carry=borrow&&x===0?1:0;
      return go("reset/"+carry,-1,"GV"+y);
     }
     if(s==="G1"||s==="G2")return go(q.slice(4),-1,"G0");
     if(s==="A1"||s==="A2")return go(q.slice(4),-1,"A0");
     if(ty==="D"&&["0","1","2","3","4","5","6","7","8"].includes(a)&&["0","1"].includes(b)&&["0","1"].includes(c))return go(q.slice(4),-1,"D/"+a+"/0/0");
     if(ty==="B"&&["0","1"].includes(a)&&["0","1"].includes(b))return go(q.slice(4),-1,"B/0/0");
     return s==="G0"||s==="A0"||s==="I"?next(-1):bad();
    }
    default:return bad();
   }
  }
  if(q.startsWith("solve/")){let r=out.rules.get(q.slice(6)+"|"+s);return !r?["FAULT",s,0]:[term.has(r[0])?r[0]:"solve/"+r[0],r[1],r[2]]}
  const [k,a,b]=q.slice(5).split("/"),g=(p,d=0,w=s)=>[term.has(p)||p.startsWith("solve/")?p:"w164/"+p,w,d],next=d=>[q,s,d],bad=()=>g("FAULT");
  switch(k){
   case "start":return s==="_"?g("bankHome",-1,"WH"):next(1);
   case "bankHome":return s==="H"?g("bankScan",1):next(-1);
   case "bankScan":return s==="GB"||s==="GZ"?g("bankAppend/"+s,1,"WR"):s==="WH"?g("bankEnd",1):next(1);
   case "bankAppend":return s==="_"?g("bankReturn/"+a,-1,"B/0/0"):next(1);
   case "bankReturn":return s==="WR"?g("bankScan",1,a):next(-1);
   case "bankEnd":return s==="_"?g("groupHome",-1,"I"):next(1);
   case "groupHome":return s==="H"?g(rootGuard?"groupScanRoot":"groupScan",1):next(-1);
   case "groupScanRoot":return s==="GH"?g("groupTypeRoot",1,"WG"):s==="WH"?bad():next(1);
   case "groupTypeRoot":return /^GT[2-7]$/.test(s)?g("groupAppend/2",1):bad();
   case "groupScan":return s==="GH"?g("groupType",1,"WG"):s==="WH"?g("appendEnd",1):next(1);
   case "groupType":return /^GT[2-9]$/.test(s)?g("groupAppend/"+(reverse&&s==="GT8"?4:Number(s==="GT9")),1):bad();
   case "groupAppend":return s==="_"?g("groupReturn/"+a,-1,reverse&&a==="4"?(prefix&&!lazy?"GVu":"GV1"):"G0"):next(1);
   case "groupReturn":return s==="WG"?g("alt/"+a,1):next(-1);
   case "alt":return alts.includes(s)?g("altAppend/"+(a==="2"&&s[2]==="0"?"3":a),1,"wa/"+s):s==="GJ"?g("groupClose",-1):next(1);
   case "groupClose":return s==="WG"?g("groupScan",1,"WX"):next(-1);
   case "altAppend":return s==="_"?g("columnHome/"+a,-1,"A0"):next(1);
   case "columnHome":return s==="H"?g("columnScan/"+a,1):next(-1);
   case "columnScan":return s==="IH"?g("columnBits/"+a,1,"WI"):s==="WH"?bad():next(1);
   case "columnBits":return s==="I0"||s==="I1"?g("dataAppend/"+a+"/"+s[1],1,"W"+s[1]):s==="IE"?g("columnRestore/"+a,-1):next(1);
   case "dataAppend":{let f=a==="3"?0:a==="1"?(b==="1"?1:3):(b==="1"?2:7);return s==="_"?g("dataReturn/"+a,-1,"D/"+f+"/0/0"):next(1)}
   case "dataReturn":return s==="WI"?g("columnBits/"+a,1):next(-1);
   case "columnRestore":return s==="W0"||s==="W1"?g(q.slice(5),-1,"I"+s[1]):s==="WI"?g("altReturn/"+a,-1,"WD"):next(-1);
   case "altReturn":return s.startsWith("wa/")?g("alt/"+(a==="3"?"2":a),1,"wd/"+s.slice(3)):next(-1);
   case "appendEnd":return s==="_"?g("appendO",1,"E"):next(1);
   case "appendO":return s==="_"?g("restoreSource",-1,"O"):bad();
   case "restoreSource":return s==="H"?g("placeholderScan",1):s==="WX"?g(q.slice(5),-1,"GH"):s==="WD"?g(q.slice(5),-1,"IH"):s.startsWith("wd/")?g(q.slice(5),-1,s.slice(3)):next(-1);
   case "placeholderScan":return s==="Q"?g("placeholderAppend",1,"Wq"):s==="ER"?g("sepAppend",1):next(1);
   case "placeholderAppend":return s==="_"?g("placeholderReturn",-1,"P"):next(1);
   case "placeholderReturn":return s==="Wq"?g("placeholderScan",1,"Q"):next(-1);
   case "sepAppend":return s==="_"?g("queryHome",-1,"Wsep"):next(1);
   case "queryHome":return s==="H"?g("queryFind",1):next(-1);
   case "queryFind":return s==="Q"?g("queryAppend",1,"Wq"):s==="ER"?g("finishAppend",1):next(1);
   case "queryAppend":return s==="_"?g("rankHome",-1,"Q"):next(1);
   case "rankHome":return s==="Wq"?g("rank",1):next(-1);
   case "rank":return s==="WU"?next(1):s==="U"?g("nextShared",1,"WU"):s==="J"?g("lastShared",1):bad();
   case "nextShared":return s==="GT8"?g("rankHome",-1,"WT"):s==="GT9"?bad():next(1);
   case "lastShared":return s==="GT9"?g("targetHome",-1):next(1);
   case "targetHome":return s==="WT"?g("targetAlt",1):next(-1);
   case "targetAlt":return s==="GA1"?g("countHome",-1,"Wtarget"):next(1);
   case "countHome":return s==="H"?g("countAlt",1):next(-1);
   case "countAlt":return alts.includes(s)?g("countAppend",1,"wc/"+s):s==="Wtarget"?g("countLast",1):next(1);
   case "countAppend":return s==="_"?g("countHome",-1,"U"):next(1);
   case "countLast":return s==="_"?g("queryEnd",1,"U"):next(1);
   case "queryEnd":return s==="_"?g("queryRestore",-1,"J"):bad();
   case "queryRestore":return s==="H"?g("queryFind",1):s==="Wtarget"?g(q.slice(5),-1,"GA1"):s==="WT"?g(q.slice(5),-1,"GT8"):s==="WU"?g(q.slice(5),-1,"U"):s==="Wq"?g(q.slice(5),-1,"Wused"):s.startsWith("wc/")?g(q.slice(5),-1,s.slice(3)):next(-1);
   case "finishAppend":return s==="_"?g("finishRestore",-1,"Z"):next(1);
   case "finishRestore":return s==="Wsep"?g(q.slice(5),-1,"_"):s==="Wused"?g(q.slice(5),-1,"Q"):s==="H"?(unate?["pol/start",s,0]:g("seekWire",1)):next(-1);
   case "seekWire":return s==="WH"?(reverse?[prefix?"pr/start":"rev/start","H",0]:g("solve/boot",0,"H")):next(1);
   default:return bad()
  }
 }
 const states=["boot"],seen=new Set(states),rules=new Map();
 for(let i=0;i<states.length;i++)for(const s of symbols){let t=delta(states[i],s);ck(symbols.includes(t[1])&&[-1,0,1].includes(t[2]),"rule "+JSON.stringify([states[i],s,t]));rules.set(states[i]+"|"+s,t);if(!term.has(t[0])&&!seen.has(t[0])){seen.add(t[0]);states.push(t[0])}}
 return {states,symbols,rules,entry:"boot",rootGuard,forward,reverse,prefix,lazy,priority,unate,masked}
}
function unatePins(Q,masked=false){const signs=new Map(Q.p.occ.map(i=>[i,0])),cuts=complementCuts(Q,masked);function go(i,b){if(cuts.has(i))return;let n=Q.p.nodes[i];if(n.t===2)signs.set(n.label,signs.get(n.label)|(b?2:1));else for(const j of n.kids)go(j,n.t===5?1-b:b)}go(Q.p.root,1);return new Map([...signs].filter(([_,b])=>b!==3).map(([i,b])=>[i,b===1?0:1]))}
function complementCuts(Q,masked=false){const cuts=new Map();for(const n of Q.p.nodes){if(n.t!==6&&n.t!==7)continue;const [a,b]=n.kids.map(i=>Q.p.nodes[i]);const match=(a,b)=>a.t===2&&b.t===5&&Q.p.nodes[b.kids[0]].t===2&&a.label===Q.p.nodes[b.kids[0]].label;const unwrap=n=>{if(!masked||![6,7].includes(n.t))return n;const [l,r]=n.kids.map(i=>Q.p.nodes[i]);return r.t===(n.t===6?4:3)?l:n};if(match(a,unwrap(b))||match(unwrap(b),a))cuts.set(n.id,n.t===7?1:0)}return cuts}
function reference(Q,rootGuard=false,reverse=false,prefix=false,lazy=false,unate=false,masked=false){
 let pins=unate?unatePins(Q,masked):new Map(),cuts=unate?complementCuts(Q,masked):new Map();let tape=["H",...Array(Q.rows).fill("B/0/0"),"I"],rank=0,ordinal=new Map();
 for(let n of Q.N){tape.push(reverse&&n.t===8?(unate?(pins.has(n.label)?"GVf"+pins.get(n.label):"GVr1"):prefix&&!lazy?"GVu":"GV1"):"G0");for(let v=0;v<Q.cols.length;v++)if(Q.meta[v].node===n.id){ordinal.set(v,++rank);tape.push("A0");for(let j=0;j<Q.rows;j++){let b=!!(Q.cols[v]&(1n<<BigInt(j))),last=n.id===Q.N.length-1;tape.push("D/"+((rootGuard&&n.id===0&&Q.meta[v].out===0||cuts.has(n.id)&&Q.meta[v].args[0]===Q.meta[v].args[1])?0:last?(b?1:3):(b?2:7))+"/0/0")}}}
 tape.push("E","O",...Array(Q.p.occ.length).fill("P"),"_");for(let v of Q.occurrenceColumns)tape.push("Q",...Array(ordinal.get(v)).fill("U"),"J");tape.push("Z");return tape
}

function reverseTrace(Q,rootGuard=true,seeds=null,unate=false,masked=false){
 const groups=Q.N.map(n=>Q.meta.map((m,v)=>m.node===n.id?v:-1).filter(v=>v>=0)),vars=Q.N.filter(n=>n.t===8),all=(1n<<BigInt(Q.rows))-1n;
 const events=[],cuts=unate?complementCuts(Q,masked):new Map();let tries=0,assignments=0,found=false;
 const every=function*(){for(let seed=(1n<<BigInt(vars.length))-1n;seed>=0n;seed--)yield seed};
 for(const seed of seeds??every()){
  assignments++;let mask=0n,failed=false,chosen=0n;
  const x=new Map(vars.map((n,j)=>[n.label,Number(seed>>BigInt(vars.length-1-j)&1n)]));
  for(let g=groups.length-1;g>=0;g--){
   const n=Q.N[g],ids=groups[g],js=n.t===8?[x.get(n.label)]:ids.map((_,j)=>j);let ok=false;
   for(const j of js){
    const v=ids[j],b=Q.cols[v],deny=rootGuard&&g===0&&Q.meta[v].out===0||cuts.has(g)&&Q.meta[v].args[0]===Q.meta[v].args[1];
    ok=!deny&&!(mask&b);
    tries++;events.push({kind:"try",g,j,mask});
    events.push({kind:"check",g,j,old:mask,mask:deny?mask:mask|b,ok});
    if(ok){mask|=b;chosen|=1n<<BigInt(v);break}
    events.push({kind:"restore",g,j,mask});
   }
   if(!ok){failed=true;break}
  }
  const lift=C.lift(Q,x);
  ck((!failed)===(lift!==null),"reverse original evaluation");
  if(!failed){ck(mask===all&&chosen===lift,"reverse functional cover");found=true;break}
 }
 return {events,tries,found,assignments};
}


function prefixTrace(Q,lazy=false,priority=false,unate=false,masked=false){
 const groups=Q.N.map(n=>Q.meta.map((m,v)=>m.node===n.id?v:-1).filter(v=>v>=0)),vars=Q.N.filter(n=>n.t===8),counts=new Map();for(const v of Q.p.occ)counts.set(v,(counts.get(v)??0)+1);const pins=unate?unatePins(Q,masked):new Map(),cuts=unate?complementCuts(Q,masked):new Map(),free=vars.filter(n=>!pins.has(n.label));const order=priority?free.slice().sort((a,b)=>Number(counts.get(b.label)>1)-Number(counts.get(a.label)>1)):free,ix=new Map(order.map((n,j)=>[n.label,j]));
 const partial=[],seeds=[],probes=[];let visits=0,pruned=0;
 function relaxed(i,x){const n=Q.p.nodes[i];if(cuts.has(i))return [cuts.get(i)];if(n.t===2)return pins.has(n.label)?[pins.get(n.label)]:ix.get(n.label)<x.length?[x[ix.get(n.label)]]:[0,1];if(n.t===3)return [0];if(n.t===4)return [1];const a=relaxed(n.kids[0],x);if(n.t===5)return a.map(b=>1-b);const b=relaxed(n.kids[1],x);return [...new Set(a.flatMap(v=>b.map(w=>n.t===6?v&w:v|w)))];}
 function walk(x,seed){
  if(x.length===free.length){seeds.push(vars.reduce((a,n)=>2n*a+BigInt(pins.has(n.label)?pins.get(n.label):x[ix.get(n.label)]),0n));return relaxed(Q.p.root,x).includes(1)}
  if(lazy&&x.every(b=>b===1))return walk([...x,1],seed*2n+1n)||walk([...x,0],seed*2n);
  visits++;let mask=0n,ok=true;
  for(let g=groups.length-1;g>=0;g--){
   const n=Q.N[g],ids=groups[g],j=n.t===8?ix.get(n.label):null,js=n.t===8&&pins.has(n.label)?[pins.get(n.label)]:j!==null&&j<x.length?[x[j]]:ids.map((_,k)=>k);let meet=null;
   for(const k of js){const id=ids[k],b=Q.cols[id],good=!(mask&b)&&!(g===0&&Q.meta[id].out===0)&&!(cuts.has(g)&&Q.meta[id].args[0]===Q.meta[id].args[1]);if(good)meet=meet===null?b:meet&b;const deny=g===0&&Q.meta[id].out===0||cuts.has(g)&&Q.meta[id].args[0]===Q.meta[id].args[1];let firstBad=null;if(!good){if(deny)firstBad=0;else {firstBad=0;let overlap=mask&b;while(!(overlap&1n)){firstBad++;overlap>>=1n}}}probes.push({g,j:k,mask,meet:meet??((1n<<BigInt(Q.rows))-1n),ok:good,firstBad})}
   if(meet===null){ok=false;break}mask|=meet;
  }
  ck(ok===relaxed(Q.p.root,x).includes(1),"partial footprint equals relaxed truth");
  partial.push({depth:x.length,ok});if(!ok){pruned++;return false}
  return walk([...x,1],seed*2n+1n)||walk([...x,0],seed*2n);
 }
 const found=walk([],0n),r=reverseTrace(Q,true,seeds,unate,masked);ck(found===r.found,"partial and complete source semantics");
 return {...r,probes,visits,pruned,partial};
}

function run(T,w,cap=100000000,audit=true,preparedInput=false){
 ck(/^[01]*$/.test(w),"bits");let tape=new Map([...w].map((s,i)=>[i,s])),q=T.entry,h=0,steps=0,ingress=null,prepared=null,wireAt=null,publication=null,high=Math.max(0,w.length-1),fault=null,source=null,pubClock=null,trace=null,traceIndex=0,traceClock=0,tryAt=-1,rollbackAt=-1,trialCount=0,rollbackCount=0,traceRows=0,traceOffsets=[],forwardClock=0,forwardAt=-1,forwardChecks=0,forwardRejects=0,partialClock=0,partialProbes=0,partialIndex=0,partialAt=-1,partialMacro=0,polClock=0;
 const auditBoundary=kind=>{const e=trace.events[traceIndex++];ck(e&&e.kind===kind&&h-wireAt===traceOffsets[e.g][e.j],'canonical owner event');let mask=0n;for(let r=0;r<traceRows;r++){let b=tape.get(wireAt+1+r);ck(b==='B/0/0'||b==='B/1/0','canonical clean bank');if(b[2]==='1')mask|=1n<<BigInt(r)}ck(mask===e.mask,'canonical bank state');return e};
 function attachTrace(Q,ref){pubClock=O.publicationClock({tape:ref,outputAt:ref.indexOf("O")+1});traceRows=Q.rows;let groups=Q.N.map(n=>Q.cols.filter((_,v)=>Q.meta[v].node===n.id));trace=T.prefix?prefixTrace(Q,T.lazy,T.priority,T.unate,T.masked):T.reverse?reverseTrace(Q):ownerTrace(Q.rows,groups,(g,j)=>!!T.rootGuard&&g===0&&Q.meta.filter(m=>m.node===0)[j].out===0,!!T.forward);let p=Q.rows+2;for(const g of groups){p++;traceOffsets.push(g.map(()=>{let a=p;p+=Q.rows+1;return a}))}}
 if(preparedInput){const Q=C.lower(w);ck(Q.status!=="MALFORMED","prepared source");const ref=reference(Q,T.rootGuard,T.reverse,T.prefix,T.lazy,T.unate,T.masked);tape=new Map(ref.flatMap((s,i)=>s==="_"?[]:[[i,s]]));q=T.prefix?"pr/start":T.reverse?"rev/start":"solve/boot";h=0;high=ref.length-1;ingress=prepared=wireAt=0;if(audit)attachTrace(Q,ref)}
 while(!["DONE","FAULT","EMPTY"].includes(q)&&steps<cap){let s=tape.get(h)??"_";if(trace){if(T.prefix&&q.startsWith("pr/find/")&&s==="A0")partialAt=steps;if(T.prefix&&q.startsWith("pr/endProbe/")&&s==="A1"){const e=trace.probes[partialIndex++];ck(e&&h-wireAt===traceOffsets[e.g][e.j]&&q.endsWith("/0")===e.ok,"partial probe boundary");let m=0n,meet=0n;for(let r=0;r<traceRows;r++){const b=tape.get(wireAt+1+r);ck(/^K\/[01]\/[01]\/0\/0$/.test(b),"partial clean K");if(b[2]==="1")m|=1n<<BigInt(r);if(b[4]==="1")meet|=1n<<BigInt(r)}ck(m===e.mask&&meet===e.meet,"partial unchanged bank and exact meet");const dt=steps-partialAt;const full=2*(traceRows+1)*(h-wireAt+2),saved=T.masked&&!e.ok?2*(traceRows-e.firstBad-1)*(h-wireAt+1)+2:0;ck(dt===full-saved,"partial probe clock "+dt+" expected "+(full-saved));partialMacro+=dt;partialProbes++}if((q==="solve/find"||q.startsWith("rev/find/"))&&s==="A0"){auditBoundary("try");tryAt=steps;trialCount++}if((q.startsWith("solve/endAlt/T/")||q.startsWith("revT/")&&q.includes("/endAlt/T/"))&&s==="A1"){let e=auditBoundary("check"),dt=steps-tryAt;ck(q.endsWith("/endAlt/T/0")===e.ok&&dt===2*(traceRows+1)*(h-wireAt+1),"canonical trial macro");traceClock+=dt}if(q==="solve/endAlt/T/0"&&s==="A1"&&T.forward)forwardAt=steps;if(q==="fc/endProbe/0"&&s==="AF"||q==="fc/endProbe/1"&&s==="AF")forwardChecks++;if(q==="fc/failClear"&&s==="GF")forwardRejects++;if(q.endsWith("/home/R/0")&&rollbackAt<0)rollbackAt=steps;if(q.endsWith("/endAlt/R/0")&&s==="A1"){auditBoundary("restore");let dt=steps-rollbackAt;ck(dt===2*(traceRows+1)*(h-wireAt+1)-1,"canonical rollback macro");traceClock+=dt;rollbackAt=-1;rollbackCount++}}
 if(q.startsWith("pr/"))partialClock++;
 if(q.startsWith("pol/"))polClock++;
 const t=T.rules.get(q+"|"+s);ck(t,"rule");if(t[0]==="FAULT")fault=[q,s,h];if(t[1]==="_")tape.delete(h);else tape.set(h,t[1]);q=t[0];h+=t[2];steps++;if(forwardAt>=0&&!q.startsWith("fc/")){forwardClock+=steps-forwardAt;forwardAt=-1}high=Math.max(high,h);if(q==="w164/start"&&ingress===null){ingress=steps;if(audit)source=new Map(tape)}
  if((q==="solve/boot"||q==="rev/start"||q==="pr/start")&&prepared===null){prepared=steps;wireAt=h;if(audit){const ref=reference(C.lower(w),T.rootGuard,T.reverse,T.prefix,T.lazy,T.unate,T.masked),actual=Array.from({length:high-h+1},(_,i)=>tape.get(h+i)??"_");ck(ref.join()===actual.join(),"exact dense wire "+w+" actual "+actual.join()+" expected "+ref.join());ck([...source].every(([i,s])=>i<h&&tape.get(i)===s)&&[...tape.keys()].filter(i=>i<h).length===source.size,"exact source restoration");attachTrace(C.lower(w),ref);if(T.unate){const Q=C.lower(w),rank=new Map();let U=0;for(const v of Q.p.occ){if(!rank.has(v))rank.set(v,rank.size+1);U+=rank.get(v)}const J=[...complementCuts(Q,T.masked).keys()].reduce((a,i)=>a+i+1,0);ck(polClock<=12*(w.length+U+Q.p.occ.length+J+1)*(high+2),"polarity prepass sweep envelope")}}}
  if(q==="solve/outStart")publication=steps
 }
 if(trace&&(q==="DONE"||q==="EMPTY")){ck(traceIndex===trace.events.length&&(!T.prefix||partialIndex===trace.probes.length)&&trace.found===(q==="DONE"),"canonical complete owner event trace");let end=q==="DONE"?publication:steps,nav=end-prepared-traceClock-forwardClock-partialClock;ck(nav>=0&&nav<=8*(high-wireAt+1)*(trialCount+1),"canonical navigation envelope")}
 let out=null;if(q==="DONE"){out="";for(let j=h;tape.has(j);j++){let s=tape.get(j);ck(s==="0"||s==="1","output ABI");out+=s}if(audit){ck(C.originalVerify(C.parse(w),out),"original witness");ck(steps-publication===pubClock,"exact relative publication clock")}}
 return {status:q==="DONE"?"WITNESS":q==="EMPTY"?"EMPTY":q==="FAULT"?(ingress===null?"MALFORMED":"FAULT"):"UNKNOWN",steps,ingress,prepared,wireAt,publication,out,extent:high+2,fault,trialCount,rollbackCount,traceClock,forwardClock,forwardChecks,forwardRejects,partialClock,partialProbes,partialMacro,polClock}
}
function campaign(rootGuard=false,forward=false,reverse=false,prefix=false,lazy=false,priority=false,unate=false,masked=false){
 const T=compile(rootGuard,forward,reverse,prefix,lazy,priority,unate,masked),o={states:T.states.length,symbols:T.symbols.length,rules:T.rules.size,cases:0,positive:0,empty:0,malformed:0,unknown:0,assignments:0,steps:0,wireSteps:0,acquisition:0,publication:0,caps:0,trialCount:0,rollbackCount:0,traceClock:0,forwardClock:0,forwardChecks:0,forwardRejects:0,partialClock:0,partialProbes:0,partialMacro:0,polClock:0,controls:[]};
 function test(w,cap=true){let Q=C.lower(w),z=run(T,w);if(Q.status==="MALFORMED"){ck(z.status==="MALFORMED","malformed");o.malformed++}else{
  let labels=[...new Set(Q.p.occ)],sat=false;for(let a=0;a<2**labels.length;a++){let x=Q.p.occ.map(l=>String((a>>labels.indexOf(l))&1)).join("");if(C.originalVerify(Q.p,x))sat=true;o.assignments++}
  ck(z.status==="WITNESS"&&sat||z.status==="EMPTY"&&!sat||z.status==="UNKNOWN","whole source "+w+" "+JSON.stringify(z));
  if(z.status==="WITNESS"){o.positive++;o.acquisition+=z.publication-z.prepared;o.publication+=z.steps-z.publication}else if(z.status==="EMPTY"){o.empty++;o.acquisition+=z.steps-z.prepared}else o.unknown++;
  if(z.prepared!==null)o.wireSteps+=z.prepared-z.ingress;
 }
 if(Q.status!=="MALFORMED"&&cap){let passive=run(T,w,z.steps,false);ck(passive.status===z.status&&passive.out===z.out&&passive.steps===z.steps,"passive audit equivalence")}
 if(cap&&z.status!=="UNKNOWN"){ck(run(T,w,z.steps-1).status==="UNKNOWN"&&run(T,w,z.steps).status===z.status,"cap");o.caps++}o.cases++;o.steps+=z.steps;o.trialCount+=z.trialCount;o.rollbackCount+=z.rollbackCount;o.traceClock+=z.traceClock;o.forwardClock+=z.forwardClock;o.forwardChecks+=z.forwardChecks;o.forwardRejects+=z.forwardRejects;o.partialClock+=z.partialClock;o.partialProbes+=z.partialProbes;o.partialMacro+=z.partialMacro;o.polClock+=z.polClock;return z}
 for(let n=0;n<=6;n++)for(let a=0;a<2**n;a++)test(n?a.toString(2).padStart(n,"0"):"");
 for(let f of [[3],[4],[2,0],[5,[2,0]],[6,[2,1],[5,[2,1]]],[7,[2,2],[5,[2,2]]],[6,[2,0],[2,1]],[7,[2,0],[3]]]){let w=C.encode(f);o.controls.push({w,...test(w)})}
 let seed=164,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function gen(d){let t=d?2+rnd(6):2+rnd(3);return t===2?[2,rnd(3)]:t<=4?[t]:t===5?[5,gen(d-1)]:[t,gen(d-1),gen(d-1)]}
 for(let i=0;i<25;i++){let w=C.encode(gen(2));test(w);test(w+"011")}
 return o
}
// Run-length encoding of contiguous table entries. Write code zero
// means preserve the scanned symbol; positive code is symbol index +1.
// Expansion is audited for every actual state/symbol before generation.
function packed(T){
 const qs=[...T.states,"DONE","EMPTY","FAULT"],as=T.symbols,qi=new Map(qs.map((v,i)=>[v,i])),ai=new Map(as.map((v,i)=>[v,i]));
 const rows=T.states.map(q=>{const runs=[];for(const a of as){let [p,b,d]=T.rules.get(q+"|"+a),x=[qi.get(p),a===b?0:ai.get(b)+1,d],last=runs.at(-1);
  if(last&&last.slice(1).join()===x.join())last[0]++;else runs.push([1,...x])}return runs});
 let checks=0;for(let k=0;k<rows.length;k++){let i=0;for(let [n,q,b,d] of rows[k])for(let j=0;j<n;j++){let a=as[i++],want=T.rules.get(qs[k]+"|"+a);ck(want.join()===[qs[q],b===0?a:as[b-1],d].join(),"packed rule");checks++}ck(i===as.length,"row extent")}
 return {qs,as,rows,checks,runs:rows.reduce((n,r)=>n+r.length,0)};
}
function agdaText(rootGuard=false,forward=false,reverse=false,prefix=false,lazy=false,priority=false,unate=false,masked=false){
 const T=compile(rootGuard,forward,reverse,prefix,lazy,priority,unate,masked),{qs,as,rows}=packed(T),qDone=qs.indexOf("DONE");
 const lines=["module DASHI.Mathematics.Complexity.PNPCanonicalDenseSearch164 where","","-- Generated by check_pnp_canonical_dense_search_20261210.js.","-- Raw Cook to literal dense acquisition and occurrence publication.","-- Run-length compression preserves every transition; SearchCode refinement pending.","open import Agda.Builtin.Nat using (Nat; zero; suc)","open import Agda.Builtin.Equality using (_≡_)","open import Agda.Builtin.List using (List; []; _∷_)","open import Data.Maybe.Base using (Maybe; nothing; just)","import Data.Fin.Base as Fin","import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local","import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM","import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Code","import DASHI.Mathematics.Complexity.StandardFiniteTapePresentationExact as Presented","","State : Set","State = Fin.Fin "+qs.length,"Symbol : Set","Symbol = Fin.Fin "+as.length,"","clip : ∀ {k} → Nat → Fin.Fin (suc k)","clip {zero} n = Fin.zero","clip {suc k} zero = Fin.zero","clip {suc k} (suc n) = Fin.suc (clip {k} n)","","record Run : Set where","  constructor span","  field","    count target write : Nat","    direction : Local.Direction","","row : Nat → List Run"];
 for(let i=0;i<rows.length;i++){lines.push("row "+i+" = -- "+qs[i]);let a=rows[i].map(([n,q,b,d])=>"span "+n+" "+q+" "+b+" Local."+({[-1]:"moveLeft",0:"stayPut",1:"moveRight"}[d])+" ∷");for(let j=0;j<a.length;j+=5)lines.push("  "+a.slice(j,j+5).join(" "));lines.push("  []")}
 lines.push("row _ = []","","-- nothing means the index lies inside the current span.","offset : Nat → Nat → Maybe Nat","offset n zero = just n","offset zero (suc k) = nothing","offset (suc n) (suc k) = offset n k","","lookup : Nat → List Run → Maybe Run","lookup n [] = nothing","lookup n (r ∷ rs) with offset n (Run.count r)","... | nothing = just r","... | just k = lookup k rs","","writeSymbol : Symbol → Nat → Symbol","writeSymbol a zero = a","writeSymbol a (suc b) = clip b","","transition : State → Symbol → Maybe (TM.StandardTransition State Symbol)","transition q a with lookup (Fin.toℕ a) (row (Fin.toℕ q))","... | nothing = nothing","... | just (span n q′ b d) = just (TM.standard-transition (clip q′) (writeSymbol a b) d)","","machine : TM.StandardSingleTapeMachine State Symbol","machine = record","  { TM.blank = clip "+as.indexOf("_"),"  ; TM.initialState = clip 0","  ; TM.acceptingState = clip "+qDone,"  ; TM.transition = transition","  }","","code : Code.CodedFiniteStandardTM","code = Code.compileFiniteStandard machine","","transitionPreserved : ∀ q a →","  TM.transition (Presented.finitePresentedStandardMachine","    (Code.decodeCodedStandardTM code)) q a ≡ transition q a","transitionPreserved = Code.compiledTransitionExact machine","");
 return lines.join("\n").replace("module DASHI.Mathematics.Complexity.PNPCanonicalDenseSearch164 where",masked?"module DASHI.Mathematics.Complexity.PNPCanonicalDenseMasked164 where":unate?"module DASHI.Mathematics.Complexity.PNPCanonicalDenseUnate164 where":priority?"module DASHI.Mathematics.Complexity.PNPCanonicalDensePriority164 where":prefix?"module DASHI.Mathematics.Complexity.PNPCanonicalDensePrefix164 where":reverse?"module DASHI.Mathematics.Complexity.PNPCanonicalDenseReverse164 where":forward?"module DASHI.Mathematics.Complexity.PNPCanonicalDenseForward164 where":rootGuard?"module DASHI.Mathematics.Complexity.PNPCanonicalDenseRootGuard164 where":"module DASHI.Mathematics.Complexity.PNPCanonicalDenseSearch164 where")
}
module.exports={complementCuts,unatePins,compile,run,reference,campaign,packed,agdaText,reverseTrace,prefixTrace};
if(require.main===module){
 const has=x=>process.argv.includes(x),masked=has("--masked"),unate=has("--unate")||masked,priority=has("--priority")||unate,prefix=has("--prefix")||priority,lazy=priority||has("--lazy"),reverse=has("--reverse")||prefix,forward=has("--forward"),guard=has("--root-guard")||forward||reverse;
 console.log(has("--emit-agda")?agdaText(guard,forward,reverse,prefix,lazy,priority,unate,masked):JSON.stringify(campaign(guard,forward,reverse,prefix,lazy,priority,unate,masked),null,2));
}
