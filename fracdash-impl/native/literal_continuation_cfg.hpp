#pragma once
// Fixed finite valuation-rule compiler for statically valid typed u8 CFGs
// with unbounded source continuation depth (finite physical resource policy).
// Reuse the original CFG compiler and wide_affine_transfer, not a hybrid
// direct register write. Sentinel radix stack: S=1 empty; a frame appends
// each saved register in its exact 256-state fibre, then a call-site block.
// The older padded base-729 chart remains an explicit comparison policy.
// Both use the SAME balanced-ternary valuation carrier.
// Classical radix-stack/CFG compilation, Conway FRACTRAN, FRACDASH leaps;
// DASHI signed coordinate and original-clock integration.
#include "typed_cfg_fractran.hpp"
#include "wide_affine_transfer.hpp"

namespace dashi::fractran::literal_continuation {
namespace C=cfg;
namespace G=graph;
namespace T=typed;
using wide::Nat;
enum class Packing { dense, padded };
inline void need(bool b,const char* m){if(!b)throw std::invalid_argument(m);}
struct IndexedCellEmission {
    unsigned index;
    std::size_t ordinal,port,src,dst;
    C::EmissionRange body;
};
struct IndexedEmission {
    std::size_t pc,dispatch,auxiliary;
    std::vector<IndexedCellEmission> cells;
};
struct Layout{
    T::Program source;
    C::CompiledCFG base;
    std::vector<G::DrainSpec> drainRequests;
    G::GuardFibres guardRequests;
    std::vector<C::EmissionRange> wideSourceRows;
    C::EmissionRange sharedReturnRows;
    std::size_t returnEntry=0,returnDispatch=0;
    std::vector<std::size_t> callEntries,callResumes,successAuxiliaries;
    std::vector<IndexedEmission> indexed;
    std::vector<std::size_t> sites,trapPc;
    std::vector<T::Fault> trapFault;
    std::size_t stack=0,work=0,arg=0,siteLane=0;
    unsigned wordRadix=256,siteRadix=1;
    Packing packing=Packing::dense;
    bool epochs=false;
    std::size_t currentGeneration=0,nextGeneration=0,generationRank=0,generationDigit=0;
};
// Validate the indexed address map independently of its guard shape.
// The source descriptor determines which actual memory lane is accessed;
// the original table must have exactly the requested clear/capture/
// restore/auxiliary transfer and the complete descending guard fibre.
inline void validateIndexedEmission(const Layout& l,const IndexedEmission& e){
    const auto& row=l.source.at(e.pc);
    const bool load=row.op==T::Op::loadIndexed;
    need(load||row.op==T::Op::storeIndexed,"indexed emission opcode");
    const auto& p=l.base.rules;
    const auto range=l.wideSourceRows.at(e.pc);
    need(range.last<=p.rules.size()&&range.first<=range.last&&range.last-range.first>=4,"indexed source range");
    const auto entry=range.first;
    need(p.index.at(e.pc)==std::vector<std::size_t>{entry}&&
         p.rules[entry].source==e.pc&&p.rules[entry].delta.empty()&&
         p.rules[entry+1].source==p.rules[entry].target&&p.rules[entry+1].target==e.dispatch&&
         p.rules[entry+1].delta.empty(),"indexed original admission");
    const auto index=load?row.a:row.b,base=load?row.b:row.dst;
    const auto extent=row.literal;
    need(e.auxiliary<l.base.source.size()&&e.auxiliary>=l.source.size(),"indexed auxiliary");
    const auto& aux=l.base.source[e.auxiliary];
    need(aux.op==T::Op::jump&&aux.yes==row.yes,"indexed auxiliary source edge");
    C::validateJumpEmission(l.base,e.auxiliary);
    G::validateDescendingGuard(l.guardRequests,e.dispatch,extent==256?255:extent);
    const auto& guards=l.guardRequests.at(e.dispatch);
    const std::size_t skip=extent<256?1:0;
    need(e.cells.size()==extent,"indexed emission cell coverage");
    if(skip){
        const auto& a=guards.front();
        need(a.ordinal==entry+2,"indexed original fault order");
        need(a.lane==index&&a.target==l.trapPc.at(e.pc)&&a.threshold==extent&&
             a.extra.empty()&&(extent==0||a.restore),"indexed fault arm");
    }
    for(std::size_t j=0;j<e.cells.size();++j){
        const auto& cell=e.cells[j];const auto& a=guards[j+skip];
        const std::size_t k=extent-1-j,address=l.base.registers+base+k;
        const auto src=load?address:row.a,dst=load?row.dst:address;
        need(cell.index==k&&cell.src==src&&cell.dst==dst&&cell.ordinal==a.ordinal&&
             cell.port==a.target&&a.lane==index&&a.threshold==k&&a.restore&&a.extra.empty(),"indexed original cell mapping");
        const auto expectedOrdinal=j?e.cells[j-1].body.last:entry+2+2*skip;
        need(cell.ordinal==expectedOrdinal,"indexed contiguous source range");
        const auto i=cell.body.first;
        need(i==a.ordinal+2&&cell.body.last>=i&&cell.body.last-i==14&&cell.body.last<=range.last,"indexed action range");
        const auto next=p.rules[i+3].target,restore=p.rules[i+7].target,done=p.rules[i+11].target;
        G::validatePrivateDrain(p,{i,cell.port,next,{{dst,1,true}}},l.base.source.size());
        G::validatePrivateDrain(p,{i+4,next,restore,{{src,1,true},{l.work,1,false},{dst,1,false}}},l.base.source.size());
        G::validatePrivateDrain(p,{i+8,restore,done,{{l.work,1,true},{src,1,false}}},l.base.source.size());
        need(p.rules[i+12].source==done&&p.rules[i+12].delta.empty()&&
             p.rules[i+13].source==p.rules[i+12].target&&p.rules[i+13].target==e.auxiliary&&p.rules[i+13].delta.empty(),"indexed action publication");
    }
    need(range.last==(e.cells.empty()?entry+4:e.cells.back().body.last),"indexed source range end");
}
// Consume the original ordinal region against source-selected stage
// descriptors. No numerical execution, inferred frame width or alternative
// emitter. At each step the actual row supplies the fresh successor port.
class ContinuationRegion {
    const Layout& l;
    const G::Compiled& p;
    std::size_t i,end;
public:
    ContinuationRegion(const Layout& layout,C::EmissionRange range)
      :l(layout),p(l.base.rules),i(range.first),end(range.last){
        need(i<=end&&end<=p.rules.size()&&i%2==0&&end%2==0,"continuation region range");
    }
    std::size_t ordinal()const{return i;}
    void finish()const{need(i==end,"unconsumed continuation rows");}
    std::size_t pair(std::size_t q,std::vector<G::Delta> first={},std::vector<G::Delta> second={}){
        need(end-i>=2,"continuation pair range");
        const auto& a=p.rules[i];const auto& b=p.rules[i+1];
        need(a.source==q&&a.target==b.source&&a.delta==first&&b.delta==second,"continuation pair correspondence");
        i+=2;return b.target;
    }
    void to(std::size_t q,std::size_t t,std::vector<G::Delta> d={}){
        need(pair(q,std::move(d))==t,"continuation pair target");
    }
    std::size_t guard(std::size_t q,std::size_t lane,unsigned k,bool restore=false){
        const auto& arms=l.guardRequests.at(q);
        const auto a=std::find_if(arms.begin(),arms.end(),[&](const auto& x){return x.ordinal==i;});
        need(a!=arms.end()&&a->lane==lane&&a->threshold==k&&a->extra.empty()&&
             (k==0||a->restore==restore),"continuation guard request");
        const auto target=pair(q,a->first(),a->second());
        need(target==a->target,"continuation guard target");return target;
    }
    std::size_t drain(std::size_t q,std::size_t src,unsigned k=1,std::vector<G::Delta> gain={}){
        need(end-i>=4,"continuation drain range");
        gain.insert(gain.begin(),{src,k,true});
        const auto t=p.rules[i+3].target;
        G::validatePrivateDrain(p,{i,q,t,std::move(gain)},l.base.source.size());
        i+=4;return t;
    }
    std::size_t move(std::size_t q,std::size_t src,std::size_t dst,unsigned take=1,unsigned give=1){
        return drain(q,src,take,{{dst,give,false}});
    }
    std::size_t copy(std::size_t q,std::size_t src,std::size_t dst){
        return move(drain(q,src,1,{{l.work,1,false},{dst,1,false}}),l.work,src);
    }
    std::size_t scale(std::size_t q,std::size_t rank,unsigned radix){
        return move(move(q,rank,l.work,1,radix),l.work,rank);
    }
    std::size_t push(std::size_t q,std::size_t rank,std::size_t digit,unsigned radix){
        return move(scale(q,rank,radix),digit,rank);
    }
    std::size_t pop(std::size_t q,std::size_t rank,std::size_t digit,unsigned radix){
        return move(move(move(q,rank,l.work,radix),rank,digit),l.work,rank);
    }
    std::size_t generationPush(std::size_t q){
        const auto c=l.currentGeneration,n=l.nextGeneration,r=l.generationRank,d=l.generationDigit;
        const auto loop=pair(scale(q,r,3));
        auto bit=guard(loop,c,1,true);auto done=guard(loop,c,0);
        need(l.guardRequests.at(loop).size()==2,"generation push dispatch extent");
        bit=pop(bit,c,d,2);bit=scale(bit,r,3);
        bit=pair(bit,{{r,1,false}});
        to(move(bit,d,r),loop);
        done=copy(done,n,c);return pair(done,{{n,1,false}});
    }
    std::size_t generationPop(std::size_t q){
        const auto c=l.currentGeneration,r=l.generationRank,d=l.generationDigit;
        const auto loop=pair(drain(q,c));
        const auto dispatch=pop(loop,r,d,3);
        const auto one=guard(dispatch,d,2),zero=guard(dispatch,d,1),done=guard(dispatch,d,0);
        G::validateDescendingGuard(l.guardRequests,dispatch,2);
        to(scale(one,c,2),loop,{{c,1,false}});
        to(scale(zero,c,2),loop);return done;
    }
};
inline void validateContinuationEmissions(const Layout& l){
    const auto& p=l.base.rules;
    const auto regs=l.base.registers;
    need(l.callEntries.size()==l.sites.size()&&l.callResumes.size()==l.sites.size()&&
         l.wideSourceRows.size()==l.source.size(),"continuation descriptor extent");
    auto auxiliary=[&](std::size_t q,const T::Edge& edge){
        need(q>=l.source.size()&&q<l.base.source.size(),"continuation auxiliary port");
        const auto& r=l.base.source[q];need(r.op==T::Op::jump&&r.yes==edge,"continuation auxiliary source edge");
        C::validateJumpEmission(l.base,q);
    };
    {
        ContinuationRegion reader(l,l.sharedReturnRows);
        auto q=l.returnEntry;
        if(l.siteRadix>1)q=reader.pop(q,l.stack,l.siteLane,l.siteRadix);
        for(std::size_t j=regs;j-->0;)q=reader.pop(q,l.stack,j,l.wordRadix);
        need(q==l.returnDispatch,"return dispatch port");
        G::validateDescendingGuard(l.guardRequests,q,static_cast<unsigned>(l.sites.size()));
        const auto invalid=reader.guard(q,l.siteLane,static_cast<unsigned>(l.sites.size()));
        need(invalid>=l.base.source.size()&&p.index.at(invalid).empty(),"invalid site terminal");
        for(std::size_t k=l.sites.size();k-->0;){
            const auto& site=l.source.at(l.sites[k]);
            need(site.op==T::Op::call||site.op==T::Op::callLocal,"return original site");
            auto body=reader.guard(q,l.siteLane,static_cast<unsigned>(k));
            if(site.op==T::Op::callLocal)
                for(std::size_t j=site.b;j-->0;){
                    body=reader.drain(body,regs+j);body=reader.pop(body,l.stack,regs+j,l.wordRadix);
                }
            body=reader.drain(body,site.dst);
            reader.to(reader.move(body,l.arg,site.dst),l.callResumes[k]);
            auxiliary(l.callResumes[k],site.no);
        }
        reader.finish();
    }
    std::size_t k=0;
    for(std::size_t pc=0;pc<l.source.size();++pc){
        const auto& row=l.source[pc];
        if(row.op!=T::Op::call&&row.op!=T::Op::callLocal&&row.op!=T::Op::ret&&row.op!=T::Op::halt)continue;
        ContinuationRegion reader(l,l.wideSourceRows[pc]);
        if(row.op==T::Op::call||row.op==T::Op::callLocal){
            need(k<l.sites.size()&&l.sites[k]==pc,"call source site order");
            need(p.index.at(pc)==std::vector<std::size_t>{reader.ordinal()},"call admission fibre");
            auto q=reader.copy(reader.pair(pc),row.a,l.arg);
            if(l.epochs)q=reader.generationPush(q);
            if(row.op==T::Op::callLocal)
                for(std::size_t j=0;j<row.b;++j)q=reader.push(q,l.stack,regs+j,l.wordRadix);
            for(std::size_t j=0;j<regs;++j)q=reader.push(q,l.stack,j,l.wordRadix);
            if(l.siteRadix>1)q=reader.scale(q,l.stack,l.siteRadix);
            q=reader.pair(q,k?std::vector<G::Delta>{{l.stack,static_cast<unsigned>(k),false}}:std::vector<G::Delta>{});
            reader.to(reader.move(q,l.arg,0),l.callEntries[k]);
            auxiliary(l.callEntries[k],row.yes);++k;
        }else if(row.op==T::Op::ret){
            need(l.guardRequests.at(pc).size()==2,"return source guard extent");
            auto q=reader.guard(pc,l.stack,3,true);
            need(reader.guard(pc,l.stack,0)==l.trapPc[pc],"return stack trap");
            q=reader.move(q,row.a,l.arg);
            if(l.epochs)q=reader.generationPop(q);
            for(std::size_t j=0;j<regs;++j)q=reader.drain(q,j);
            reader.to(q,l.returnEntry);
        }else{
            need(l.guardRequests.at(pc).size()==1,"halt source guard extent");
            need(reader.guard(pc,l.stack,3,true)==l.trapPc[pc],"halt stack trap");
        }
        reader.finish();
    }
    need(k==l.sites.size(),"unconsumed call sites");
}
// Detached generated-rule receiver. The inputs are private ports; this
// is NOT an admitted source reference instruction or a permission check.
struct AncestorEditPorts {
    std::size_t entry,success,failure,depth,value,suffix;
};
// Identity-gated detached receiver. A matching owner/holder does NOT
// by itself grant Rust loan authority. Source loan admission is separate.
struct GenerationEditPorts {
    AncestorEditPorts edit;
    std::size_t entry,owner,holder;
};
class Builder{
    Layout l_;
    std::vector<G::DrainSpec> drains_;
    G::GuardFibres guards_;
    void guard(std::size_t q,std::size_t target,std::size_t lane,unsigned threshold,bool restore=false,std::vector<G::Delta> extra={}){
        G::GuardArm a{p().rules.size(),target,lane,threshold,restore,std::move(extra)};
        pair(q,target,a.first(),a.second());guards_[q].push_back(std::move(a));
    }

    G::Compiled& p(){return l_.base.rules;}
    std::size_t fresh(){
        need(p().controls<1000000,"control cap");return p().controls++;
    }
    void pair(std::size_t q,std::size_t t,std::vector<G::Delta> d={},std::vector<G::Delta> e={}){
        auto mid=fresh();p().rules.push_back({q,mid,std::move(d)});
        p().rules.push_back({mid,t,std::move(e)});
    }
    std::size_t drain(std::size_t q,std::size_t from,unsigned take,std::vector<G::Delta> dst={}){
        auto next=fresh();std::vector<G::Delta> d{{from,take,true}};
        d.insert(d.end(),dst.begin(),dst.end());drains_.push_back({p().rules.size(),q,next,d});
        pair(q,q,std::move(d));pair(q,next);return next;
    }
    std::size_t move(std::size_t q,std::size_t from,std::size_t to,unsigned take=1,unsigned give=1){
        return drain(q,from,take,{{to,give,false}});
    }
    std::size_t scale(std::size_t q,unsigned radix){
        q=move(q,l_.stack,l_.work,1,radix);return move(q,l_.work,l_.stack);
    }
    std::size_t push(std::size_t q,std::size_t lane,unsigned radix){
        q=scale(q,radix);return move(q,lane,l_.stack);
    }
    // Divide by a small fixed radix, leaving the quotient in work and
    // remainder in stack. The receiver lane is zero on admitted paths.
    std::size_t pop(std::size_t q,std::size_t lane,unsigned radix){
        q=move(q,l_.stack,l_.work,radix,1);
        q=move(q,l_.stack,lane);return move(q,l_.work,l_.stack);
    }
    std::size_t copyAdd(std::size_t q,std::size_t src,std::size_t dst){
        q=drain(q,src,1,{{l_.work,1,false},{dst,1,false}});
        return move(q,l_.work,src);
    }
    std::size_t assign(std::size_t q,std::size_t src,std::size_t dst){
        return src==dst?q:copyAdd(drain(q,dst,1),src,dst);
    }
    // Generation stack: sentinel 1; append base-3 delimiter 0, then
    // binary digits least-significant first, encoded as trits 1 and 2.
    // Variable-length natural generations need no bounded word wrap.
    std::size_t scaleLane(std::size_t q,std::size_t lane,unsigned radix){
        q=move(q,lane,l_.work,1,radix);return move(q,l_.work,lane);
    }
    std::size_t popLane(std::size_t q,std::size_t lane,std::size_t digit,unsigned radix){
        q=move(q,lane,l_.work,radix,1);
        q=move(q,lane,digit);return move(q,l_.work,lane);
    }
    std::size_t pushGeneration(std::size_t q){
        const auto c=l_.currentGeneration,n=l_.nextGeneration,r=l_.generationRank,d=l_.generationDigit;
        q=scaleLane(q,r,3);
        auto loop=fresh(),digit=fresh(),end=fresh();
        pair(q,loop);guard(loop,digit,c,1,true);guard(loop,end,c,0);
        digit=popLane(digit,c,d,2);
        digit=scaleLane(digit,r,3);
        auto add=fresh();pair(digit,add,{{r,1,false}});
        pair(move(add,d,r),loop);
        // c is now zero. Copy the monotone issuance counter, then advance it.
        end=copyAdd(end,n,c);auto done=fresh();
        pair(end,done,{{n,1,false}});return done;
    }
    std::size_t popGeneration(std::size_t q){
        const auto c=l_.currentGeneration,r=l_.generationRank,d=l_.generationDigit;
        q=drain(q,c,1);
        auto loop=fresh(),done=fresh(),one=fresh(),zero=fresh();
        pair(q,loop);auto a=popLane(loop,r,d,3);
        // trit 2 -> bit 1; trit 1 -> bit 0; trit 0 -> delimiter.
        guard(a,one,d,2);
        guard(a,zero,d,1);
        guard(a,done,d,0);
        auto b=scaleLane(one,c,2);pair(b,loop,{{c,1,false}});
        pair(scaleLane(zero,c,2),loop);
        return done;
    }
    std::size_t trap(std::size_t pc,T::Fault fault){
        auto q=fresh();l_.trapPc[pc]=q;l_.trapFault[pc]=fault;return q;
    }
    std::size_t copyArg(std::size_t q,std::size_t reg){
        q=drain(q,reg,1,{{l_.work,1,false},{l_.arg,1,false}});
        return move(q,l_.work,reg);
    }
public:
    Builder(T::Program source,std::size_t regs,std::size_t mem,Packing packing,bool epochs=false){
        l_.packing=packing;l_.epochs=epochs;
        if(packing==Packing::padded){l_.wordRadix=729;l_.siteRadix=3;}
        need(!source.empty()&&source.size()<=10000,"source size");
        l_.source=std::move(source);auto skeleton=l_.source;const auto n=skeleton.size();
        l_.trapPc.resize(n,std::numeric_limits<std::size_t>::max());
        l_.trapFault.resize(n,T::Fault::none);
        std::vector<std::size_t> entries,resumes,success(n);
        auto validEdge=[&](const T::Edge& e){need(e.target<n,"source edge");};
        auto jump=[&](const T::Edge& e){
            validEdge(e);auto q=skeleton.size();T::Row row{};row.op=T::Op::jump;row.yes=e;
            skeleton.push_back(std::move(row));return q;
        };
        for(std::size_t i=0;i<n;++i){
            const auto& r=l_.source[i];
            switch(r.op){
            case T::Op::call:case T::Op::callLocal:
                need(r.a<regs&&r.dst<regs,"call registers");
                if(r.op==T::Op::callLocal)need(r.b<=mem,"local memory prefix");
                l_.sites.push_back(i);entries.push_back(jump(r.yes));resumes.push_back(jump(r.no));
                skeleton[i]=T::Row{T::Op::halt,0,0,0,0,{},{}};break;
            case T::Op::ret:
                need(r.a<regs,"return register");
                skeleton[i]=T::Row{T::Op::halt,0,0,0,0,{},{}};break;
            case T::Op::checkedAdd:
                need(r.a<regs&&r.b<regs&&r.dst<regs,"checked add registers");
                success[i]=jump(r.yes);skeleton[i]=T::Row{T::Op::halt,0,0,0,0,{},{}};break;
            case T::Op::loadIndexed:case T::Op::storeIndexed:{
                const bool load=r.op==T::Op::loadIndexed;
                const auto base=load?r.b:r.dst;
                need(r.a<regs&&(load?r.dst:r.b)<regs,"indexed registers");
                need(r.literal<=256&&base<=mem&&r.literal<=mem-base,"indexed extent");
                success[i]=jump(r.yes);skeleton[i]=T::Row{T::Op::halt,0,0,0,0,{},{}};break;}
            case T::Op::halt:break;
            case T::Op::branchZero:validEdge(r.no);[[fallthrough]];
            default:validEdge(r.yes);break;
            }
        }
        // Code index, not an arbitrary raw PC, is the finite stack alphabet.
        if(packing==Packing::padded){while(l_.siteRadix<l_.sites.size())l_.siteRadix*=3;}
        else l_.siteRadix=static_cast<unsigned>(std::max(std::size_t(1),l_.sites.size()));
        l_.base=C::compile(std::move(skeleton),regs,mem);
        drains_=l_.base.drainRequests;
        guards_=l_.base.guardRequests;
        l_.callEntries=entries;l_.callResumes=resumes;l_.successAuxiliaries=success;
        l_.sharedReturnRows.first=p().rules.size();
        l_.stack=p().scratch+1;l_.work=l_.stack+1;l_.arg=l_.stack+2;l_.siteLane=l_.stack+3;
        p().scratch=l_.siteLane;
        if(epochs){
            l_.currentGeneration=++p().scratch;l_.nextGeneration=++p().scratch;
            l_.generationRank=++p().scratch;l_.generationDigit=++p().scratch;
        }
        // Common return body. Every ret first saves its result, clears its
        // callee registers and enters this same finite control region.
        auto restore=fresh(),dispatch=restore;l_.returnEntry=restore;
        if(l_.siteRadix>1)dispatch=pop(dispatch,l_.siteLane,l_.siteRadix);
        for(std::size_t j=regs;j-->0;)dispatch=pop(dispatch,j,l_.wordRadix);
        // Descending exact remainder selection. Invalid site codes dead-end
        // in a distinguished nonboundary state; unreachable from valid seed.
        auto invalid=fresh();
        guard(dispatch,invalid,l_.siteLane,static_cast<unsigned>(l_.sites.size()));
        for(std::size_t k=l_.sites.size();k-->0;){
            auto q=fresh();
            guard(dispatch,q,l_.siteLane,static_cast<unsigned>(k));
            const auto& site=l_.source[l_.sites[k]];
            if(site.op==T::Op::callLocal){
                for(std::size_t j=site.b;j-->0;){
                    q=drain(q,regs+j,1);q=pop(q,regs+j,l_.wordRadix);
                }
            }
            q=drain(q,site.dst,1);
            q=move(q,l_.arg,l_.source[l_.sites[k]].dst);pair(q,resumes[k]);
        }
        G::validateDescendingGuard(guards_,dispatch,static_cast<unsigned>(l_.sites.size()));
        l_.returnDispatch=dispatch;l_.sharedReturnRows.last=p().rules.size();
        std::size_t k=0;
        for(std::size_t i=0;i<n;++i){
            const auto first=p().rules.size();
            const auto& row=l_.source[i];
            if(row.op==T::Op::call||row.op==T::Op::callLocal){
                auto q=fresh();pair(i,q);
                q=copyArg(q,row.a);
                if(epochs)q=pushGeneration(q);
                if(row.op==T::Op::callLocal)
                    for(std::size_t j=0;j<row.b;++j)q=push(q,regs+j,l_.wordRadix);
                for(std::size_t j=0;j<regs;++j)q=push(q,j,l_.wordRadix);
                if(l_.siteRadix>1)q=scale(q,l_.siteRadix);
                auto next=fresh();
                if(k)pair(q,next,{{l_.stack,static_cast<unsigned>(k),false}});
                else pair(q,next);
                q=move(next,l_.arg,0);pair(q,entries[k]);++k;
            }else if(row.op==T::Op::ret){
                auto q=fresh(),failure=trap(i,T::Fault::stack);
                // Sentinel 1 is the only empty value on admitted paths.
                guard(i,q,l_.stack,3,true);guard(i,failure,l_.stack,0);
                q=move(q,row.a,l_.arg);
                if(epochs)q=popGeneration(q);
                for(std::size_t j=0;j<regs;++j)q=drain(q,j,1);
                pair(q,restore);
            }else if(row.op==T::Op::checkedAdd){
                auto q=fresh();pair(i,q);
                q=copyAdd(q,row.a,l_.arg);q=copyAdd(q,row.b,l_.arg);
                auto overflow=fresh(),ok=fresh(),failure=trap(i,T::Fault::overflow);
                guard(q,overflow,l_.arg,256);guard(q,ok,l_.arg,0);
                // On fault discard only private sum scratch, never dst,
                // wrap witness, memory, effects or continuation.
                pair(drain(overflow,l_.arg,1),failure);
                ok=drain(ok,row.dst,1);ok=move(ok,l_.arg,row.dst);pair(ok,success[i]);
            }else if(row.op==T::Op::loadIndexed||row.op==T::Op::storeIndexed){
                const bool load=row.op==T::Op::loadIndexed;
                const auto index=load?row.a:row.b,base=load?row.b:row.dst;
                auto q=fresh(),failure=trap(i,T::Fault::memoryIndex);pair(i,q);
                IndexedEmission emission{i,q,success[i],{}};
                // Threshold guards in descending order, restoring the
                // tested index in a fresh stage BEFORE the selected action.
                // Zero extent faults unconditionally.
                if(row.literal==0){guard(q,failure,index,0);}
                else{
                    if(row.literal<256)guard(q,failure,index,row.literal,true);
                    for(unsigned k=row.literal;k-->0;){
                        auto action=fresh();const auto ordinal=p().rules.size();
                        guard(q,action,index,k,true);
                        const auto address=regs+base+k,begin=p().rules.size();
                        const auto src=load?address:row.a,dst=load?row.dst:address;
                        auto next=assign(action,src,dst);pair(next,success[i]);
                        emission.cells.push_back({k,ordinal,action,src,dst,{begin,p().rules.size()}});
                    }
                }
                G::validateDescendingGuard(guards_,q,row.literal==256?255:row.literal);
                l_.indexed.push_back(std::move(emission));
            }else if(row.op==T::Op::halt){
                auto failure=trap(i,T::Fault::stack);
                // Empty halt has no applicable fraction. Nonempty halt
                // traps with no change to stack/register/memory lanes.
                guard(i,failure,l_.stack,3,true);
            }
            l_.wideSourceRows.push_back({first,p().rules.size()});
        }
        p().index.assign(p().controls,{});
        for(std::size_t i=0;i<p().rules.size();++i)p().index.at(p().rules[i].source).push_back(i);
        G::validateGeneratedPairs(p(),l_.base.source.size());
        G::validateDrainInventory(p(),drains_,l_.base.source.size());
        G::validateGeneratedGuards(p(),guards_);
        // Only original source instructions and their dedicated terminal
        // traps may end a source macro. Auxiliary skeleton jumps and
        // private intermediate controls are not source observations.
        for(std::size_t i=0;i<n;++i){
            const auto op=l_.source[i].op;
            const auto& fibre=p().index[i];
            need(fibre.size()==(op==T::Op::ret?2u:1u),"source entry fibre");
            const auto expected=op==T::Op::ret||op==T::Op::halt?T::Fault::stack:
                op==T::Op::checkedAdd?T::Fault::overflow:
                op==T::Op::loadIndexed||op==T::Op::storeIndexed?T::Fault::memoryIndex:T::Fault::none;
            need(l_.trapFault[i]==expected,"source trap class");
            if(expected==T::Fault::none)
                need(l_.trapPc[i]==std::numeric_limits<std::size_t>::max(),"unexpected trap port");
            else need(l_.trapPc[i]>=l_.base.source.size()&&l_.trapPc[i]<p().controls&&
                p().index[l_.trapPc[i]].empty(),"nonterminal generated trap");
            if(op!=T::Op::ret&&op!=T::Op::halt)
                need(p().rules[fibre.front()].delta.empty(),"source entry modifies lane");
        }
    }
    // Append a finite original-rule macro for a fixed coordinate and
    // runtime ancestor depth. Its reverse stack uses the same radix chart,
    // but stores each frame's site AFTER its reversed words. Thus site
    // metadata is available before restoring the variable-width frame.
    // Admitted inputs: canonical rank, byte value, other scratch zero.
    // The depth is a consumed private request; value and all non-scratch
    // lanes are retained. This detached receiver grants no loan authority.
    AncestorEditPorts appendAncestorEdit(bool memory,std::size_t offset){
        need(!l_.sites.empty(),"ancestor edit needs call sites");
        const auto depth=++p().scratch,value=++p().scratch,suffix=++p().scratch;
        const auto entry=fresh(),success=fresh(),failure=fresh(),loop=fresh();
        const auto goodRestore=fresh(),badRestore=fresh(),invalid=fresh();
        auto pushOn=[&](std::size_t q,std::size_t stack,std::size_t digit,unsigned radix){
            q=move(q,stack,l_.work,1,radix);
            q=move(q,l_.work,stack);
            return move(q,digit,stack);
        };
        auto popOn=[&](std::size_t q,std::size_t stack,std::size_t digit,unsigned radix){
            q=move(q,stack,l_.work,radix,1);
            q=move(q,stack,digit);
            return move(q,l_.work,stack);
        };
        auto sitePop=[&](std::size_t q,std::size_t stack){
            return l_.siteRadix==1?q:popOn(q,stack,l_.siteLane,l_.siteRadix);
        };
        auto sitePush=[&](std::size_t q,std::size_t stack){
            return l_.siteRadix==1?q:pushOn(q,stack,l_.siteLane,l_.siteRadix);
        };
        auto dispatch=[&](std::size_t q,std::size_t k,std::size_t dest){
            guard(q,dest,l_.siteLane,static_cast<unsigned>(k),true);
        };
        auto owned=[&](std::size_t k){
            const auto& row=l_.source[l_.sites[k]];
            return row.op==T::Op::callLocal?row.b:std::size_t(0);
        };
        // Refuse a non-byte replacement before changing the rank.
        auto badValue=fresh();
        guard(entry,badValue,value,256,true);
        pair(drain(badValue,depth,1),failure);
        guard(entry,loop,value,0,false,{{suffix,1,false}});
        auto nonempty=fresh(),skip=fresh(),target=fresh();
        guard(loop,nonempty,l_.stack,2,true);
        guard(loop,badRestore,l_.stack,0);
        guard(nonempty,skip,depth,1);guard(nonempty,target,depth,0);
        const auto regs=l_.base.registers;
        for(bool selected:{false,true}){
            auto q=sitePop(selected?target:skip,l_.stack);
            guard(q,invalid,l_.siteLane,static_cast<unsigned>(l_.sites.size()));
            for(std::size_t k=l_.sites.size();k-->0;){
                auto a=fresh();dispatch(q,k,a);
                const auto n=owned(k);
                if(selected&&offset>=(memory?n:regs)){
                    pair(sitePush(a,l_.stack),badRestore);continue;
                }
                for(std::size_t j=0;j<regs+n;++j){
                    a=popOn(a,l_.stack,l_.arg,l_.wordRadix);
                    if(selected&&j==(memory?regs+n-1-offset:regs-1-offset))
                        a=assign(a,value,l_.arg);
                    a=pushOn(a,suffix,l_.arg,l_.wordRadix);
                }
                pair(sitePush(a,suffix),selected?goodRestore:loop);
            }
            G::validateDescendingGuard(guards_,q,static_cast<unsigned>(l_.sites.size()));
        }
        // Reopen reverse frames in LIFO order. The site is popped first,
        // then the words in original push order, then the site is appended
        // to the original rank. Both exits consume only private request
        // depth/suffix; refusal restores the entire original rank.
        for(bool ok:{false,true}){
            const auto restore=ok?goodRestore:badRestore;
            auto nonemptySuffix=fresh(),emptySuffix=fresh();
            guard(restore,nonemptySuffix,suffix,2,true);
            guard(restore,emptySuffix,suffix,0);
            auto q=sitePop(nonemptySuffix,suffix);
            guard(q,invalid,l_.siteLane,static_cast<unsigned>(l_.sites.size()));
            for(std::size_t k=l_.sites.size();k-->0;){
                auto a=fresh();dispatch(q,k,a);
                for(std::size_t j=0;j<regs+owned(k);++j){
                    a=popOn(a,suffix,l_.arg,l_.wordRadix);
                    a=pushOn(a,l_.stack,l_.arg,l_.wordRadix);
                }
                pair(sitePush(a,l_.stack),restore);
            }
            G::validateDescendingGuard(guards_,q,static_cast<unsigned>(l_.sites.size()));
            auto clear=drain(emptySuffix,suffix,1);
            pair(drain(clear,depth,1),ok?success:failure);
        }
        p().index.assign(p().controls,{});
        for(std::size_t i=0;i<p().rules.size();++i)p().index.at(p().rules[i].source).push_back(i);
        G::validateGeneratedPairs(p(),l_.base.source.size());
        G::validateDrainInventory(p(),drains_,l_.base.source.size());
        G::validateGeneratedGuards(p(),guards_);
        return {entry,success,failure,depth,value,suffix};
    }
    // Resolve stable owner identity to the actual current relative depth
    // using ordered rules alone. Copy the physical generation rank; never
    // edit it, the current generation, or the monotone issuance counter.
    // All private lanes except owner/holder/value are zero at entry.
    GenerationEditPorts appendGenerationEdit(bool memory,std::size_t offset){
        need(l_.epochs,"generation edit needs epoch carrier");
        const auto edit=appendAncestorEdit(memory,offset);
        const auto owner=++p().scratch,holder=++p().scratch,rank=++p().scratch;
        const auto candidate=++p().scratch,left=++p().scratch,right=++p().scratch;
        const auto entry=fresh(),refuse=fresh(),search=fresh(),found=fresh();
        const auto digit=l_.generationDigit;
        // Compare preserved natural-valued lanes with private scratch.
        // Pair cancellation uses two distinct consume coordinates.
        auto equal=[&](std::size_t q,std::size_t x,std::size_t y,std::size_t yes,std::size_t no){
            q=copyAdd(q,x,left);q=copyAdd(q,y,right);
            auto compare=fresh(),test=fresh(),dirty=fresh();
            pair(q,compare);
            pair(compare,compare,{{left,1,true},{right,1,true}});
            pair(compare,test);
            pair(test,dirty,{{left,1,true}});
            pair(test,dirty,{{right,1,true}});
            pair(test,yes);
            dirty=drain(dirty,left,1);pair(drain(dirty,right,1),no);
        };
        auto holderOK=fresh();
        equal(entry,holder,l_.currentGeneration,holderOK,refuse);
        pair(copyAdd(holderOK,l_.generationRank,rank),search);
        auto nonempty=fresh();
        guard(search,nonempty,rank,2,true);
        guard(search,refuse,rank,0);
        // Reopen exactly one generation using the base-3 delimiter
        // and least-significant-first bit word used by call/return.
        auto loop=fresh(),one=fresh(),zero=fresh(),decoded=fresh();
        pair(nonempty,loop);auto q=popLane(loop,rank,digit,3);
        guard(q,one,digit,2);guard(q,zero,digit,1);guard(q,decoded,digit,0);
        pair(scaleLane(one,candidate,2),loop,{{candidate,1,false}});
        pair(scaleLane(zero,candidate,2),loop);
        auto miss=fresh();
        equal(decoded,candidate,owner,found,miss);
        miss=drain(miss,candidate,1);pair(miss,search,{{edit.depth,1,false}});
        auto clean=drain(found,candidate,1);pair(drain(clean,rank,1),edit.entry);
        clean=drain(refuse,rank,1);clean=drain(clean,candidate,1);
        pair(drain(clean,edit.depth,1),edit.failure);
        p().index.assign(p().controls,{});
        for(std::size_t i=0;i<p().rules.size();++i)p().index.at(p().rules[i].source).push_back(i);
        G::validateGeneratedPairs(p(),l_.base.source.size());
        G::validateDrainInventory(p(),drains_,l_.base.source.size());
        G::validateGeneratedGuards(p(),guards_);
        return {edit,entry,owner,holder};
    }
    Layout finish(){
        l_.drainRequests=std::move(drains_);l_.guardRequests=std::move(guards_);
        std::size_t i=0;
        for(std::size_t pc=0;pc<l_.source.size();++pc){
            const auto op=l_.source[pc].op;
            if(op!=T::Op::loadIndexed&&op!=T::Op::storeIndexed)continue;
            need(i<l_.indexed.size()&&l_.indexed[i].pc==pc,"indexed descriptor coverage");
            validateIndexedEmission(l_,l_.indexed[i++]);
        }
        need(i==l_.indexed.size(),"extraneous indexed descriptors");
        C::validateEdgeInventory(l_.base);
        validateContinuationEmissions(l_);
        return std::move(l_);
    }
};
inline Layout compile(T::Program p,std::size_t regs,std::size_t mem,Packing packing=Packing::dense,bool epochs=false){
    return Builder(std::move(p),regs,mem,packing,epochs).finish();
}
inline std::pair<Layout,AncestorEditPorts> compileAncestorEdit(
    T::Program p,std::size_t regs,std::size_t mem,bool memory,std::size_t offset,
    Packing packing=Packing::dense){
    Builder b(std::move(p),regs,mem,packing);
    auto ports=b.appendAncestorEdit(memory,offset);
    return {b.finish(),ports};
}
inline std::pair<Layout,GenerationEditPorts> compileGenerationEdit(
    T::Program p,std::size_t regs,std::size_t mem,bool memory,std::size_t offset,
    Packing packing=Packing::dense){
    Builder b(std::move(p),regs,mem,packing,true);
    auto ports=b.appendGenerationEdit(memory,offset);
    return {b.finish(),ports};
}
inline G::State seed(const Layout& l,const T::State& s){
    need(s.status==T::Status::live&&s.fault==T::Fault::none&&s.stack.empty()&&s.effects.empty()&&s.wraps.empty(),"seed history");
    need(s.pc<l.source.size()&&s.regs.size()==l.base.registers&&s.memory.size()==l.base.memory,"seed layout");
    G::State g;g.pc=s.pc;g.lanes.resize(l.base.rules.scratch+1);
    for(std::size_t i=0;i<s.regs.size();++i)g.lanes[i]=s.regs[i].digits();
    for(std::size_t i=0;i<s.memory.size();++i)g.lanes[s.regs.size()+i]=s.memory[i].digits();
    g.lanes[l.stack]=wide::counter<Counter>(1);
    if(l.epochs){g.lanes[l.nextGeneration]=wide::counter<Counter>(1);
        g.lanes[l.generationRank]=wide::counter<Counter>(1);}
    return g;
}
inline std::optional<std::size_t> trapSource(const Layout& l,std::size_t q){
    for(std::size_t i=0;i<l.trapPc.size();++i)if(l.trapPc[i]==q)return i;
    return std::nullopt;
}
inline bool boundary(const Layout& l,const G::State& s){
    if(s.lanes.size()!=l.base.rules.scratch+1||(!trapSource(l,s.pc)&&s.pc>=l.source.size()))return false;
    if(s.lanes[l.stack].empty())return false;
    if(l.epochs&&(s.lanes[l.nextGeneration].empty()||s.lanes[l.generationRank].empty()))return false;
    for(std::size_t i=l.base.temp;i<s.lanes.size();++i)
        if(i!=l.stack&&!(l.epochs&&(i==l.currentGeneration||i==l.nextGeneration||i==l.generationRank))&&!s.lanes[i].empty())return false;
    return true;
}
struct Macro{
    std::size_t from=0;
    G::State endpoint;
    std::vector<wide::Segment> segments;
    Nat clock=0;
    bool halted=false;
    bool operator==(const Macro&)const=default;
};
inline std::optional<Macro> step(const Layout& l,const G::State& s,const Nat& budget){
    need(boundary(l,s)&&s.pc<l.source.size()&&budget>=0,"literal source boundary");
    const auto& p=l.base.rules;
    Macro m{s.pc,s,{},0,false};
    // Full scan is the original semantics; wide certificates independently
    // examine priority and shape. No indexed-only selection shortcut.
    auto e=G::scan(p,s);
    if(!e.second){need(l.source[s.pc].op==T::Op::halt,"unexpected source dead end");m.halted=true;return m;}
    do{
        need(m.segments.size()<1000000&&e.second&&e.first+1<p.rules.size(),"macro rule");
        wide::Segment w{{e.first,e.first+1},1};
        if(auto count=wide::count(p,m.endpoint,w);count&&*count>0)w.repeats=*count;
        const Nat cost=2*w.repeats;
        if(cost>budget-m.clock)return std::nullopt;
        auto out=wide::certify(p,m.endpoint,w,G::scan);need(bool(out),"macro certificate");
        m.clock+=cost;m.segments.push_back(std::move(w));m.endpoint=std::move(*out);
        if(m.endpoint.pc<l.source.size()||trapSource(l,m.endpoint.pc))break;
        e=G::scan(p,m.endpoint);
    }while(true);
    need(boundary(l,m.endpoint),"macro endpoint");return m;
}
inline bool verify(const Layout& l,const G::State& s,const Macro& m){
    try{auto actual=step(l,s,m.clock);return actual&&*actual==m;}
    catch(const std::exception&){return false;}
}
inline std::optional<G::State> point(const Layout& l,const G::State& s,const Macro& m,Nat k){
    if(k<0||k>m.clock||!verify(l,s,m))return std::nullopt;
    auto cur=s;
    for(const auto& w:m.segments){
        if(k<=2*w.repeats)return wide::reopen(l.base.rules,cur,w,k,G::scan);
        k-=2*w.repeats;auto next=wide::certify(l.base.rules,cur,w,G::scan);
        if(!next)return std::nullopt;
        cur=std::move(*next);
    }
    return k==0?std::optional<G::State>(cur):std::nullopt;
}
// Bounded receiver execution using the same original pair carrier.
// No source-level authority: callers may use this only with a detached
// generated table and a separately admitted request. A refused budget
// exposes no partial receiver endpoint. Legacy source macro/checkpoint
// policy remains unchanged.
struct ReceiverRun {
    G::State endpoint;
    std::vector<wide::Segment> segments;
    Nat clock=0;
    bool operator==(const ReceiverRun&)const=default;
};
inline std::optional<ReceiverRun> runReceiver(const Layout& l,const G::State& s,
    std::size_t success,std::size_t failure,const Nat& budget,bool multi=true){
    const auto& p=l.base.rules;
    need(budget>=0&&s.pc<p.controls&&s.lanes.size()==p.scratch+1&&
         success<p.controls&&failure<p.controls&&success!=failure,"receiver shape");
    ReceiverRun out{s,{},0};
    while(out.endpoint.pc!=success&&out.endpoint.pc!=failure){
        if(out.segments.size()>=1000000)return std::nullopt;
        const auto e=G::scan(p,out.endpoint);
        need(e.second&&e.first+1<p.rules.size(),"receiver original pair");
        wide::Segment w{{e.first,e.first+1},1};
        if(auto n=wide::count(p,out.endpoint,w,multi);n&&*n>0)w.repeats=*n;
        const Nat cost=2*w.repeats;
        if(cost>budget-out.clock)return std::nullopt;
        auto next=wide::certify(p,out.endpoint,w,G::scan,multi);
        need(bool(next),"receiver original certificate");
        out.clock+=cost;out.segments.push_back(std::move(w));out.endpoint=std::move(*next);
    }
    return out;
}
inline std::optional<G::State> receiverPoint(const Layout& l,const G::State& seed,
    std::size_t success,std::size_t failure,const ReceiverRun& receipt,Nat k,bool multi=true){
    if(k<0||k>receipt.clock)return std::nullopt;
    // Do not trust a caller-supplied endpoint, count or rule word.
    try{
        const auto actual=runReceiver(l,seed,success,failure,receipt.clock,multi);
        if(!actual||*actual!=receipt)return std::nullopt;
        auto cur=seed;
        for(const auto& w:receipt.segments){
            if(k<=2*w.repeats)return wide::reopen(l.base.rules,cur,w,k,G::scan,multi);
            k-=2*w.repeats;
            auto next=wide::certify(l.base.rules,cur,w,G::scan,multi);
            if(!next)return std::nullopt;
            cur=std::move(*next);
        }
        if(k==0)return cur;
    }catch(const std::exception&){}
    return std::nullopt;
}
// Independent structural epoch oracle; generation identity never depends
// on relative stack depth or current value rank. Compare to generated lanes
// at every admitted source boundary, including checkpoint replay.
struct EpochHistory {
    Nat current=0,next=1;
    std::vector<Nat> suspended;
    bool operator==(const EpochHistory&)const=default;
};
// Every live generation is distinct, strictly increasing along the
// suspended path, and below the monotonically issued next generation.
inline bool epochInvariant(const EpochHistory& e){
    if(e.current<0||e.next<=e.current)return false;
    Nat last=-1;
    for(const auto& g:e.suspended){
        if(g<=last||g>=e.current)return false;
        last=g;
    }
    return true;
}
inline EpochHistory epochStep(EpochHistory e,T::Op op,T::Status result){
    need(epochInvariant(e),"invalid epoch history");
    if(result==T::Status::trapped)return e;
    if(op==T::Op::call||op==T::Op::callLocal){
        e.suspended.push_back(e.current);e.current=e.next;++e.next;
    }else if(op==T::Op::ret){
        need(!e.suspended.empty(),"epoch return");e.current=e.suspended.back();e.suspended.pop_back();
    }
    return e;
}
inline Nat packEpochs(const std::vector<Nat>& generations){
    Nat rank=1;
    for(auto g:generations){
        need(g>=0,"negative generation");rank*=3;
        while(g!=0){rank=rank*3+(g%2)+1;g/=2;}
    }
    return rank;
}
inline bool epochMatches(const Layout& l,const G::State& s,const EpochHistory& e){
    return l.epochs&&epochInvariant(e)&&s.lanes.size()==l.base.rules.scratch+1&&
        wide::value(s.lanes[l.currentGeneration])==e.current&&
        wide::value(s.lanes[l.nextGeneration])==e.next&&
        wide::value(s.lanes[l.generationRank])==packEpochs(e.suspended);
}
inline std::optional<std::size_t> ownerDepth(const EpochHistory& e,const Nat& generation){
    if(!epochInvariant(e))return std::nullopt;
    for(std::size_t d=0;d<e.suspended.size();++d)
        if(e.suspended[e.suspended.size()-1-d]==generation)return d;
    return std::nullopt;
}
// Independent literal clock for every non-continuation source opcode.
// Count actual ordinary or wide auxiliary entry/exit, ordered guard,
// copy, clear and move stages; never consult compressed replay receipts.
// Phi values come from the AFTER-op, BEFORE-phi register snapshot.
inline std::optional<Nat> arithmeticSourceClock(const Layout& l,const T::State& source){
    const auto& row=l.source.at(source.pc);
    const auto op=row.op;
    auto regs=source.regs;
    auto val=[](const T::Word& w)->Nat{return wide::value(w.digits());};
    const T::Edge* edge=&row.yes;
    Nat cost=0;
    switch(op){
    case T::Op::constant:
        cost=2*val(regs.at(row.dst))+8;regs.at(row.dst)=T::Word(row.literal);break;
    case T::Op::add:{
        const Nat sum=val(regs.at(row.a))+val(regs.at(row.b));
        const Nat residual=sum%256;
        const Nat wrap=!source.wraps.empty()&&source.wraps.back()?1:0;
        cost=4*sum+2*wrap+2*val(regs.at(row.dst))+2*residual+20;
        regs.at(row.dst)=T::Word(residual.convert_to<unsigned>());break;}
    case T::Op::checkedAdd:{
        const Nat sum=val(regs.at(row.a))+val(regs.at(row.b));
        if(sum>=256)return Nat(6*sum-496);
        cost=6*sum+2*val(regs.at(row.dst))+22;
        regs.at(row.dst)=T::Word(sum.convert_to<unsigned>());break;}
    case T::Op::load:{
        const auto& word=source.memory.at(row.a);
        cost=2*val(regs.at(row.dst))+4*val(word)+10;regs.at(row.dst)=word;break;}
    case T::Op::store:
        cost=2*val(source.memory.at(row.dst))+4*val(regs.at(row.a))+10;break;
    case T::Op::loadIndexed:case T::Op::storeIndexed:{
        const bool load=op==T::Op::loadIndexed;
        const Nat index=val(regs.at(load?row.a:row.b));
        if(index>=row.literal)return Nat(4);
        const auto addr=(load?row.b:row.dst)+index.convert_to<std::size_t>();
        const auto& word=source.memory.at(addr);
        if(load){
            cost=2*val(regs.at(row.dst))+4*val(word)+16;regs.at(row.dst)=word;
        }else cost=2*val(word)+4*val(regs.at(row.a))+16;
        break;}
    case T::Op::jump:cost=4;break;
    case T::Op::branchZero:
        cost=6;edge=regs.at(row.a).zero()?&row.yes:&row.no;break;
    case T::Op::emit:{
        const Nat previous=source.effects.empty()?Nat(0):val(source.effects.back());
        cost=2*previous+4*val(regs.at(row.a))+10;break;}
    default:return std::nullopt;
    }
    for(const auto& p:edge->phi)
        cost+=6*val(regs.at(p.src))+2*val(regs.at(p.dst))+8;
    return cost;
}
// Original call-site codes are historical identities. Two different
// sites can decode to equal source Frame values (same resume and dst).
// Reconstruct the code path from actual source occurrences, not by
// inverting the projected Frame or guessing from its saved words.
using SiteHistory=std::vector<std::size_t>;
inline SiteHistory siteStep(const Layout& l,SiteHistory sites,const T::State& before,const T::State& after){
    if(after.status==T::Status::trapped)return sites;
    const auto op=l.source.at(before.pc).op;
    if(op==T::Op::call||op==T::Op::callLocal){
        const auto it=std::find(l.sites.begin(),l.sites.end(),before.pc);
        need(it!=l.sites.end(),"missing original call site");
        sites.push_back(static_cast<std::size_t>(it-l.sites.begin()));
    }else if(op==T::Op::ret){
        need(!sites.empty(),"site history return");sites.pop_back();
    }
    return sites;
}
inline std::optional<Nat> packSourceFrames(const Layout& l,const T::State& source,const SiteHistory& sites){
    if(sites.size()!=source.stack.size()||l.wordRadix<256||!l.siteRadix)return std::nullopt;
    Nat rank=1;
    for(std::size_t j=0;j<sites.size();++j){
        const auto site=sites[j];if(site>=l.sites.size()||site>=l.siteRadix)return std::nullopt;
        const auto& row=l.source.at(l.sites[site]);const auto& frame=source.stack[j];
        if(row.op!=T::Op::call&&row.op!=T::Op::callLocal)return std::nullopt;
        const auto owned=row.op==T::Op::callLocal?row.b:0;
        if(frame.dst!=row.dst||frame.resume!=row.no||frame.saved.size()!=l.base.registers||
           frame.savedMemory.size()!=owned)return std::nullopt;
        for(const auto& w:frame.savedMemory)rank=rank*l.wordRadix+wide::value(w.digits());
        for(const auto& w:frame.saved)rank=rank*l.wordRadix+wide::value(w.digits());
        rank=rank*l.siteRadix+site;
    }
    return rank;
}
// Independent continuation clock, computed from original source words,
// original site history and issuance history, never from graph segments.
// Arithmetic on ranks is arbitrary precision. This is an oracle, not
// an alternate execution engine or a physical running-time estimate.
inline std::optional<Nat> continuationSourceClock(const Layout& l,const T::State& t,
        const SiteHistory& sites,const EpochHistory& e){
    const auto& row=l.source.at(t.pc);const auto op=row.op;
    if(op!=T::Op::call&&op!=T::Op::callLocal&&op!=T::Op::ret&&op!=T::Op::halt)return std::nullopt;
    auto packed=packSourceFrames(l,t,sites);need(bool(packed),"clock frame chart");
    if(l.epochs)need(epochInvariant(e)&&e.suspended.size()==t.stack.size(),"clock epoch chart");
    if(op==T::Op::halt)return Nat(t.stack.empty()?0:2);
    if(op==T::Op::ret&&t.stack.empty())return Nat(2);
    Nat rank=*packed,cost=2;
    auto val=[](const T::Word& w)->Nat{return wide::value(w.digits());};
    auto scale=[&](Nat& x,unsigned radix){cost+=2*(x+x*radix)+4;x*=radix;};
    auto push=[&](Nat& x,unsigned radix,const Nat& d){scale(x,radix);cost+=2*d+2;x+=d;};
    auto pop=[&](Nat& x,unsigned radix)->Nat{
        Nat q=x/radix,d=x%radix;cost+=2*(2*q+d)+6;x=q;return d;
    };
    auto phi=[&](const std::vector<T::Word>& snapshot,const T::Edge& edge){
        cost+=4; // auxiliary admission and final edge pair
        for(const auto& p:edge.phi)cost+=6*val(snapshot.at(p.src))+2*val(snapshot.at(p.dst))+8;
    };
    if(op==T::Op::call||op==T::Op::callLocal){
        const Nat argument=val(t.regs.at(row.a));cost+=4*argument+4;
        if(l.epochs){
            Nat generation=e.current,grank=packEpochs(e.suspended);
            scale(grank,3);cost+=2;
            while(generation!=0){
                cost+=2;const Nat bit=pop(generation,2);
                scale(grank,3);cost+=2;++grank;
                cost+=2*bit+2;grank+=bit;cost+=2;
            }
            cost+=2+4*e.next+4+2;
        }
        if(op==T::Op::callLocal)
            for(std::size_t j=0;j<row.b;++j)push(rank,l.wordRadix,val(t.memory.at(j)));
        for(const auto& w:t.regs)push(rank,l.wordRadix,val(w));
        if(l.siteRadix>1)scale(rank,l.siteRadix);
        cost+=2+2*argument+2+2;
        auto snapshot=t.regs;for(auto& w:snapshot)w=T::Word(0);
        snapshot.at(0)=t.regs.at(row.a);phi(snapshot,row.yes);
        return cost;
    }
    const Nat result=val(t.regs.at(row.a));cost+=2*result+2;
    if(l.epochs){
        Nat grank=packEpochs(e.suspended),acc=0;
        cost+=2*e.current+2+2;
        for(;;){
            const Nat trit=pop(grank,3);cost+=2;
            if(trit==0)break;
            scale(acc,2);cost+=2;acc+=trit-1;
        }
        need(acc==e.suspended.back(),"clock generation inverse");
    }
    for(std::size_t j=0;j<t.regs.size();++j)cost+=2*(j==row.a?Nat(0):val(t.regs[j]))+2;
    cost+=2;
    const auto site=sites.back();
    if(l.siteRadix>1)need(pop(rank,l.siteRadix)==site,"clock site inverse");
    const auto& frame=t.stack.back();
    for(std::size_t j=frame.saved.size();j-->0;)need(pop(rank,l.wordRadix)==val(frame.saved[j]),"clock register inverse");
    cost+=2; // selected site guard
    for(std::size_t j=frame.savedMemory.size();j-->0;){
        cost+=2*val(t.memory.at(j))+2;
        need(pop(rank,l.wordRadix)==val(frame.savedMemory[j]),"clock owned inverse");
    }
    cost+=2*val(frame.saved.at(frame.dst))+2+2*result+2+2;
    auto snapshot=frame.saved;snapshot.at(frame.dst)=t.regs.at(row.a);
    phi(snapshot,frame.resume);return cost;
}
// Exhaustive admitted-source clock gate. Unsupported operations must
// not silently skip the independent check when the compiler grows.
inline Nat sourceClock(const Layout& l,const T::State& t,
        const SiteHistory& sites,const EpochHistory& epochs){
    if(auto cost=arithmeticSourceClock(l,t))return *cost;
    if(auto cost=continuationSourceClock(l,t,sites,epochs))return *cost;
    throw std::logic_error("no independent source clock for opcode");
}
// Exact complete valuation relation at an independently interpreted
// source boundary. The occurrence/status is not recovered from the
// valuation alone. Last effect/wrap lanes are projections of the
// retained source logs; history itself remains in source replay.
inline bool sourceMatches(const Layout& l,const G::State& s,const T::State& t,const SiteHistory& sites){
    if(!boundary(l,s)||t.pc>=l.source.size()||t.regs.size()!=l.base.registers||t.memory.size()!=l.base.memory)return false;
    const auto trap=trapSource(l,s.pc);
    if(t.status==T::Status::trapped){
        if(!trap||*trap!=t.pc||l.trapFault[t.pc]!=t.fault)return false;
    }else{
        if(trap||s.pc!=t.pc||t.fault!=T::Fault::none)return false;
        if(t.status==T::Status::halted&&(l.source[t.pc].op!=T::Op::halt||!t.stack.empty()||G::scan(l.base.rules,s).second))return false;
    }
    for(std::size_t i=0;i<t.regs.size();++i)if(s.lanes[i]!=t.regs[i].digits())return false;
    for(std::size_t i=0;i<t.memory.size();++i)if(s.lanes[t.regs.size()+i]!=t.memory[i].digits())return false;
    const Nat wrap=!t.wraps.empty()&&t.wraps.back()?1:0;
    if(wide::value(s.lanes[l.base.wrap])!=wrap)return false;
    const Nat effect=t.effects.empty()?Nat(0):wide::value(t.effects.back().digits());
    if(wide::value(s.lanes[l.base.effect])!=effect)return false;
    auto rank=packSourceFrames(l,t,sites);
    return rank&&wide::value(s.lanes[l.stack])==*rank;
}
// The original finite mixed-radix carrier has site-dependent frame
// width. Reopen an ancestor without materialising unrelated frame words.
// PNPStandardStackCandidateRunExact retains the analogous extent on the
// source tape. These are host-side numeric observer operations, NOT
// generated rule execution or authority to write a live activation.
struct RankSlice {
    Nat prefix, suffix, suffixScale, frameDigits, frameScale;
    std::size_t site, owned;
};
inline Nat rankPower(unsigned radix,std::size_t n){
    Nat result=1;for(std::size_t i=0;i<n;++i)result*=radix;return result;
}
inline std::optional<RankSlice> reopenAncestor(const Layout& l,const Nat& rank,std::size_t depth){
    if(rank<1||l.sites.empty()||l.siteRadix==0||l.wordRadix<256)return std::nullopt;
    Nat current=rank,scale=1;
    for(std::size_t skipped=0;;++skipped){
        if(current<=1)return std::nullopt;
        const auto site=(current%l.siteRadix).convert_to<std::size_t>();
        if(site>=l.sites.size())return std::nullopt;
        const auto& row=l.source[l.sites[site]];
        const auto owned=row.op==T::Op::callLocal?row.b:0;
        const Nat frameScale=rankPower(l.wordRadix,l.base.registers+owned)*l.siteRadix;
        const Nat prefix=current/frameScale,digits=current%frameScale;
        if(prefix<1)return std::nullopt;
        if(skipped==depth){
            return RankSlice{prefix,rank%scale,scale,digits,frameScale,site,owned};
        }
        scale*=frameScale;current=prefix;
    }
}
inline Nat closeAncestor(const RankSlice& s){
    return (s.prefix*s.frameScale+s.frameDigits)*s.suffixScale+s.suffix;
}
inline std::optional<unsigned> ancestorWord(const Layout& l,const RankSlice& s,bool memory,std::size_t offset){
    const auto regs=l.base.registers;
    if(offset>=(memory?s.owned:regs))return std::nullopt;
    const std::size_t exponent=memory?regs+s.owned-1-offset:regs-1-offset;
    const Nat weight=rankPower(l.wordRadix,exponent)*l.siteRadix;
    const auto value=((s.frameDigits/weight)%l.wordRadix).convert_to<unsigned>();
    if(value>255)return std::nullopt;
    return value;
}
// Candidate numeric edit; caller must supply actual generation, lifetime
// and permissions before any future generated macro can commit it.
inline std::optional<Nat> replaceAncestorWord(const Layout& l,const Nat& rank,std::size_t depth,bool memory,std::size_t offset,unsigned value){
    if(value>255)return std::nullopt;
    auto s=reopenAncestor(l,rank,depth);if(!s)return std::nullopt;
    auto old=ancestorWord(l,*s,memory,offset);if(!old)return std::nullopt;
    const auto regs=l.base.registers;
    const std::size_t exponent=memory?regs+s->owned-1-offset:regs-1-offset;
    const Nat weight=rankPower(l.wordRadix,exponent)*l.siteRadix;
    s->frameDigits+=(Nat(value)-Nat(*old))*weight;
    return closeAncestor(*s);
}
// Observer is separate from all rule execution. Decode only for source
// comparison/replay; no whole-stack integer is used as a FRACTRAN integer.
inline T::State observe(const Layout& l,const Macro& m,const T::State& previous){
    T::State t=previous;const auto& s=m.endpoint;t.pc=s.pc;
    if(auto q=trapSource(l,s.pc)){t.pc=*q;t.status=T::Status::trapped;t.fault=l.trapFault[*q];}
    else if(m.halted)t.status=T::Status::halted;
    for(std::size_t i=0;i<t.regs.size();++i)t.regs[i]=T::Word(C::readWord(s.lanes[i]));
    for(std::size_t i=0;i<t.memory.size();++i)t.memory[i]=T::Word(C::readWord(s.lanes[t.regs.size()+i]));
    if(l.source[m.from].op==T::Op::add)t.wraps.push_back(C::readWord(s.lanes[l.base.wrap])!=0);
    if(l.source[m.from].op==T::Op::emit)t.effects.emplace_back(C::readWord(s.lanes[l.base.effect]));
    t.stack.clear();Nat n=wide::value(s.lanes[l.stack]);
    while(n>1){
        auto site=(n%l.siteRadix).convert_to<std::size_t>();n/=l.siteRadix;
        need(site<l.sites.size(),"stack site");const auto& row=l.source[l.sites[site]];
        T::Frame f{row.no,row.dst,{}};f.saved.resize(t.regs.size());
        for(std::size_t j=t.regs.size();j-->0;){
            auto v=(n%l.wordRadix).convert_to<unsigned>();n/=l.wordRadix;need(v<=255,"saved word");f.saved[j]=T::Word(v);
        }
        if(row.op==T::Op::callLocal){
            f.savedMemory.resize(row.b);
            for(std::size_t j=row.b;j-->0;){
                auto v=(n%l.wordRadix).convert_to<unsigned>();n/=l.wordRadix;
                need(v<=255,"saved memory word");f.savedMemory[j]=T::Word(v);
            }
        }
        t.stack.push_back(std::move(f));
    }
    need(n==1,"stack sentinel");std::reverse(t.stack.begin(),t.stack.end());return t;
}
} // namespace dashi::fractran::literal_continuation
