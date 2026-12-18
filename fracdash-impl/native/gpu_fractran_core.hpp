#pragma once
// Exact bounded-width device lowering of the existing ordered FRACTRAN table.
// Conway fractions; FRACDASH affine cycles; DASHI device correspondence.
// No source interpreter and no floating point. Width refusal is transactional.
#include <cstdint>
#ifdef __HIPCC__
#define HF_HD __host__ __device__
#else
#define HF_HD
#endif
namespace dashi::fractran::gpu {
using U=std::uint32_t; using D=std::uint64_t;
constexpr U none=~U(0), maxWords=128;
enum Stop:U { prefix=0, dead=1, width=2 };
struct Delta { U lane,count,consume; };
struct Rule { U target,begin,end,cycleReturn; };
struct Table { const Rule* rules;const Delta* deltas;const U* offsets;const U* ordinals;U controls,lanes,words; };
struct Job { U pc,used,stop; };
struct Trace { U first,second; }; // repeat limbs stored in separate trace buffer
HF_HD inline bool geSmall(const U* a,U n,U b){
    for(U i=1;i<n;++i)if(a[i])return true;
    return a[0]>=b;
}
HF_HD inline void quotient(const U* a,U n,U divisor,U* q){
    D rem=0;for(U i=n;i-->0;){D x=(rem<<32)|a[i];q[i]=U(x/divisor);rem=x%divisor;}
}
// Preflight and commit use identical arithmetic. No write in preflight.
// Calculate a +/- multiplier * count, allowing no final carry/borrow.
HF_HD inline bool change(U* a,const U* k,U n,U count,bool sub,bool commit){
    D carry=0;U borrow=0;
    for(U i=0;i<n;++i){
        D p=D(k[i])*count+carry;U lo=U(p);carry=p>>32;
        if(sub){D x=D(lo)+borrow;U next=U(D(a[i])<x);if(commit)a[i]=U(D(a[i])-x);borrow=next;}
        else {D x=D(a[i])+lo+borrow;if(commit)a[i]=U(x);borrow=U(x>>32);}
    }
    return carry==0&&borrow==0;
}
HF_HD inline U choose(const Table& t,const U* lanes,U pc){
    for(U j=t.offsets[pc];j<t.offsets[pc+1];++j){
        U i=t.ordinals[j];auto r=t.rules[i];bool enabled=true;
        for(U x=r.begin;x<r.end;++x){auto d=t.deltas[x];
            if(d.consume&&!geSmall(lanes+D(d.lane)*t.words,t.words,d.count)){enabled=false;break;}
        }
        if(enabled)return i;
    }
    return none;
}
// A cycle is admitted only by the host's original wide::cycleShape.
// All other events are single original fractions, including return edges.
// Each job owns disjoint lane, clock, and trace storage.
HF_HD inline void run(const Table& t,Job& job,U* lanes,U* clock,Trace* trace,U* repeats,U budget){
    U k[maxWords];job.used=0;job.stop=prefix;
    for(U step=0;step<budget;++step){
        U i=choose(t,lanes,job.pc);
        if(i==none){job.stop=dead;return;}
        auto r=t.rules[i];for(U j=0;j<t.words;++j)k[j]=0;k[0]=1;
        U cost=1,target=r.target;
        if(r.cycleReturn!=none){
            for(U x=r.begin;x<r.end;++x){auto d=t.deltas[x];if(d.consume)
                quotient(lanes+D(d.lane)*t.words,t.words,d.count,k);}
            cost=2;target=job.pc;
        }
        bool ok=change(clock,k,t.words,cost,false,false);
        for(U x=r.begin;x<r.end;++x){auto d=t.deltas[x];
            if(!change(lanes+D(d.lane)*t.words,k,t.words,d.count,d.consume!=0,false))ok=false;}
        if(!ok){job.stop=width;return;}
        for(U x=r.begin;x<r.end;++x){auto d=t.deltas[x];
            change(lanes+D(d.lane)*t.words,k,t.words,d.count,d.consume!=0,true);}
        change(clock,k,t.words,cost,false,true);
        trace[step]={i,r.cycleReturn};
        for(U j=0;j<t.words;++j)repeats[D(step)*t.words+j]=k[j];
        job.pc=target;++job.used;
    }
}
} // namespace
#undef HF_HD
