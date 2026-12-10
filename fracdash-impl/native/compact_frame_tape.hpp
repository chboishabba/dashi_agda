#pragma once
// Native chart of HyperfabricContinuationTapeCodecExact, nine tags / two trits.
// A frame stores canonical signed words and a source-bound call-site identity.
// Physical storage is reversed so append/pop do not shift older frames.
// No whole-stack integer, no extra FRACTRAN fractions or kernel claim.
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace dashi::fractran::continuation {
using Trit=std::int8_t;
using Digits=std::vector<Trit>;
enum class Tag:unsigned {one,minus,zero,plus,empty,nilWords,consWords,nilFrames,consFrame};
inline void need(bool b,const char* why){if(!b)throw std::invalid_argument(why);}
inline bool canonical(const Digits& d){
    if(!d.empty()&&d.back()!=1)return false;
    for(auto t:d)if(t < -1||t > 1)return false;
    return true;
}
inline Digits siteDigits(std::size_t n){
    Digits d;
    while(n){
        auto r=n%3;n/=3;
        if(r==2){d.push_back(-1);++n;}else d.push_back(static_cast<Trit>(r));
    }
    return d;
}
inline std::size_t siteValue(const Digits& d){
    need(canonical(d),"site word");std::size_t n=0;
    constexpr auto max=std::numeric_limits<std::size_t>::max();
    for(auto i=d.rbegin();i!=d.rend();++i){
        if(*i==-1){
            need(n>0,"negative site");--n;
            need(n<=(max-2)/3,"site overflow");n=3*n+2;
        }else{
            const auto t=static_cast<std::size_t>(*i);
            need(n<=(max-t)/3,"site overflow");n=3*n+t;
        }
    }
    return n;
}
inline void emit(Digits& out,Tag t){
    const auto n=static_cast<unsigned>(t);
    out.push_back(static_cast<Trit>(static_cast<int>(n/3)-1));
    out.push_back(static_cast<Trit>(static_cast<int>(n%3)-1));
}
inline void word(Digits& out,const Digits& d){
    need(canonical(d),"word canonical");
    if(d.empty()){emit(out,Tag::empty);return;}
    for(std::size_t i=0;i+1<d.size();++i)
        emit(out,static_cast<Tag>(static_cast<int>(d[i])+2));
    emit(out,Tag::one);
}
struct Frame {
    std::size_t site=0;
    std::vector<Digits> saved;
    bool operator==(const Frame&)const=default;
};
inline Digits prefix(const Frame& f){
    Digits out;emit(out,Tag::consFrame);word(out,siteDigits(f.site));
    for(const auto& d:f.saved){emit(out,Tag::consWords);word(out,d);}
    emit(out,Tag::nilWords);return out;
}
struct Cursor {
    const Digits& reverse;
    std::size_t pos;
    Tag take(){
        need(pos>=2,"truncated tape");
        const int a=reverse[--pos],b=reverse[--pos];
        need(a>=-1&&a<=1&&b>=-1&&b<=1,"invalid tape trit");
        return static_cast<Tag>(3*(a+1)+b+1);
    }
    Digits readWord(){
        Digits out;
        for(;;){
            const auto t=take();
            if(t==Tag::empty){need(out.empty(),"noncanonical zero");return out;}
            if(t==Tag::one){out.push_back(1);return out;}
            need(t==Tag::minus||t==Tag::zero||t==Tag::plus,"word tag");
            out.push_back(static_cast<Trit>(static_cast<int>(t)-2));
        }
    }
    Frame readFrame(std::size_t arity){
        need(take()==Tag::consFrame,"frame marker");
        Frame f;f.site=siteValue(readWord());
        for(std::size_t i=0;i<arity;++i){
            need(take()==Tag::consWords,"register arity");f.saved.push_back(readWord());
        }
        need(take()==Tag::nilWords,"register terminator");return f;
    }
};
class Tape {
    Digits reverse_;
public:
    Tape(){emit(reverse_,Tag::nilFrames);std::swap(reverse_[0],reverse_[1]);}
    bool empty()const noexcept{return reverse_.size()==2;}
    std::size_t cells()const noexcept{return reverse_.size();}
    const Digits& physical()const noexcept{return reverse_;}
    // Append only the new prefix, preserving the complete older suffix.
    // vector insertion has strong exception safety for this trivial cell type.
    void push(const Frame& f){
        auto p=prefix(f);reverse_.insert(reverse_.end(),p.rbegin(),p.rend());
    }
    Frame peek(std::size_t arity)const{
        need(!empty(),"continuation underflow");
        Cursor c{reverse_,reverse_.size()};return c.readFrame(arity);
    }
    Frame pop(std::size_t arity){
        need(!empty(),"continuation underflow");
        Cursor c{reverse_,reverse_.size()};auto f=c.readFrame(arity);
        need(c.pos>=2,"missing stack tail");reverse_.resize(c.pos);return f;
    }
    // Full admission only at external checkpoint load. The hot path is
    // prefix-local. The program-specific callback validates each site/word.
    template<class Admit> static Tape reopen(Digits raw,std::size_t arity,Admit admit){
        Cursor c{raw,raw.size()};
        while(c.pos>2)need(admit(c.readFrame(arity)),"frame source binding");
        need(c.pos==2&&c.take()==Tag::nilFrames&&c.pos==0,"stack terminator");
        Tape t;t.reverse_=std::move(raw);return t;
    }
};
} // namespace dashi::fractran::continuation
