#pragma once
// Hybrid source-bound continuation tape + existing literal valuation CFG.
// Calls/returns have local tape/word transport AND original rule ordinals
// for entry/resume edges. Do not count the tape actions as FRACTRAN steps.
// Pure finite-rule FRACTRAN lowering of these tape actions remains open.
#include "compact_frame_tape.hpp"
#include "typed_cfg_checkpoint.hpp"

namespace dashi::native::continuation_cfg {
namespace C=fractran::cfg;
namespace G=fractran::graph;
namespace T=fractran::typed;
namespace K=fractran::continuation;
namespace W=wire;
using Input=typed_cfg::Input;
enum class Kind {ordinary,call,ret,halt,trap};
struct Trace {
    Kind kind=Kind::ordinary;
    std::size_t from=0,to=0,site=0,cells=0;
    std::vector<std::size_t> ordinals;
    bool operator==(const Trace&)const=default;
};
struct Layout {
    T::Program source;
    C::CompiledCFG cfg;
    std::vector<std::size_t> entry,resume;
};
inline Layout compile(const Input& x){
    Layout l;l.source=x.program;
    const auto n=x.program.size(),r=x.seed.regs.size();
    require(n>0&&n<=10000,"continuation CFG size");
    l.entry.resize(n,n);l.resume.resize(n,n);
    T::Program skeleton=x.program;
    auto checkEdge=[&](const T::Edge& e){require(e.target<n,"original edge target");};
    auto jump=[&](const T::Edge& e){
        auto q=skeleton.size();T::Row row{};row.op=T::Op::jump;row.yes=e;
        skeleton.push_back(std::move(row));return q;
    };
    for(std::size_t i=0;i<n;++i){
        const auto& row=x.program[i];
        switch(row.op){
        case T::Op::call:
            require(row.a<r&&row.dst<r,"call operand");
            checkEdge(row.yes);checkEdge(row.no);
            l.entry[i]=jump(row.yes);l.resume[i]=jump(row.no);
            skeleton[i]=T::Row{T::Op::halt,0,0,0,0,{},{}};
            break;
        case T::Op::ret:
            require(row.a<r,"return operand");
            skeleton[i]=T::Row{T::Op::halt,0,0,0,0,{},{}};
            break;
        case T::Op::halt:break;
        case T::Op::branchZero:checkEdge(row.no);[[fallthrough]];
        default:checkEdge(row.yes);break;
        }
    }
    l.cfg=C::compile(std::move(skeleton),r,x.seed.memory.size());
    return l;
}
class Machine {
    const Layout layout_;
    G::State state_;
    K::Tape tape_;
    T::Status status_=T::Status::live;
    T::Fault fault_=T::Fault::none;
    std::vector<T::Word> effects_;
    std::vector<bool> wraps_;
    bool site(const K::Frame& f)const{
        if(f.site>=layout_.source.size()||layout_.source[f.site].op!=T::Op::call||
           f.saved.size()!=layout_.cfg.registers)return false;
        for(const auto& d:f.saved)(void)C::readWord(fractran::Counter(d));
        return true;
    }
public:
    explicit Machine(const Input& x):layout_(compile(x)),state_(C::seed(layout_.cfg,x.seed)){
        require(state_.pc<layout_.source.size(),"original seed PC");
    }
    const auto& state()const{return state_;}
    const auto& tape()const{return tape_;}
    auto status()const{return status_;}
    auto fault()const{return fault_;}
    bool stopped()const{return status_!=T::Status::live;}
    // Refusal of either budget leaves the public machine unchanged.
    // Original ordinals refer to the immutable expanded CFG rule table;
    // the synthetic entry/resume PCs never escape a source macro.
    std::optional<Trace> advance(std::size_t microCap,std::size_t tapeCap,bool full=true){
        if(stopped())return std::nullopt;
        const auto q=state_.pc;const auto& row=layout_.source.at(q);
        Trace tr;tr.from=q;tr.to=q;
        if((row.op==T::Op::ret&&tape_.empty())||(row.op==T::Op::halt&&!tape_.empty())){
            tr.kind=Kind::trap;status_=T::Status::trapped;fault_=T::Fault::stack;return tr;
        }
        G::State staged=state_;std::optional<K::Frame> frame;
        if(row.op==T::Op::call){
            tr.kind=Kind::call;tr.site=q;frame.emplace();frame->site=q;
            for(std::size_t i=0;i<layout_.cfg.registers;++i)frame->saved.push_back(state_.lanes[i].digits());
            tr.cells=K::prefix(*frame).size();
            if(tr.cells>tapeCap)return std::nullopt;
            for(std::size_t i=0;i<layout_.cfg.registers;++i)staged.lanes[i]=fractran::Counter{};
            staged.lanes[0]=state_.lanes[row.a];staged.pc=layout_.entry[q];
        }else if(row.op==T::Op::ret){
            tr.kind=Kind::ret;frame=tape_.peek(layout_.cfg.registers);
            require(site(*frame),"invalid saved call site");
            tr.site=frame->site;tr.cells=K::prefix(*frame).size();
            if(tr.cells>tapeCap)return std::nullopt;
            for(std::size_t i=0;i<layout_.cfg.registers;++i)
                staged.lanes[i]=fractran::Counter(frame->saved[i]);
            staged.lanes[layout_.source[tr.site].dst]=state_.lanes[row.a];
            staged.pc=layout_.resume[tr.site];
        }
        auto next=C::step(layout_.cfg,staged,microCap,full);
        if(!next)return std::nullopt;
        auto& [end,event]=*next;
        require(end.pc<layout_.source.size(),"escaped auxiliary PC");
        tr.to=end.pc;tr.ordinals=std::move(event.ordinals);
        std::optional<T::Word> effect;
        if(event.effect){effect.emplace(*event.effect);if(effects_.size()==effects_.capacity())effects_.reserve(2*effects_.size()+1);}
        if(event.wrap&&wraps_.size()==wraps_.capacity())wraps_.reserve(2*wraps_.size()+1);
        if(event.halted){require(row.op==T::Op::halt,"unexpected halt");tr.kind=Kind::halt;}
        // All potentially failing staging precedes publication. Tape pop
        // parses again before truncating; the older cells remain untouched.
        if(tr.kind==Kind::call)tape_.push(*frame);
        if(tr.kind==Kind::ret)(void)tape_.pop(layout_.cfg.registers);
        state_=std::move(end);
        if(effect)effects_.push_back(std::move(*effect));
        if(event.wrap)wraps_.push_back(*event.wrap);
        if(event.halted)status_=T::Status::halted;
        return tr;
    }
    // Independent full source observation; NOT on the execution hot path.
    T::State observed()const{
        T::State s;s.pc=state_.pc;s.status=status_;s.fault=fault_;
        for(std::size_t i=0;i<layout_.cfg.registers;++i)s.regs.emplace_back(C::readWord(state_.lanes[i]));
        for(std::size_t i=0;i<layout_.cfg.memory;++i)s.memory.emplace_back(C::readWord(state_.lanes[layout_.cfg.registers+i]));
        K::Cursor c{tape_.physical(),tape_.cells()};
        while(c.pos>2){
            auto f=c.readFrame(layout_.cfg.registers);require(site(f),"invalid frame");
            const auto& row=layout_.source[f.site];T::Frame out{row.no,row.dst,{}};
            for(auto& d:f.saved)out.saved.emplace_back(C::readWord(fractran::Counter(d)));
            s.stack.push_back(std::move(out));
        }
        require(c.pos==2&&c.take()==K::Tag::nilFrames,"stack terminator");
        std::reverse(s.stack.begin(),s.stack.end());s.effects=effects_;s.wraps=wraps_;return s;
    }
};
class Session {
    W::Bytes bytes_;
    Input input_;
    Machine machine_;
    std::vector<Trace> path_;
    std::size_t clock_=0,tapeCells_=0;
    static constexpr std::size_t maxMacros=100000,maxMicro=200000,maxCells=1000000,maxTrace=4000000;
public:
    explicit Session(W::Bytes bytes):bytes_(std::move(bytes)),input_(typed_cfg::decode(bytes_)),machine_(input_){}
    const auto& machine()const{return machine_;}
    const auto& path()const{return path_;}
    std::size_t clock()const{return clock_;}
    std::size_t tapeCells()const{return tapeCells_;}
    bool advance(std::size_t microCap=maxMicro,std::size_t tapeCap=maxCells){
        if(machine_.stopped())return false;
        require(path_.size()<maxMacros,"macro receipt budget");
        microCap=std::min({microCap,maxMicro,maxTrace-clock_});
        tapeCap=std::min({tapeCap,maxCells,maxTrace-tapeCells_});
        // Allocate the path slot before mutating the machine.
        if(path_.size()==path_.capacity())path_.reserve(std::min(maxMacros,2*path_.size()+1));
        auto t=machine_.advance(microCap,tapeCap);
        if(!t)return false;
        clock_+=t->ordinals.size();tapeCells_+=t->cells;
        path_.push_back(std::move(*t));return true;
    }
    // Reopen at an original source boundary, including live/trapped/halted.
    // This deliberately replays the exact prefix; no free random-access claim.
    std::optional<T::State> point(std::size_t macro)const{
        if(macro>path_.size())return std::nullopt;
        Session replay(bytes_);
        for(std::size_t i=0;i<macro;++i){
            const auto& t=path_[i];
            require(replay.advance(t.ordinals.size(),t.cells)&&replay.path_.back()==t,
                    "continuation prefix replay mismatch");
        }
        return replay.machine_.observed();
    }
    void write(std::ostream& out)const{
        put(out,36905);put(out,1);put(out,bytes_.size());for(auto b:bytes_)put(out,b);
        put(out,path_.size());
        for(const auto& t:path_){
            put(out,static_cast<unsigned>(t.kind));put(out,t.from);put(out,t.to);put(out,t.site);put(out,t.cells);
            put(out,t.ordinals.size());for(auto i:t.ordinals)put(out,i);
        }
        put(out,clock_);put(out,tapeCells_);
        compiler::writeState(out,machine_.state());putDigits(out,machine_.tape().physical());
        put(out,static_cast<unsigned>(machine_.status()));put(out,static_cast<unsigned>(machine_.fault()));
        out<<'\n';require(bool(out),"continuation checkpoint write");
    }
    static Session read(std::istream& in){
        Reader r{in};require(r.number()==36905&&r.number()==1,"continuation checkpoint schema");
        auto n=r.size();require(n<=250004,"source wire budget");W::Bytes bytes;
        while(n--){auto b=r.number();require(b<=255,"wire byte");bytes.push_back(static_cast<std::uint8_t>(b));}
        Session s(std::move(bytes));n=r.size();require(n<=maxMacros,"macro receipt budget");
        while(n--){
            Trace t;auto k=r.number();require(k<=static_cast<unsigned>(Kind::trap),"trace kind");
            t.kind=static_cast<Kind>(k);t.from=r.number();t.to=r.number();t.site=r.number();t.cells=r.number();
            auto m=r.size();require(m<=maxMicro&&t.cells<=maxCells,"trace bound");
            while(m--)t.ordinals.push_back(r.number());
            require(s.advance(t.ordinals.size(),t.cells)&&s.path_.back()==t,"continuation replay mismatch");
        }
        require(r.number()==s.clock_&&r.number()==s.tapeCells_,"continuation clock mismatch");
        // Reuse original canonical state readout and compare complete tape.
        auto pc=r.number();auto count=r.size();require(count==s.machine_.state().lanes.size(),"lane count");
        G::State end;end.pc=pc;while(count--)end.lanes.push_back(r.counter());
        require(end==s.machine_.state()&&r.digits()==s.machine_.tape().physical(),"continuation endpoint mismatch");
        require(r.number()==static_cast<unsigned>(s.machine_.status())&&
                r.number()==static_cast<unsigned>(s.machine_.fault()),"terminal state mismatch");
        r.end();return s;
    }
    void publish(const std::filesystem::path& path,const std::filesystem::path& temp)const{
        std::ostringstream o;write(o);publishBytes(path,temp,o.str());
    }
};
} // namespace dashi::native::continuation_cfg
