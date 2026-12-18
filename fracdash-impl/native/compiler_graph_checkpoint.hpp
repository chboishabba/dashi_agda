#pragma once
// Compiler graph checkpoint: distinct source schema, existing signed
// prefix/bit chart (#1559), existing affine segments and durable publication.
// No source authenticity, arbitrary compiler or generalized semantics claim.
#include "signed_graph_wire_core.hpp"
#include "graph_fractran_affine.hpp"
#include "tape_checkpoint.hpp"
namespace dashi::native::compiler {
namespace G=dashi::fractran::graph;
namespace A=G::affine_graph;
namespace W=wire;
struct Program {G::Graph graph;std::size_t arity,root;};
inline Program decode(const W::Bytes& bytes){
    auto w=W::unpack(bytes);W::Limits lim;W::Cursor c{w,lim};
    require(c.take()==1&&c.take()==1,"compiler schema");
    auto nat=[&](){auto n=c.nat();require(n<=lim.cells,"compiler resource bound");return n.convert_to<std::size_t>();};
    auto arity=nat(),count=nat(),root=nat();
    require(count>0&&count<=w.size()&&root<count,"compiler graph shape");
    G::Graph g;g.reserve(count);
    for(std::size_t i=0;i<count;++i){
        auto k=c.take();auto a=nat();
        if(k==-1){require(a<arity,"input reference");g.push_back({G::Kind::input,a,0});}
        else if(k==0){require(a<=255,"constant");g.push_back({G::Kind::constant,a,0});}
        else {require(k==1,"cell tag");auto b=nat();require(a<i&&b<i,"back reference");g.push_back({G::Kind::add,i-1-a,i-1-b});}
    }
    require(c.p==w.size(),"trailing compiler trits");
    return {std::move(g),arity,root};
}
inline W::Bytes encode(const Program& p){
    W::Limits lim;W::Word w{1,1};W::putNat(w,p.arity,lim);W::putNat(w,p.graph.size(),lim);W::putNat(w,p.root,lim);
    require(p.arity<=lim.cells&&p.graph.size()<=lim.cells&&p.root<p.graph.size(),"compiler graph shape");
    for(std::size_t i=0;i<p.graph.size();++i){
        auto c=p.graph[i];
        switch(c.kind){
        case G::Kind::input: require(c.a<p.arity,"input reference");w.push_back(-1);W::putNat(w,c.a,lim);break;
        case G::Kind::constant:require(c.a<=255,"constant");w.push_back(0);W::putNat(w,c.a,lim);break;
        case G::Kind::add:require(c.a<i&&c.b<i,"back reference");w.push_back(1);W::putNat(w,i-1-c.a,lim);W::putNat(w,i-1-c.b,lim);break;
        default:throw std::runtime_error("cell tag");
        }
    }
    return W::pack(w,lim);
}
inline W::Bytes readWireFile(const std::filesystem::path& path){
    std::ifstream in(path,std::ios::binary);require(bool(in),"wire open");W::Bytes b;
    char c;while(in.get(c)){require(b.size()<250004,"wire file limit");b.push_back(static_cast<std::uint8_t>(c));}
    require(in.eof()&&!in.bad(),"wire read");return b;
}
inline void writeState(std::ostream& o,const G::State& s){
    put(o,s.pc);put(o,s.lanes.size());for(const auto& v:s.lanes)putCounter(o,v);
}
inline G::State readState(Reader& r,std::size_t lanes,std::size_t controls){
    G::State s;s.pc=r.number();require(s.pc<controls,"checkpoint control");
    auto n=r.size();require(n==lanes,"checkpoint lanes");
    while(n--)s.lanes.push_back(r.counter());
    return s;
}
class Session {
    W::Bytes bytes_;
    Program source_;
    G::Compiled compiled_;
    std::vector<unsigned> inputs_;
    A::History history_;
    std::size_t completed_=0;
public:
    Session(W::Bytes bytes,std::vector<unsigned> inputs)
      :bytes_(std::move(bytes)),source_(decode(bytes_)),compiled_(G::compile(source_.graph,source_.arity)),
       inputs_(std::move(inputs)),history_(G::seed(compiled_,inputs_)){
        require(encode(source_)==bytes_,"noncanonical compiler wire");
        history_.stopped=compiled_.addNodes.empty();
    }
    const Program& source()const{return source_;}
    const auto& compiled()const{return compiled_;}
    const auto& history()const{return history_;}
    std::size_t completed()const{return completed_;}
    bool verify()const{
        return completed_<=compiled_.addNodes.size()&&history_.endpoint.pc==5*completed_&&
          history_.seed==G::seed(compiled_,inputs_)&&history_.endpoint.lanes.size()==compiled_.scratch+1&&
          history_.endpoint.lanes.back().empty()&&
          history_.stopped==(completed_==compiled_.addNodes.size())&&history_.verify(compiled_);
    }
    void observe(std::size_t budget){
        require(verify(),"invalid graph prefix");
        while(budget--&&!history_.stopped){
            // All-or-nothing macro publication, including allocation failures.
            auto next=history_;A::advanceOne(compiled_,next,completed_);
            next.stopped=completed_+1==compiled_.addNodes.size();
            history_=std::move(next);++completed_;
        }
        require(verify(),"invalid graph continuation");
    }
    unsigned output()const{
        require(history_.stopped,"output not final");
        return static_cast<unsigned>(A::u8Clock(history_.endpoint.lanes.at(source_.root)));
    }
    void write(std::ostream& o)const{
        require(verify(),"invalid compiler checkpoint");put(o,36903);put(o,3);
        put(o,bytes_.size());for(auto x:bytes_)put(o,x);
        put(o,inputs_.size());for(auto x:inputs_)put(o,x);
        put(o,completed_);put(o,history_.segments.size());
        for(const auto& s:history_.segments){put(o,s.repeats);put(o,s.word.size());for(auto i:s.word)put(o,i);}
        put(o,history_.clock);writeState(o,history_.endpoint);put(o,history_.stopped);o<<'\n';require(bool(o),"compiler checkpoint write");
    }
    static Session read(std::istream& in){
        Reader r{in};require(r.number()==36903&&r.number()==3,"compiler checkpoint version");
        auto n=r.size();require(n<=250004,"wire length");W::Bytes b;b.reserve(n);
        while(n--){auto x=r.number();require(x<=255,"wire byte");b.push_back(static_cast<std::uint8_t>(x));}
        n=r.size();require(n<=100000,"input arity");std::vector<unsigned> input;input.reserve(n);
        while(n--){auto x=r.number();require(x<=255,"input word");input.push_back(static_cast<unsigned>(x));}
        Session h(std::move(b),std::move(input));h.completed_=r.number();require(h.completed_<=h.compiled_.addNodes.size(),"completed count");
        n=r.size();require(n<=9*h.completed_,"segment count");h.history_.segments.reserve(n);
        while(n--){auto repeats=r.number();require(repeats>0&&repeats<=255,"repeat bound");
            require(r.size()==2,"segment word length");auto a=r.number(),b2=r.number();
            h.history_.segments.push_back({{a,b2},repeats});}
        h.history_.clock=r.number();h.history_.endpoint=readState(r,h.compiled_.scratch+1,h.compiled_.controls);
        h.history_.stopped=r.flag();r.end();require(h.verify(),"compiler checkpoint replay mismatch");return h;
    }
    void publish(const std::filesystem::path& path,const std::filesystem::path& temp)const{
        std::ostringstream o;write(o);publishBytes(path,temp,o.str());
    }
};
} // namespace dashi::native::compiler
