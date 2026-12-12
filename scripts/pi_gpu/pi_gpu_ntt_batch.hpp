#pragma once
// Ordered staging chart: all shapes admitted before command recording.
// Each chunk uses at most cap transform words; both prime lanes share
// the same scratch, but their upload/download intervals are disjoint.
namespace paper9_ntt {
struct Slot {size_t index,offset;U n;};
using Chunk=std::vector<Slot>;
static std::vector<Chunk> packShapes(const std::vector<Shape>& shapes,U cap){
 need(cap>=4&&cap<=maxN&&(cap&(cap-1))==0&&!shapes.empty());
 for(const auto& s:shapes)need(s.n>=4&&s.n<=cap&&(s.n&(s.n-1))==0);
 std::vector<Chunk> chunks;
 size_t used=0;
 for(size_t i=0;i<shapes.size();++i){
  U n=shapes[i].n;
  if(chunks.empty()||n>cap-used){chunks.emplace_back();used=0;}
  chunks.back().push_back({i,used,n});used+=n;
 }
 return chunks;
}
}
