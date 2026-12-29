// Private, process-local cache of independently replayed literal intervals.
// Never consume a producer's retained values or trust a digest as equality.
struct ReplayCache {
 using Key=std::pair<unsigned,unsigned>;
 struct Entry {std::string bytes;Triple value;size_t charge;};
 std::map<Key,Entry> entries;
 size_t budget,retained=0,peak=0;
 uint64_t computed=0,reused=0,hits=0,evicted=0,mismatches=0;
 explicit ReplayCache(size_t b):budget(b){}
 void reset(){computed=reused=hits=mismatches=0;}
 static size_t charge(const std::string& bytes,const Triple& v){
  // Conservative payload accounting, not allocator/RSS measurement.
  return sizeof(Key)+sizeof(Entry)+4*sizeof(void*)+bytes.capacity()+1+
   sizeof(mp_limb_t)*(mpz_size(v.p.get_mpz_t())+mpz_size(v.q.get_mpz_t())+mpz_size(v.t.get_mpz_t()));
 }
 void retain(Key k,std::string bytes,const Triple& value){
  size_t cost=charge(bytes,value);if(cost>budget)return;
  auto old=entries.find(k);if(old!=entries.end()){retained-=old->second.charge;entries.erase(old);}
  // Keep large source intervals preferentially; deterministic tie by address.
  while(cost>budget-retained){
   auto victim=std::min_element(entries.begin(),entries.end(),[](const auto& a,const auto& b){
    return std::make_pair(a.first.second-a.first.first,a.first)<std::make_pair(b.first.second-b.first.first,b.first);});
   if(victim==entries.end()||victim->first.second-victim->first.first>k.second-k.first)return;
   retained-=victim->second.charge;entries.erase(victim);++evicted;
  }
  entries.emplace(k,Entry{std::move(bytes),value,cost});retained+=cost;peak=std::max(peak,retained);
 }
};
