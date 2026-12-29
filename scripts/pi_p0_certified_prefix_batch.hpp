#pragma once
#include <openssl/sha.h>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
namespace paper9_prefix_batch {
// A view over an already admitted floor, not a certificate verifier.
// Positive pi has one integer digit. The producer owns the deep proof.
inline std::string_view prefix(const std::string& digits,unsigned depth,unsigned requested){
 if(digits.size()!=size_t(depth)+1 || digits.empty() || digits[0]!='3' || requested>depth)
   throw std::invalid_argument("invalid certified pi prefix request");
 return std::string_view(digits.data(),size_t(requested)+1);
}
inline std::string digest(std::string_view s){
 unsigned char hash[SHA256_DIGEST_LENGTH];
 SHA256(reinterpret_cast<const unsigned char*>(s.data()),s.size(),hash);
 const char hex[]="0123456789abcdef";
 std::string out(2*SHA256_DIGEST_LENGTH,'0');
 for(size_t i=0;i<SHA256_DIGEST_LENGTH;++i){out[2*i]=hex[hash[i]>>4];out[2*i+1]=hex[hash[i]&15];}
 return out;
}
}
