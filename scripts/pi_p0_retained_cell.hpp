// Paper 9: exact retry-only cell readback. The caller authenticates an
// ordered positive rational enclosure and passes its already-scaled corners.
// A failed probe has no semantic meaning; fall back to the original quotient.
#pragma once
#include <gmpxx.h>
#include <stdexcept>
#include <utility>
namespace paper9_retained_cell {
using Z=mpz_class;
enum class Result { Miss, Same, Successor };
inline Result tryCell(const Z& p,const Z& lowN,const Z& lowD,
                      const Z& highN,const Z& highD,Z& out){
 if(p<0||lowN<0||highN<0||lowD<=0||highD<=0)
   throw std::invalid_argument("nonnegative scaled interval required");
 Z next=p+1, lowerThreshold=next*lowD;
 if(lowN>=lowerThreshold){
   // The new lower endpoint has reached p+1; the strict upper test
   // certifies that it has NOT reached p+2 (ordered-source premise).
   if(highN<(next+1)*highD){out=std::move(next);return Result::Successor;}
 }else{
   lowerThreshold-=lowD;
   if(lowN>=lowerThreshold && highN<next*highD){out=p;return Result::Same;}
 }
 return Result::Miss;
}
}
