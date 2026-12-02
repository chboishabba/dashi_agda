/-!
Concrete physical and written endpoints of the EXISTING rank-36 and
equal-weight rank-32 receipts. No new lattice discovery or algorithm.
Anthropic formal-math, Apache-2.0, pinned
487d55985d80f85f6b749248c513ec43eae38336.
-/
import AnthropicMixedReceiptSpecimenExact
import AnthropicIdentityReceiptSpecimensExact
import QL.LinAlg.Form.Definite

namespace DASHI.AnthropicMixedFiltrationEndpointExact
open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.AnthropicMixedReceiptSpecimenExact
open DASHI.AnthropicNativeReceiptEndpointExact
open DASHI.AnthropicNativeReceiptAssemblyWeldExact
open DASHI.AnthropicStructuredFiltrationAssemblyExact
open DASHI.AnthropicIntegralPrefixExact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Factor inputGram without determinant expansion or a new basis search.
-- F = diag(B_E8,B_Leech,I2,I2) * changeBack.
def factor : Matrix (Fin 36) (Fin 36) ℤ :=
  !![3,3,2,2,-1,-1,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,6,0,-9;
  1,1,0,0,-1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,-3;
  1,1,0,2,-1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,-3;
  1,1,2,0,-1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,-3;
  -1,-1,0,0,-1,1,3,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-6,0,3;
  -1,-1,0,0,-1,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-2,0,3;
  -1,1,0,0,-1,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-2,0,3;
  1,-1,0,0,-1,1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,-2,0,-3;
  6,0,0,0,0,0,0,0,2,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,2,0,0,2,0,0,2,2,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,2,2,0,2,2,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,2,2,2,0,2,2,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,2,2,2,2,0,2,2,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,2,2,2,2,0,2,2,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,2,0,2,0,2,2,2,0,0,2,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,2,2,0,0,0,2,0,0,2,2,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,0,2,2,2,0,0,0,2,2,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,2,0,2,2,2,0,0,0,2,2,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,0,2,0,0,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,0,1,0,0,2,0,0,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0;
  -2,0,0,0,0,0,0,0,2,1,0,0,0,2,2,2,0,2,0,2,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,8,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]

def factorInverse8 : Matrix (Fin 36) (Fin 36) ℤ :=
  !![0,0,0,0,0,-4,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-24,0,0,0;
  0,0,0,0,0,-4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,-4,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,-4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  2,-2,-2,-2,2,-2,-2,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  2,-2,-2,-2,-2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  2,2,-2,-2,2,2,-2,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  2,2,-2,-2,-2,6,-2,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-16,0,0;
  0,0,0,0,0,0,0,0,4,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,-8,0,8,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-48,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,4,-2,0,0,-2,0,0,-2,-2,-2,-2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,2,-2,-2,0,-2,-2,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,10,-2,-2,-2,0,-2,-2,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,12,-2,-2,-2,-2,0,-2,-2,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,12,0,-2,-2,-2,-2,0,-2,-2,0,-2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,4,-2,0,-2,0,-2,-2,-2,0,0,-2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,2,-2,-2,0,0,0,-2,0,0,-2,-2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,2,0,-2,-2,-2,0,0,0,-2,-2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,10,-2,0,-2,-2,-2,0,0,0,-2,-2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-2,4,0,-2,0,0,-2,-2,-2,-2,-2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,10,0,0,-2,0,0,-2,-2,-2,-2,-2,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-7,37,-7,-7,-7,-7,-7,-7,-7,-7,-7,-7,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,8;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0;
  0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,-20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]

def Q1inverse : Matrix (Fin 32) (Fin 32) ℤ :=
  !![2,1,0,0,0,0,-1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  1,2,0,0,0,0,-1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,2,1,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,1,2,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -1,-1,-1,-1,1,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,-2,-1,-1,0,1,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,20,12,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,5,2,15,18,18,5,2,2,15,5,15,52;
  0,0,0,0,0,0,0,0,12,8,-4,-4,-4,-4,-4,-4,-4,-4,-4,-4,4,2,10,12,12,4,2,2,10,4,10,37;
  0,0,0,0,0,0,0,0,-6,-4,4,2,2,2,2,2,2,2,2,2,-3,-2,-6,-7,-6,-3,-2,-1,-6,-2,-5,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,4,2,2,2,2,2,2,2,2,-2,-2,-6,-7,-7,-2,-2,-2,-5,-3,-5,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,4,2,2,2,2,2,2,2,-2,-1,-6,-7,-7,-3,-1,-2,-6,-2,-6,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,4,2,2,2,2,2,2,-3,-2,-5,-7,-7,-2,-1,-2,-6,-2,-5,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,2,4,2,2,2,2,2,-2,-2,-6,-6,-7,-3,-1,-1,-6,-3,-5,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,2,2,4,2,2,2,2,-2,-1,-6,-7,-6,-3,-2,-1,-5,-3,-6,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,2,2,2,4,2,2,2,-3,-2,-5,-7,-7,-3,-1,-1,-5,-3,-6,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,2,2,2,2,4,2,2,-3,-1,-6,-6,-7,-2,-1,-2,-5,-3,-6,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,2,2,2,2,2,4,2,-3,-1,-5,-7,-6,-2,-2,-2,-6,-3,-6,-22;
  0,0,0,0,0,0,0,0,-6,-4,2,2,2,2,2,2,2,2,2,4,-3,-1,-5,-6,-7,-3,-2,-1,-6,-2,-6,-22;
  0,0,0,0,0,0,0,0,5,4,-3,-2,-2,-3,-2,-2,-3,-3,-3,-3,6,3,6,8,8,4,3,3,7,4,7,31;
  0,0,0,0,0,0,0,0,2,2,-2,-2,-1,-2,-2,-1,-2,-1,-1,-1,3,4,4,5,5,3,2,2,4,3,3,20;
  0,0,0,0,0,0,0,0,15,10,-6,-6,-6,-5,-6,-6,-5,-6,-5,-5,6,4,16,17,17,7,4,4,14,7,14,57;
  0,0,0,0,0,0,0,0,18,12,-7,-7,-7,-7,-6,-7,-7,-6,-7,-6,8,5,17,22,20,8,5,5,17,8,17,68;
  0,0,0,0,0,0,0,0,18,12,-6,-7,-7,-7,-7,-6,-7,-7,-6,-7,8,5,17,20,22,8,4,5,17,8,17,68;
  0,0,0,0,0,0,0,0,5,4,-3,-2,-3,-2,-3,-3,-3,-2,-2,-3,4,3,7,8,8,6,3,2,7,4,7,31;
  0,0,0,0,0,0,0,0,2,2,-2,-2,-1,-1,-1,-2,-1,-1,-2,-2,3,2,4,5,4,3,4,2,4,3,4,20;
  0,0,0,0,0,0,0,0,2,2,-1,-2,-2,-2,-1,-1,-1,-2,-2,-1,3,2,4,5,5,2,2,4,4,3,4,20;
  0,0,0,0,0,0,0,0,15,10,-6,-5,-6,-6,-6,-5,-5,-5,-6,-6,7,4,14,17,17,7,4,4,16,6,14,57;
  0,0,0,0,0,0,0,0,5,4,-2,-3,-2,-2,-3,-3,-3,-3,-3,-2,4,3,7,8,8,4,3,3,6,6,7,31;
  0,0,0,0,0,0,0,0,15,10,-5,-5,-6,-5,-5,-6,-6,-6,-6,-6,7,3,14,17,17,7,4,4,14,7,16,57;
  0,0,0,0,0,0,0,0,52,37,-22,-22,-22,-22,-22,-22,-22,-22,-22,-22,31,20,57,68,68,31,20,20,57,31,57,240]

def equalAction : Matrix (Fin 32) (Fin 32) ℤ :=
  !![0,1,0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,1,0,0,1,-1,-2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -1,-1,-1,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,-2,-2,-1,1,1,-2,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,-1,0,-1,1,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -2,-1,0,-1,0,1,0,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  1,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,-1,1,0,-1,1,3,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,1,2,0,0,3,1,1,4,3,4,3,4,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,4,4;
  0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,4,0;
  0,0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,0,-1,-1,-1,-2,-1,0,-2,-2,-1,-2,-1,0,0,0,-2,0,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,-1,-1,-1,0,-2,0,-1,-2,-2,-1,-1,-2,0,0,0,0,0,-2,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,-1,-1,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,1,0,0,1,0,1,0,-1,-1,0,0,-1,0,0,0,0,0,0,0,2,0,0,-2,0;
  0,0,0,0,0,0,0,0,1,0,1,1,-1,1,1,-1,0,-1,-1,-1,0,2,0,0,0,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,2,0,-2,0;
  0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,-1,0,0,-1,0,0,0,0,0,2,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,0,0,1,0,-1,0,0,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,0,0,0,0,0,0,0,0,0,-1,0,0,-2,-1,1,1,1,1,0,1,1,1,1,0,1,1,1,0,2,3,-2;
  0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,-1,0,1,0,0,0,1,1,1,2,1,1,1,0,0,1,2,-2;
  0,0,0,0,0,0,0,0,-1,1,0,-1,3,-1,0,3,3,2,2,3,0,-1,0,1,0,1,-1,-1,0,0,5,0;
  0,0,0,0,0,0,0,0,0,2,0,0,3,-1,-1,4,3,3,3,3,0,-1,0,1,-1,1,0,0,-1,0,6,0;
  0,0,0,0,0,0,0,0,0,1,0,0,3,-1,0,4,4,3,2,3,0,0,0,1,0,1,0,-1,-1,0,6,0;
  0,0,0,0,0,0,0,0,-1,0,-1,-1,1,-2,-1,1,1,0,0,1,1,0,1,1,1,2,1,0,0,1,3,-2;
  0,0,0,0,0,0,0,0,-1,0,0,0,1,-1,-1,1,0,0,1,0,1,0,2,2,0,1,1,1,1,1,2,-2;
  0,0,0,0,0,0,0,0,0,0,1,0,1,-1,-1,1,1,0,1,0,1,1,1,2,0,2,1,1,1,1,2,-2;
  0,0,0,0,0,0,0,0,0,1,0,-1,2,-1,0,3,2,2,2,3,0,0,0,0,-1,1,0,-1,0,0,5,0;
  0,0,0,0,0,0,0,0,-2,-1,-1,-1,0,-3,-2,1,0,-1,0,-1,0,0,1,2,0,1,1,0,0,1,3,-2;
  0,0,0,0,0,0,0,0,0,0,-1,-1,2,-2,-1,3,2,2,2,2,0,-1,0,0,-1,1,0,0,-1,0,5,0;
  0,0,0,0,0,0,0,0,-4,2,-2,-3,8,-9,-5,11,9,6,7,7,3,0,4,7,0,7,3,0,0,4,22,-7]

def factorWeight : Fin 36 → ℚ := fun i =>
  if i.val < 8 then 6/8 else if i.val < 32 then 3/8
  else if i.val < 34 then 2 else 7

def Gq : Matrix (Fin 36) (Fin 36) ℚ := inputGram.map (Int.castRingHom ℚ)
def Zq : Matrix (Fin 36) (Fin 36) ℚ := inputAction.map (Int.castRingHom ℚ)
def Fq : Matrix (Fin 36) (Fin 36) ℚ := factor.map (Int.castRingHom ℚ)
def Rq : Matrix (Fin 36) (Fin 36) ℚ :=
  (1/8 : ℚ) • factorInverse8.map (Int.castRingHom ℚ)

theorem factor_inverse : Rq * Fq = 1 := by decide
theorem factor_gram : Fqᵀ * diagonal factorWeight * Fq = Gq := by decide

theorem input_posDef : Gq.PosDef := by
  have hw : (diagonal factorWeight).PosDef := posDef_diagonal_iff.2 (by
    intro i
    unfold factorWeight
    split_ifs <;> norm_num)
  have hr : Fqᵀ * Rqᵀ = 1 := by
    rw [← Matrix.transpose_mul, factor_inverse, Matrix.transpose_one]
  rw [← factor_gram]
  simpa using hw.conj (vecMul_injective_of_isUnit
    ((isUnit_iff_isUnit_det Fqᵀ).2 (isUnit_det_of_right_inverse hr)))

noncomputable def mixedModule : ModuleLattice where
  n := 2
  k := 18
  r := 36
  b := vecsOf Gq
  G := Gq
  Z := Zq
  pow_two := ⟨1, by decide⟩
  one_le := by decide
  rank := by decide
  isGram := isGram_vecsOf input_posDef
  integral := fun i j => ⟨inputAction i j, rfl⟩
  isometry := by decide
  root := by decide

noncomputable def changedBasis (i : Fin 36) :=
  latticePoint mixedModule.b (changeᵀ i)

theorem changedGram : IsGram (reducedGram.map (Int.castRingHom ℚ)) changedBasis := by
  have h := transformed_gram mixedModule.isGram change changeBack back_inverse
  have e : rowsGram Gq changeᵀ = reducedGram.map (Int.castRingHom ℚ) := by
    rw [rowsGram_eq]
    decide
  exact e ▸ h

theorem Q1_positive : (Q1.map (Int.castRingHom ℚ)).PosDef := by
  have h := mixedModule.isGram.rows group1_independent
  have hp := h.posDef
  change (rowsGram Gq B1).PosDef at hp
  rw [group1_gram] at hp
  simpa [smul_smul] using hp.smul (by norm_num : (0 : ℚ) < 1/3)

theorem Q1_inverse : Q1 * Q1inverse = 1 := by decide

theorem Q1_det : Q1.det = 1 := by
  have he : Q1.det * Q1inverse.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det Q1_inverse
  have hp := Q1_positive.det_pos
  rw [← Int.cast_det] at hp
  have hpos : 0 < Q1.det := by exact_mod_cast hp
  have hinv : 0 < Q1inverse.det := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hpos.le hn
    omega
  have hle := mul_le_mul_of_nonneg_left
    (show (1 : ℤ) ≤ Q1inverse.det by omega) hpos.le
  omega

-- The exact equal-weight rank32 input is Q1, not just an equal determinant.
def equalG : Matrix (Fin 32) (Fin 32) ℚ := Q1.map (Int.castRingHom ℚ)
def equalZ : Matrix (Fin 32) (Fin 32) ℚ := equalAction.map (Int.castRingHom ℚ)
noncomputable def equalModule : ModuleLattice where
  n := 2
  k := 16
  r := 32
  b := vecsOf equalG
  G := equalG
  Z := equalZ
  pow_two := ⟨1, by decide⟩
  one_le := by decide
  rank := by decide
  isGram := isGram_vecsOf Q1_positive
  integral := fun i j => ⟨equalAction i j, rfl⟩
  isometry := by decide
  root := by decide

theorem equal_semistable : Semistable (latOf equalModule.b ⊤) := by
  have hg : IsGram ((1 : ℚ) • Q1.map (Int.castRingHom ℚ)) equalModule.b := by
    simpa [equalG] using equalModule.isGram
  have hn : latOf equalModule.b ⊤ ≠ ⊥ := by
    rw [equalModule.isGram.latOf_eq_bot_iff]
    exact top_ne_bot
  exact (DASHI.AnthropicScaledUnimodularFiltrationExact.scaled_block
    1 (by norm_num) Q1 Q1_det hg hn).1

theorem equal_written : IsWrittenFiltration equalModule
    ((DASHI.AnthropicIdentityReceiptSpecimensExact.receipts 32).map RowReceipt.outputRows) :=
  DASHI.AnthropicIdentityReceiptSpecimensExact.written_of_two_stage _
    (equalModule.isGram.semistable_iff.2 equal_semistable)

-- Support sets are exactly the native column indices, not the HNF pivots.
def prefixSet (i : ℕ) : Finset (Fin 36) :=
  if i = 0 then ∅ else if i = 1 then {32,33}
  else if i = 2 then Finset.univ.filter (fun j => j.val < 34)
  else Finset.univ

def support (i : ℕ) : Set (Fin 36) := ↑(prefixSet i)

def weight (i : ℕ) : ℚ := if i = 0 then 2 else if i = 1 then 3 else 7

theorem prefixes_strict (i : ℕ) (hi : i < 3) : support i ⊂ support (i+1) := by
  interval_cases i <;> apply Set.ssubset_iff_subset_ne.mpr <;> constructor
  · intro j hj; exact False.elim (by simpa [support, prefixSet] using hj)
  · intro e; have h := Set.ext_iff.mp e (32 : Fin 36)
    simp [support, prefixSet] at h
  · intro j hj
    simp [support, prefixSet] at hj ⊢
    rcases hj with rfl | rfl <;> decide
  · intro e; have h := Set.ext_iff.mp e (0 : Fin 36)
    simp [support, prefixSet] at h
  · intro j hj; simp [support, prefixSet]
  · intro e; have h := Set.ext_iff.mp e (34 : Fin 36)
    simp [support, prefixSet] at h

-- Finite index enumeration is only proof checking of the supplied blocks.
theorem gram_cross (i : ℕ) (hi : i < 3) (a j : Fin 36)
    (ha : a ∈ support i) (hj : j ∈ support (i+1) \ support i) :
    reducedGram a j = 0 := by
  interval_cases i <;> fin_cases a <;> fin_cases j <;>
    simp [support, prefixSet, reducedGram] at ha hj ⊢

theorem physical_cross (i : ℕ) (hi : i < 3) (a j : Fin 36)
    (ha : a ∈ support i) (hj : j ∈ support (i+1) \ support i) :
    inner ℝ (changedBasis a) (changedBasis j) = 0 := by
  have h := congrFun (congrFun changedGram.gram_eq a) j
  rw [Matrix.gram_apply] at h
  simpa [gram_cross i hi a j ha hj] using h

-- A selected row family generates exactly the corresponding support span.
theorem selected_span {k : ℕ} (ix : Fin k → Fin 36)
    (M : Matrix (Fin k) (Fin 36) ℤ)
    (hM : M = fun j => changeᵀ (ix j)) (S : Set (Fin 36))
    (hS : Set.range ix = S) :
    latOf mixedModule.b (rowSpan M) = stage changedBasis S := by
  rw [latOf_rowSpan, stage_as_span, hM, ← hS, ← Set.range_comp]
  rfl

theorem group0_range :
    Set.range index0 = support 1 \ support 0 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, index0, support, prefixSet, Fin.exists_fin_succ]

theorem group0_stage :
    latOf mixedModule.b (rowSpan B0) = stage changedBasis (support 1 \ support 0) :=
  selected_span index0 B0 B0_is_selected _ group0_range

theorem group0_nonzero : latOf mixedModule.b (rowSpan B0) ≠ ⊥ := by
  have h := mixedModule.isGram.rows group0_independent
  have hn : latOf (fun j => latticePoint mixedModule.b (B0 j)) ⊤ ≠ ⊥ := by
    rw [h.latOf_eq_bot_iff]
    exact top_ne_bot
  rw [latOf_top, ← latOf_rowSpan] at hn
  exact hn

theorem group0_stable :
    Semistable (stage changedBasis (support 1 \ support 0)) ∧
    normalizedDet (stage changedBasis (support 1 \ support 0)) = Real.sqrt (weight 0) := by
  rw [← group0_stage]
  exact scaled_group_from_rows mixedModule.isGram B0 group0_independent
    2 (by norm_num) Q0 Q0_det group0_gram group0_nonzero

theorem group1_range :
    Set.range index1 = support 2 \ support 1 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, index1, support, prefixSet, Fin.exists_fin_succ]

theorem group1_stage :
    latOf mixedModule.b (rowSpan B1) = stage changedBasis (support 2 \ support 1) :=
  selected_span index1 B1 B1_is_selected _ group1_range

theorem group1_nonzero : latOf mixedModule.b (rowSpan B1) ≠ ⊥ := by
  have h := mixedModule.isGram.rows group1_independent
  have hn : latOf (fun j => latticePoint mixedModule.b (B1 j)) ⊤ ≠ ⊥ := by
    rw [h.latOf_eq_bot_iff]
    exact top_ne_bot
  rw [latOf_top, ← latOf_rowSpan] at hn
  exact hn

theorem group1_stable :
    Semistable (stage changedBasis (support 2 \ support 1)) ∧
    normalizedDet (stage changedBasis (support 2 \ support 1)) = Real.sqrt (weight 1) := by
  rw [← group1_stage]
  exact scaled_group_from_rows mixedModule.isGram B1 group1_independent
    3 (by norm_num) Q1 Q1_det group1_gram group1_nonzero

theorem group2_range :
    Set.range index2 = support 3 \ support 2 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, index2, support, prefixSet, Fin.exists_fin_succ]

theorem group2_stage :
    latOf mixedModule.b (rowSpan B2) = stage changedBasis (support 3 \ support 2) :=
  selected_span index2 B2 B2_is_selected _ group2_range

theorem group2_nonzero : latOf mixedModule.b (rowSpan B2) ≠ ⊥ := by
  have h := mixedModule.isGram.rows group2_independent
  have hn : latOf (fun j => latticePoint mixedModule.b (B2 j)) ⊤ ≠ ⊥ := by
    rw [h.latOf_eq_bot_iff]
    exact top_ne_bot
  rw [latOf_top, ← latOf_rowSpan] at hn
  exact hn

theorem group2_stable :
    Semistable (stage changedBasis (support 3 \ support 2)) ∧
    normalizedDet (stage changedBasis (support 3 \ support 2)) = Real.sqrt (weight 2) := by
  rw [← group2_stage]
  exact scaled_group_from_rows mixedModule.isGram B2 group2_independent
    7 (by norm_num) Q2 Q2_det group2_gram group2_nonzero


theorem canonical_mixed : IsCanonical (spannedLattice mixedModule.b)
    (fun i => stage changedBasis (support i)) 3 := by
  have h := canonical_support_chain changedGram support 3
    (by simp [support, prefixSet]) (by simp [support, prefixSet])
    prefixes_strict physical_cross weight
    (by intro i hi; interval_cases i <;> first
        | exact group0_stable | exact group1_stable | exact group2_stable)
    (by intro i hi; interval_cases i <;> apply Real.sqrt_lt_sqrt <;> norm_num [weight])
  rw [lat_eq_latOf]
  rw [full_lattice_transport mixedModule.b change changeBack change_inverse] at h
  exact h

def prefixIndex0 : Fin 0 → Fin 36 := Fin.elim0
theorem prefixRows0 : A0 = fun j => changeᵀ (prefixIndex0 j) := by decide
theorem prefixRange0 : Set.range prefixIndex0 = support 0 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, prefixIndex0, support, prefixSet, Fin.exists_fin_succ]
theorem prefixStage0 :
    sublattice mixedModule.b receipt0.inputRows = stage changedBasis (support 0) := by
  rw [sublattice_eq, RowReceipt.inputRows, row_span_list]
  exact selected_span prefixIndex0 A0 prefixRows0 _ prefixRange0

def prefixIndex1 : Fin 2 → Fin 36 := ![32,33]
theorem prefixRows1 : A1 = fun j => changeᵀ (prefixIndex1 j) := by decide
theorem prefixRange1 : Set.range prefixIndex1 = support 1 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, prefixIndex1, support, prefixSet, Fin.exists_fin_succ]
theorem prefixStage1 :
    sublattice mixedModule.b receipt1.inputRows = stage changedBasis (support 1) := by
  rw [sublattice_eq, RowReceipt.inputRows, row_span_list]
  exact selected_span prefixIndex1 A1 prefixRows1 _ prefixRange1

def prefixIndex2 : Fin 34 → Fin 36 := ![32,33,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
theorem prefixRows2 : A2 = fun j => changeᵀ (prefixIndex2 j) := by decide
theorem prefixRange2 : Set.range prefixIndex2 = support 2 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, prefixIndex2, support, prefixSet, Fin.exists_fin_succ]
theorem prefixStage2 :
    sublattice mixedModule.b receipt2.inputRows = stage changedBasis (support 2) := by
  rw [sublattice_eq, RowReceipt.inputRows, row_span_list]
  exact selected_span prefixIndex2 A2 prefixRows2 _ prefixRange2

def prefixIndex3 : Fin 36 → Fin 36 := ![32,33,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,34,35]
theorem prefixRows3 : A3 = fun j => changeᵀ (prefixIndex3 j) := by decide
theorem prefixRange3 : Set.range prefixIndex3 = support 3 := by
  ext j
  fin_cases j <;> simp [Set.mem_range, prefixIndex3, support, prefixSet, Fin.exists_fin_succ]
theorem prefixStage3 :
    sublattice mixedModule.b receipt3.inputRows = stage changedBasis (support 3) := by
  rw [sublattice_eq, RowReceipt.inputRows, row_span_list]
  exact selected_span prefixIndex3 A3 prefixRows3 _ prefixRange3


theorem mixed_written : IsWrittenFiltration mixedModule
    (receipts.map RowReceipt.outputRows) := by
  apply receipt_written_from_chain mixedModule receipts
    (fun i => stage changedBasis (support i)) 3 canonical_mixed rfl
  intro i hi
  interval_cases i <;> first
    | exact prefixStage0 | exact prefixStage1 | exact prefixStage2 | exact prefixStage3

#print axioms Q1_det
#print axioms equal_written
#print axioms canonical_mixed
#print axioms mixed_written
end DASHI.AnthropicMixedFiltrationEndpointExact
