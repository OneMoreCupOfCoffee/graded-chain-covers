import NibbleOne
import NibbleIterate
import NibbleLift

/-! Direct finite rounding of a weighted cover at fixed maximum set
size, using only the pair bound. The output is a set of original edges. -/
namespace Dasef.Nibble

theorem integral : Integral := iterate one_step

theorem rounding : Joint.Rounding := lift integral

#print axioms integral
#print axioms rounding
end Dasef.Nibble
