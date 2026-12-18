import NibbleIntegral
import NibbleIterateBound
import NibbleIterateChoice

/-! Conditional reduction of the uniform covering conclusion to the
single weighted step. The threshold is chosen before the input. -/
noncomputable section
namespace Dasef.Nibble
open Finset
open scoped Classical

theorem iterate (h : Step) : Integral := by
  intro s δ hδ
  obtain ⟨τ,ρ,a,m,ht,hρ,ha,he,hcost⟩ := iteration_parameters s δ hδ
  obtain ⟨K,hK,go⟩ := iterate_bound h s τ ρ a ht hρ ha he m
  refine ⟨K,hK,?_⟩
  intro E V _ _ B S w hsize hsing hw
  obtain ⟨X,hX,hcover⟩ := go B S w K hK.le le_rfl hsize hsing hw
  exact ⟨X,hX.trans (mul_le_mul_of_nonneg_right hcost
    (sum_nonneg fun i _ => hw.nonneg i)),hcover⟩

#print axioms iterate
end Dasef.Nibble
