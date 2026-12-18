import NibbleBase

/-! Scalar contraction at an overloaded vertex and the maximum loss
from applying all contractions on one edge. -/
noncomputable section
namespace Dasef.Nibble.Repair
open Finset
open scoped Classical

def factor (x : ℝ) := if 1 < x then x⁻¹ else 1

theorem factor_nonneg (x : ℝ) : 0 ≤ factor x := by
  unfold factor
  split
  · next h => exact inv_nonneg.mpr (zero_le_one.trans h.le)
  · exact zero_le_one

theorem factor_le (x : ℝ) : factor x ≤ 1 := by
  unfold factor
  split
  · next h => exact inv_le_one_of_one_le₀ h.le
  · exact le_rfl

theorem capped (x : ℝ) : factor x * x ≤ 1 := by
  unfold factor
  split
  · next h => exact (inv_mul_cancel₀ (zero_lt_one.trans h).ne').le
  · next h => rw [one_mul]; exact le_of_not_gt h

theorem factor_loss (x t : ℝ) (ht : t ≤ 1) : (1-factor x)*x ≤ |x-t| := by
  unfold factor
  split
  · next h =>
      rw [sub_mul,one_mul,inv_mul_cancel₀ (zero_lt_one.trans h).ne']
      exact (sub_le_sub_left ht x).trans (le_abs_self _)
  · rw [sub_self,zero_mul]
    exact abs_nonneg _

variable {V : Type} (f : V → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1)
include h0 h1

theorem edge_le (S : Finset V) (v : V) (hv : v ∈ S) : (∏ u ∈ S, f u) ≤ f v := by
  rw [← mul_prod_erase S f hv]
  exact mul_le_of_le_one_right (h0 v) (prod_le_one₀ (fun i _ => h0 i) (fun i _ => h1 i))

theorem edge_loss (S : Finset V) :
    1 - (∏ v ∈ S, f v) ≤ ∑ v ∈ S, (1 - f v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [prod_insert hv,sum_insert hv]
    have hu := prod_le_one₀ (s := S) (f := f) (fun i _ => h0 i) (fun i _ => h1 i)
    have hh := mul_nonneg (sub_nonneg.mpr (h1 v)) (sub_nonneg.mpr hu)
    linarith

#print axioms factor_nonneg
#print axioms factor_le
#print axioms capped
#print axioms factor_loss
#print axioms edge_le
#print axioms edge_loss
end Dasef.Nibble.Repair
