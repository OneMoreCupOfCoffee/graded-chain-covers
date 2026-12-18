import NibbleBase

/-! Deterministic support and pair bounds for the boosted weights.
The input set can be any subset of the vertex space. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} (B : E → Finset V) (S : Finset V)
    (w : E → ℝ) (τ : ℝ) (Y : Finset V)

theorem left_subset (X : Finset E) : left B S X ⊆ S := sdiff_subset

theorem raw_nonneg (hw : ∀ i, 0 ≤ w i) (i : E) : 0 ≤ raw B w τ Y i := by
  unfold raw
  split
  · exact mul_nonneg (exp_pos _).le (hw i)
  · exact le_rfl

theorem raw_inside (i : E) (hi : 0 < raw B w τ Y i) : B i ⊆ Y := by
  by_contra h
  simp [raw,h] at hi

variable [Fintype E] {s : ℕ} {κ : ℝ}

theorem raw_pair (h : Regular B S w κ) (hsize : ∀ i, (B i).card ≤ s)
    (hτ : 0 ≤ τ) (u v : V) (hne : u ≠ v) :
    pair B (raw B w τ Y) u v ≤ exp (τ * s) * κ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.small u v hne) (exp_pos (τ * s)).le)
  unfold pair
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases huv : u ∈ B i ∧ v ∈ B i
  · simp only [ite_eq_left huv]
    unfold raw boost
    split
    · refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (h.nonneg i)
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr (hsize i))) hτ
    · exact mul_nonneg (exp_pos _).le (h.nonneg i)
  · simp [huv]

#print axioms left_subset
#print axioms raw_nonneg
#print axioms raw_inside
#print axioms raw_pair
end Dasef.Nibble
