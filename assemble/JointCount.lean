import JointThin

/-! Sum the event probabilities in both orders. Only outcomes in the
positive support need to obey the cardinality cap. -/
noncomputable section
namespace Dasef.Joint
open Finset
open scoped Classical

variable {Ω V : Type} [Fintype Ω] [Fintype V]

theorem cap_count (μ : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o) (hs : ∑ o, μ o = 1)
    (I : Ω → V → Prop) (b : ℝ) (hi : ∀ v, b ≤ chance μ (fun o => I o v))
    (s : ℕ) (hcap : ∀ o, 0 < μ o → (univ.filter (I o)).card ≤ s) :
    (Fintype.card V : ℝ) * b ≤ s := by
  calc
    _ = ∑ _ : V, b := by simp [nsmul_eq_mul]
    _ ≤ ∑ v, chance μ (fun o => I o v) := sum_le_sum fun v _ => hi v
    _ = ∑ o, ((univ.filter (I o)).card : ℝ) * μ o := by
      unfold chance
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ o, (s : ℝ) * μ o := by
      refine sum_le_sum fun o _ => ?_
      rcases (hμ o).eq_or_lt with hz|hp
      · simp only [← hz,mul_zero,le_refl]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap o hp)) hp.le
    _ = (s : ℝ) := by rw [← mul_sum,hs,mul_one]

#print axioms cap_count
end Dasef.Joint
