import NibbleBase

/-! Move sums between vertices and the fixed edge inventory, including
empty edges and repeated copies. -/
noncomputable section
namespace Dasef.Nibble.Repair
open Finset
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V) (a : E → ℝ)

theorem degree_sum (f : V → ℝ) :
    (∑ v, f v * deg B a v) = ∑ i, (∑ v ∈ B i, f v) * a i := by
  simp only [deg,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite]

theorem total_deg : (∑ v, deg B a v) = ∑ i, ((B i).card:ℝ) * a i := by
  simpa using degree_sum B a (fun _ => 1)

theorem degree_drop (u : E → ℝ) {s : ℕ} (hsize : ∀ i, (B i).card ≤ s)
    (hu : ∀ i, u i ≤ a i) :
    (∑ v, (deg B a v - deg B u v)) ≤ (s:ℝ) * ∑ i, (a i - u i) := by
  rw [sum_sub_distrib,total_deg,total_deg,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize i)) (sub_nonneg.mpr (hu i))

#print axioms degree_sum
#print axioms total_deg
#print axioms degree_drop
end Dasef.Nibble.Repair
