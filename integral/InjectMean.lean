import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Effect of removing rows on ordinary column means. -/
namespace Simultaneous
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {S U : Finset I} {z : I → ℝ}

def avg (U : Finset I) (z : I → ℝ) : ℝ := (∑ i ∈ U, z i) / U.card

theorem avg_times (hU : 0 < U.card) (z : I → ℝ) :
    (U.card:ℝ) * avg U z = ∑ i ∈ U, z i :=
  mul_div_cancel₀ _ (by exact_mod_cast hU.ne')

theorem avg_abs {δ : ℝ} (hU : 0 < U.card)
    (h : ∀ i ∈ U, |z i| ≤ δ) : |avg U z| ≤ δ := by
  have pos : 0 < (U.card:ℝ) := by positivity
  rw [avg,abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem avg_erase_bound (sub : U ⊆ S) (hU : 0 < U.card)
    {f δ : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ δ)
    (few : (S.card:ℝ) - U.card ≤ S.card * f)
    (h : ∀ i ∈ S, |z i| ≤ δ) :
    |avg U z - avg S z| ≤ 4*f*δ := by
  have hS := hU.trans_le (card_le_card sub)
  have absU := avg_abs hU (fun i hi => h i (sub hi))
  have d : (S.card:ℝ)-U.card = ((S \ U).card:ℝ) := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have eq : (S.card:ℝ) * (avg U z - avg S z) =
      ∑ i ∈ S \ U, (avg U z - z i) := by
    rw [mul_sub,avg_times hS,sum_sub_distrib,sum_const,nsmul_eq_mul,← d,
      sub_mul,avg_times hU,← sum_sdiff sub]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ) by positivity)
  rw [show (S.card:ℝ)*|avg U z - avg S z| = |(S.card:ℝ)*(avg U z - avg S z)| by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S.card)], eq]
  calc
    _ ≤ ∑ _i ∈ S \ U, (δ + δ) :=
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i hi =>
        (abs_sub _ _).trans (add_le_add absU (h i (mem_sdiff.mp hi).1))
    _ = ((S.card:ℝ) - U.card)*(δ+δ) := by rw [sum_const,nsmul_eq_mul,d]
    _ ≤ (S.card:ℝ)*f*(δ+δ) := mul_le_mul_of_nonneg_right few (by positivity)
    _ ≤ _ := by nlinarith only [show 0 ≤ (S.card:ℝ)*f*δ by positivity]

#print axioms avg_times
#print axioms avg_abs
#print axioms avg_erase_bound
end
end Simultaneous
