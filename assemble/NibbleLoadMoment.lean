import NibbleFactor
import NibbleAverage

/-! Lower first moment and upper second moment of the boosted residual
degree at a vertex, both taken before conditioning on its survival. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} [Fintype E] (B : E → Finset V)
    (S : Finset V) (w : E → ℝ) {s : ℕ} {κ τ : ℝ}
    (h : Regular B S w κ) (hk : 0 ≤ κ) (hsize : ∀ i, (B i).card ≤ s)
    (hτ : 0 ≤ τ) (μ : Finset E → ℝ)
    (hsurv : ∀ A : Finset V, A ⊆ S →
      avg μ (fun X => if A ⊆ left B S X then 1 else 0) = exp (-τ * load B w A))

include h hk hsize hτ hsurv

theorem avg_degree (v : V) (hv : v ∈ S) :
    exp (-τ) ≤ avg μ (fun X => deg B (raw B w τ (left B S X)) v) := by
  have ht : deg B w v = 1 := (h.unit v).trans (ite_eq_left hv)
  refine le_trans (b := exp (-τ) * deg B w v) (by rw [ht,mul_one]) ?_
  unfold deg
  rw [avg_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : v ∈ B i
  · simp only [hi,↓reduceIte]
    exact (raw_avg B S w h hk hsize hτ μ hsurv i).1
  · simp [hi,avg]

theorem avg_degree_sq (v : V) (hv : v ∈ S) :
    avg μ (fun X => (deg B (raw B w τ (left B S X)) v)^2) ≤
      upper s τ κ + upper s τ κ * exp (τ*s) * (s*κ) := by
  let D := fun i => if v ∈ B i then w i else 0
  let R := fun X i => if v ∈ B i then raw B w τ (left B S X) i else 0
  let O := fun i j => if v ∈ B i ∧ v ∈ B j ∧ ¬ (B i ∩ B j ⊆ {v}) then w i * w j else 0
  have ht : ∑ i, D i = 1 := (h.unit v).trans (ite_eq_left hv)
  have hb (i j : E) : avg μ (fun X => R X i * R X j) ≤
      upper s τ κ * (D i * D j) + upper s τ κ * exp (τ*s) * O i j := by
    by_cases hi : v ∈ B i
    · by_cases hj : v ∈ B j
      · simp only [R,D,hi,hj,↓reduceIte]
        exact raw_prod_avg B S w h hk hsize hτ μ hsurv i j v hi hj
      · simp [R,D,O,hj,avg]
    · simp [R,D,O,hi,avg]
  calc
    _ = ∑ i, ∑ j, avg μ (fun X => R X i * R X j) := avg_square μ R
    _ ≤ ∑ i, ∑ j, (upper s τ κ * (D i * D j) + upper s τ κ * exp (τ*s) * O i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
    _ = upper s τ κ * ((∑ i, D i) * (∑ j, D j)) +
          upper s τ κ * exp (τ*s) * (∑ i, ∑ j, O i j) := by
      simp only [sum_add_distrib,← mul_sum,← sum_mul]
    _ ≤ _ := by
      rw [ht,mul_one,mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (overlap B S w h hk hsize v hv)
        (mul_nonneg (exp_pos _).le (exp_pos _).le))

#print axioms avg_degree
#print axioms avg_degree_sq
end Dasef.Nibble
