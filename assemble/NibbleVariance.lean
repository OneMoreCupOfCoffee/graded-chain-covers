import NibbleAbsent
import NibbleLoadMoment
import NibbleChoice

/-! A second moment against the random survival indicator controls
the total cost of degree repair without a union bound over vertices. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} [Fintype E] (B : E → Finset V)
    (S : Finset V) (w : E → ℝ) {s : ℕ} {κ : ℝ}

variable {τ η : ℝ} (h : Regular B S w κ) (hk : 0 ≤ κ) (hsize : ∀ i, (B i).card ≤ s)
    (hτ : 0 ≤ τ) (μ : Finset E → ℝ) (hsurv : Survives B S w μ τ)
include h hk hsize hτ hsurv

theorem variance (v : V) (hv : v ∈ S) :
    avg μ (fun X => (error B (left B S X) (raw B w τ (left B S X)) v)^2) ≤
      scatter s τ (upper s τ κ) κ := by
  let f (X : Finset E) := deg B (raw B w τ (left B S X)) v
  let g (X : Finset E) : ℝ := if v ∈ left B S X then 1 else 0
  have a : exp (-τ) ≤ avg μ f := avg_degree B S w h hk hsize hτ μ hsurv v hv
  have b : avg μ (fun X => (f X)^2) ≤ upper s τ κ + upper s τ κ * exp (τ*s) * (s*κ) :=
    avg_degree_sq B S w h hk hsize hτ μ hsurv v hv
  have hg : avg μ g = exp (-τ) := vertex_prob B S w μ h hsurv v hv
  have hf (X : Finset E) : f X * g X = f X := support_degree B w _ v τ
  change avg μ (fun X => (f X - g X)^2) ≤ _
  rw [square_error μ f g hf (fun X => by unfold g; split <;> norm_num),hg,scatter]
  linarith

theorem total_error [Fintype V] (hn : ∀ X, 0 ≤ μ X) (ht : ∑ X, μ X = 1)
    (he : 0 < η) (hb : scatter s τ (upper s τ κ) κ ≤ η^2) :
    avg μ (fun X => ∑ v, |error B (left B S X) (raw B w τ (left B S X)) v|) ≤
      (s * η) * ∑ i, w i := by
  rw [avg_sum]
  calc
    _ ≤ ∑ v : V, if v ∈ S then η else 0 := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv]
        exact avg_abs μ hn ht _ he ((variance B S w h hk hsize hτ μ hsurv v hv).trans hb)
      have ha (X : Finset E) : v ∉ left B S X := fun hX => hv (mem_sdiff.mp hX).1
      simp only [error,absent B w _ v (ha _),ha,hv,↓reduceIte,sub_zero,abs_zero,avg_const μ ht]
      exact le_rfl
    _ ≤ _ := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
        mul_right_comm (s:ℝ) η]
      exact mul_le_mul_of_nonneg_right (card_le_mass B S w h hsize) he.le

theorem total_raw :
    avg μ (fun X => ∑ i, raw B w τ (left B S X) i) ≤ upper s τ κ * ∑ i, w i := by
  rw [avg_sum,mul_sum]
  exact sum_le_sum fun i _ => (raw_avg B S w h hk hsize hτ μ hsurv i).2

#print axioms variance
#print axioms total_error
#print axioms total_raw
end Dasef.Nibble
