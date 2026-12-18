import NibbleBase

/-! The new degree is zero at deleted vertices. The loss is measured
against the random survival indicator, even for single-vertex edges. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} [Fintype E] (B : E → Finset V)
    (S : Finset V) (w : E → ℝ) {s : ℕ} {κ : ℝ}

variable {τ : ℝ} (μ : Finset E → ℝ)

def Survives (τ : ℝ) : Prop :=
  ∀ A : Finset V, A ⊆ S → avg μ (fun X => if A ⊆ left B S X then 1 else 0) =
    exp (-τ * load B w A)

theorem vertex_prob (h : Regular B S w κ) (hsurv : Survives B S w μ τ)
    (v : V) (hv : v ∈ S) :
    avg μ (fun X => if v ∈ left B S X then 1 else 0) = exp (-τ) := by
  have hl : load B w {v} = 1 := by
    refine Eq.trans ?_ ((h.unit v).trans (ite_eq_left hv))
    unfold load deg
    exact sum_congr rfl fun i _ => by
      by_cases hi : v ∈ B i <;> simp [hi]
  simpa only [singleton_subset_iff,hl,mul_one] using hsurv {v} (singleton_subset_iff.mpr hv)

theorem absent (Y : Finset V) (v : V) (hv : v ∉ Y) (τ : ℝ) :
    deg B (raw B w τ Y) v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : v ∈ B i
  · have hs : ¬ B i ⊆ Y := fun h => hv (h hi)
    simp [raw,hi,hs]
  · simp [hi]

theorem support_degree (Y : Finset V) (v : V) (τ : ℝ) :
    deg B (raw B w τ Y) v * (if v ∈ Y then 1 else 0) = deg B (raw B w τ Y) v := by
  by_cases hv : v ∈ Y
  · simp [hv]
  · rw [absent B w Y v hv,zero_mul]

#print axioms vertex_prob
#print axioms absent
#print axioms support_degree
end Dasef.Nibble
