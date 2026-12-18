import NibbleBase

/-! Uniform rounding target with singleton placeholders in a fixed
inventory and a subset of active vertices. -/
noncomputable section
namespace Dasef.Nibble
open Finset
open scoped Classical

def Integral : Prop :=
  ∀ (s : ℕ) (δ : ℝ), 0 < δ → ∃ κ : ℝ, 0 < κ ∧
    ∀ {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V) (S : Finset V) (w : E → ℝ),
      (∀ i, (B i).card ≤ s) → (∀ v, ∃ i, B i = {v}) → Regular B S w κ →
      ∃ X : Finset E, (X.card:ℝ) ≤ (1+δ) * ∑ i, w i ∧ S ⊆ X.biUnion B

theorem incident {Ω V : Type} [Fintype Ω] [Fintype V] {s : ℕ} {D κ : ℝ}
    {μ : Ω → ℝ} {I : Ω → V → Prop} (h : Joint.Fractional s D κ μ I) (v : V) :
    ∃ o, I o v := by
  by_contra hu
  have hzero : Joint.chance μ (fun o => I o v) = 0 := by
    refine sum_eq_zero fun o _ => ?_
    exact ite_eq_right (fun ho => hu ⟨o,ho⟩)
  exact (div_pos zero_lt_one h.pos).ne' ((h.single v).symm.trans hzero)

#print axioms incident
end Dasef.Nibble
