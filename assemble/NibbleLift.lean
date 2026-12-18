import NibbleLiftData

/-! A cover using singleton placeholders maps back to actual outcomes.
The image operation drops duplicates without losing any vertices. -/
noncomputable section
namespace Dasef.Nibble
open Finset
open scoped Classical

namespace Lift
variable {Ω V : Type} [Fintype Ω] [Fintype V] {s : ℕ} {D κ : ℝ}
    {μ : Ω → ℝ} {I : Ω → V → Prop}

theorem original (h : Joint.Fractional s D κ μ I) (X : Finset (Ω ⊕ V))
    (hc : univ ⊆ X.biUnion (edge I)) :
    ∃ Z : Finset Ω, Z.card ≤ X.card ∧ ∀ v, ∃ o ∈ Z, I o v := by
  choose pick hp using incident h
  let f : Ω ⊕ V → Ω := Sum.elim id pick
  refine ⟨X.image f,card_image_le,?_⟩
  intro v
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (hc (mem_univ v))
  refine ⟨f i,mem_image_of_mem _ hi,?_⟩
  cases i with
  | inl o => exact (mem_filter.mp hv).2
  | inr u =>
    have e : v = u := mem_singleton.mp hv
    subst v
    exact hp u
end Lift

theorem lift (h : Integral) : Joint.Rounding := by
  intro s δ hδ
  obtain ⟨κ,hκ,hr⟩ := h (s+1) δ hδ
  refine ⟨κ,hκ,?_⟩
  intro Ω V _ _ D μ I hf
  obtain ⟨X,hX,hc⟩ := hr (Lift.edge I) univ (Lift.weight V D μ) (Lift.size hf)
    (fun v => ⟨.inr v,rfl⟩) (Lift.regular hf)
  rw [Lift.total hf] at hX
  obtain ⟨Z,hZ,hcov⟩ := Lift.original hf X hc
  exact ⟨Z,(Nat.cast_le.mpr hZ).trans hX,hcov⟩

#print axioms Lift.original
#print axioms lift
end Dasef.Nibble
