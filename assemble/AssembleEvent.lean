import JointContract

/-!
The finite events can overlap. For each different pair we may choose
the direction in which a relative joint bound is available. Thinning
equalizes all marginal weights before integral rounding. Dropping the
auxiliary coins from the rounded outcomes can only decrease their count.
-/
namespace Reversal
open Finset Dasef.Joint
open scoped Classical
noncomputable section

variable {Ω V : Type} [Fintype Ω] [Fintype V]

def relativeHit (μ : Ω → ℝ) (H : Ω → V → Prop) (κ : ℝ) (u v : V) : Prop :=
  chance μ (fun o => H o u ∧ H o v) ≤ κ * chance μ (fun o => H o u)

theorem round_events {s : ℕ} {ε κ D : ℝ} (rounds : Rounds s ε κ)
    (μ : Ω → ℝ) (H : Ω → V → Prop) (pos : 0 < D)
    (nn : ∀ o, 0 ≤ μ o) (tot : ∑ o, μ o = 1)
    (size : ∀ o, (univ.filter (H o)).card ≤ s)
    (single : ∀ v, 1/D ≤ chance μ (fun o => H o v))
    (pair : ∀ u v, u ≠ v → relativeHit μ H κ u v ∨ relativeHit μ H κ v u) :
    ∃ Q : Finset Ω, (Q.card : ℝ) ≤ (1+ε)*D ∧ ∀ v, ∃ o ∈ Q, H o v := by
  obtain ⟨ν,hn,ht,hs,hp⟩ := thin μ nn tot H (1/D) (one_div_pos.mpr pos).le single
  have frac : Fractional s D κ ν (thinned H) := by
    refine ⟨pos,hn,ht,?_,hs,?_⟩
    · intro w
      refine (card_le_card ?_).trans (size w.1)
      intro v hv
      exact mem_filter.mpr ⟨mem_univ v,(mem_filter.mp hv).2.1⟩
    intro u v ne
    rcases pair u v ne with bound|bound
    · exact hp u v κ bound
    have swap : (fun w => thinned H w u ∧ thinned H w v) =
        (fun w => thinned H w v ∧ thinned H w u) :=
      funext fun _ => propext and_comm
    rw [swap]
    exact hp v u κ bound
  obtain ⟨Q,small,hit⟩ := rounds frac
  refine ⟨Q.image Prod.fst,(Nat.cast_le.mpr card_image_le).trans small,?_⟩
  intro v
  obtain ⟨w,hw,h⟩ := hit v
  exact ⟨w.1,mem_image_of_mem Prod.fst hw,h.1⟩

#print axioms round_events
end
end Reversal
