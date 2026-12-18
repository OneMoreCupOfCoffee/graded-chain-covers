import ControlTarget
import WordStock
import ScalarChoices
import BuildEmpirical
import BoundTarget

/-! At the chosen row, marker and span sizes, the scalar tests suffice
for a control witness on every globally passing request with distinct
decoded rows. Every component uses the same physical word. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] [Nonempty P] {rank : P → ℕ} {r : ℕ}

set_option maxHeartbeats 500000 in
theorem sound_of_bounds {s T L S m d : ℕ} {C e δ : ℝ} {A : Deck rank r}
    (hs : 0 < s) (hc : 0 < C)
    (elm : Elementary r (Fintype.card (W r P)) s T L S m d δ e)
    (bound : ScalarBound A s T d C e) : SoundAt A s T L S m d C e δ := by
  intro X β J H _ _ _ _ _ _ _ hβ hJ B ℓ h rest close z good box inj
  obtain ⟨hm,hd,hdp,hdc,eta,ample,moves,room,markers,active,seeds⟩ := elm
  obtain ⟨large,enough,logs,expansion,entries,fee⟩ := bound
  let t := ((s^48*d:ℕ):ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = (((s^48*d)^2:ℕ):ℝ) := (Nat.cast_pow _ _).symm
  obtain ⟨stocks⟩ :=
    h.word_stock good box inj ht ht2 (Nat.cast_nonneg _) hm ample moves room
  obtain ⟨E,et,ec,ex,ea⟩ :=
    h.build_empirical hβ rest close good box inj hs hd large enough
  have γeq : E.data.γ = gamma r P := rfl
  have θeq : E.data.θ = ((2*T*d:ℕ):ℝ) * rho r P t := by
    change (B.span:ℝ) * rho r P E.t = _
    rw [h.width,et]
  have remEq : E.data.remainder B.span (rho r P E.t) =
      expError (2*E.data.θ*E.cap) (E.data.θ^2*E.data.γ)
        (logError B.span (rho r P E.t) E.data.γ E.cap) := rfl
  have tol : 0 ≤ E.tolerance := by rw [ex]; exact sampleCap_nn large
  have err : ∀ j, 0 ≤ E.τ j := by
    rw [ea]
    intro j
    unfold residualCap
    positivity
  let u := B.request z box inj
  refine ⟨box,inj,⟨⟨E,δ,_,hdp.le,hdc,?_,eta,stocks,?_,?_,?_,markers,?_,?_,?_⟩⟩⟩
  · positivity
  · rw [h.width,et,γeq,ec]
    exact logs
  · rw [θeq,ec,γeq,h.width,et]
    exact expansion
  · rw [remEq,γeq,θeq,ec,h.width,et]
    exact entries
  · rw [h.width]
    exact active
  · rw [hJ]
    have weight : 0 ≤ 1 - (1 - 1/(S:ℝ)) := by rw [sub_sub_cancel]; positivity
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (slots_bound u)) weight).trans seeds
  · refine (E.exponent_le_feeCap (E.data.remainder_nn _ _) tol err).trans ?_
    rw [request_available,hβ,remEq,γeq,θeq,ec,h.width,et,ex,ea]
    exact fee

#print axioms sound_of_bounds
end
end Tickets.Deck.Space
