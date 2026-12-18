import AssembleLaw
import Nibble

/-!
The fixed-size rounding threshold is chosen before the size of the
population and the alphabet. We retain whole tiles. Every request in
one tile is served by the same member of the resulting chain library.
-/
namespace Reversal
open Finset Dasef.Joint
open scoped Classical
noncomputable section
variable {Z I X V Y : Type} [Fintype Z] [Fintype I] [DecidableEq I]
  [DecidableEq X] [Fintype V] {r K L s : ℕ} {ε κ D : ℝ}

theorem round_markers (rounds : Rounds s ε κ)
    (P : Z → ℝ) (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
    (nn : ∀ z, 0 ≤ P z) (tot : ∑ z, P z ≤ 1) (hd : 0 < D)
    (marginal : ∀ v, 1/D ≤ markerMass P S (fun z ω => (A v z).hit ω))
    (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (pair : ∀ u v, u ≠ v → ahead S (A u) (A v) K L ∨ ahead S (A v) (A u) K L)
    (cap : ∀ z (ω : MarkerDraw (S z)), (univ.filter (fun v => (A v z).hit ω)).card ≤ s) :
    ∃ Q : Finset (Scene S), (Q.card : ℝ) ≤ (1+ε)*D ∧ ∀ v, ∃ o ∈ Q, incidence S A o v := by
  refine round_events rounds (sceneLaw P S) (incidence S A) hd
    (scene_nonneg P S nn tot) (scene_total P S) ?_ ?_ ?_
  · rintro (_|⟨z,ω⟩)
    · have empty : univ.filter (incidence S A none) = ∅ :=
        eq_empty_of_forall_notMem fun _ h => (mem_filter.mp h).2
      rw [empty,card_empty]
      exact Nat.zero_le _
    exact cap z ω
  · intro v
    rw [incidence_chance]
    exact marginal v
  intro u v ne
  exact (pair u v ne).imp (relative_of_ahead P S A nn tot hl small)
    (relative_of_ahead P S A nn tot hl small)

variable [PartialOrder Y]

def whole (C : Finset Y) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

def serves (C : Finset Y) (U : Finset (Fin r → Y)) : Prop :=
  ∀ f ∈ U, ∀ i, f i ∈ C

theorem library_at (rounds : Rounds s ε κ)
    (P : Z → ℝ) (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
    (tile : V → Finset (Fin r → Y))
    (nn : ∀ z, 0 ≤ P z) (tot : ∑ z, P z ≤ 1) (hd : 0 < D)
    (marginal : ∀ v, 1/D ≤ markerMass P S (fun z ω => (A v z).hit ω))
    (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (pair : ∀ u v, u ≠ v → ahead S (A u) (A v) K L ∨ ahead S (A v) (A u) K L)
    (cap : ∀ z (ω : MarkerDraw (S z)), (univ.filter (fun v => (A v z).hit ω)).card ≤ s)
    (common : ∀ z (ω : MarkerDraw (S z)), ∃ C, whole C ∧
      ∀ v, (A v z).hit ω → serves C (tile v)) :
    ∃ F : Finset (Finset Y), (F.card : ℝ) ≤ (1+ε)*D ∧
      (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, serves C (tile v) := by
  obtain ⟨Q,paid,hit⟩ := round_markers rounds P S A nn tot hd marginal hl small pair cap
  have any (o : Scene S) :
      ∃ C, whole C ∧ ∀ v, incidence S A o v → serves C (tile v) := by
    rcases o with _|⟨z,ω⟩
    · exact ⟨∅,by simp [whole],fun _ h => False.elim h⟩
    exact common z ω
  choose plan chain realize using any
  refine ⟨Q.image plan,(Nat.cast_le.mpr card_image_le).trans paid,?_,?_⟩
  · intro C hC
    obtain ⟨o,_,rfl⟩ := mem_image.mp hC
    exact chain o
  intro v
  obtain ⟨o,mem,h⟩ := hit v
  exact ⟨plan o,mem_image_of_mem plan mem,realize o v h⟩

/-- The threshold depends only on the maximum number of simultaneously
hit tiles and the desired relative overhead. -/
theorem library (s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ {Z I X V Y : Type} [Fintype Z] [Fintype I] [DecidableEq I]
      [DecidableEq X] [Fintype V] [PartialOrder Y] {r K L : ℕ} {D : ℝ}
      (P : Z → ℝ) (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
      (tile : V → Finset (Fin r → Y)),
      (∀ z, 0 ≤ P z) → (∑ z, P z ≤ 1) → 0 < D →
      (∀ v, 1/D ≤ markerMass P S (fun z ω => (A v z).hit ω)) →
      0 < L → (K:ℝ)/L ≤ κ →
      (∀ u v, u ≠ v → ahead S (A u) (A v) K L ∨ ahead S (A v) (A u) K L) →
      (∀ z (ω : MarkerDraw (S z)), (univ.filter (fun v => (A v z).hit ω)).card ≤ s) →
      (∀ z (ω : MarkerDraw (S z)), ∃ C, whole C ∧ ∀ v, (A v z).hit ω → serves C (tile v)) →
      ∃ F : Finset (Finset Y), (F.card : ℝ) ≤ (1+ε)*D ∧
        (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, serves C (tile v) := by
  obtain ⟨κ,hκ,rounds⟩ := Dasef.Nibble.rounding s ε hε
  refine ⟨κ,hκ,?_⟩
  intro Z I X V Y _ _ _ _ _ _ r K L D P S A tile nn tot hd single hl few pairs cap common
  exact library_at rounds P S A tile nn tot hd single hl few pairs cap common

#print axioms round_markers
#print axioms library_at
#print axioms library
end
end Reversal
