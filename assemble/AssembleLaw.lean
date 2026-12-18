import MarkerRows
import AssembleEvent

/-!
Complete a finite subprobability law with one empty outcome. Each real
outcome specifies a skeleton and a full independent order for every
marker stock. Equalities with the marker averages are exact.
-/
namespace Reversal
open Finset Dasef.Joint
open scoped Classical
noncomputable section
variable {Z I X V : Type}

abbrev Scene (S : Z → I → Finset X) := Option (Σ z, MarkerDraw (S z))

def observe (S : Z → I → Finset X) (H : ∀ z, MarkerDraw (S z) → Prop) : Scene S → Prop
  | none => False
  | some ⟨z,ω⟩ => H z ω

variable [DecidableEq X]

def incidence (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
    (o : Scene S) (v : V) : Prop :=
  observe S (fun z ω => (A v z).hit ω) o

/-- Only compatible pairs need a distinguishing marker row. The direction
of comparison is fixed for this pair, while the row may depend on z. -/
def ahead (S : Z → I → Finset X) (A B : Z → MarkerEvent I X) (K L : ℕ) : Prop :=
  ∀ z, (∃ ω : MarkerDraw (S z), (A z).hit ω ∧ (B z).hit ω) → ∃ i,
    (A z).time i < (B z).time i ∧ (B z).time i - (A z).time i ≤ K ∧
    (B z).time i ≤ (S z i).card ∧ L ≤ ((A z).rest i).card

variable [Fintype Z] [Fintype I] [DecidableEq I]
    (P : Z → ℝ) (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)

def sceneLaw : Scene S → ℝ
  | none => 1 - ∑ z, P z
  | some ⟨z,_⟩ => P z / Fintype.card (MarkerDraw (S z))

omit [DecidableEq X] in
theorem scene_nonneg (nn : ∀ z, 0 ≤ P z) (tot : ∑ z, P z ≤ 1) :
    ∀ o, 0 ≤ sceneLaw P S o
  | none => sub_nonneg.mpr tot
  | some ⟨z,_⟩ => div_nonneg (nn z) (Nat.cast_nonneg _)

omit [DecidableEq X] in
theorem scene_total : ∑ o, sceneLaw P S o = 1 := by
  have full (z : Z) : 0 < (Fintype.card (MarkerDraw (S z)) : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold MarkerDraw
    rw [Fintype.card_pi]
    apply prod_pos
    intro i _
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
    exact Nat.descFactorial_pos.mpr le_rfl
  rw [Fintype.sum_option,Fintype.sum_sigma]
  have one (z : Z) :
      ∑ ω : MarkerDraw (S z), sceneLaw P S (some ⟨z,ω⟩) = P z := by
    simp only [sceneLaw,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (full z).ne']
  rw [sum_congr rfl (fun z _ => one z)]
  exact sub_add_cancel _ _

omit [DecidableEq X] in
theorem scene_chance (H : ∀ z, MarkerDraw (S z) → Prop) :
    chance (sceneLaw P S) (observe S H) = markerMass P S H := by
  rw [chance,Fintype.sum_option,Fintype.sum_sigma,markerMass]
  simp only [observe,↓reduceIte,zero_add]
  refine sum_congr rfl fun z _ => ?_
  rw [mean,← mul_div_assoc,mul_sum,sum_div]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : H z ω <;> simp [sceneLaw,h]

theorem incidence_chance (u : V) :
    chance (sceneLaw P S) (fun o => incidence S A o u) =
      markerMass P S (fun z ω => (A u z).hit ω) :=
  scene_chance P S _

theorem relative_of_ahead {u v : V} (nn : ∀ z, 0 ≤ P z) (tot : ∑ z, P z ≤ 1)
    {K L : ℕ} {κ : ℝ} (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (step : ahead S (A u) (A v) K L) :
    relativeHit (sceneLaw P S) (incidence S A) κ u v := by
  let B (z : Z) : MarkerEvent I X := { A v z with
    gate := ∃ ω : MarkerDraw (S z), (A u z).hit ω ∧ (A v z).hit ω }
  have same : (fun o => incidence S A o u ∧ incidence S A o v) =
      observe S (fun z ω => (A u z).hit ω ∧ (B z).hit ω) := by
    funext o
    apply propext
    cases o with
    | none => simp [incidence,observe]
    | some p =>
      obtain ⟨z,ω⟩ := p
      change ((A u z).hit ω ∧ (A v z).hit ω) ↔ ((A u z).hit ω ∧ (B z).hit ω)
      constructor
      · exact fun h => ⟨h.1,⟨ω,h⟩,h.2.2⟩
      rintro ⟨hu,⟨_,_,hv⟩,obs⟩
      exact ⟨hu,hv.1,obs⟩
  unfold relativeHit
  have first : 0 ≤ chance (sceneLaw P S) (fun o => incidence S A o u) := by
    apply sum_nonneg
    intro o _
    split
    · exact scene_nonneg P S nn tot o
    exact le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small first)
  rw [same,scene_chance,incidence_chance]
  exact simultaneous_pair P S (A u) B nn hl (fun z _ joint => step z joint)

#print axioms scene_nonneg
#print axioms scene_total
#print axioms scene_chance
#print axioms incidence_chance
#print axioms relative_of_ahead
end
end Reversal
