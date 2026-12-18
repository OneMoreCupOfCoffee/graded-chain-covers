import PathChoices

/-!
Each target can order the slots differently. Its labels must inject
into the very same sample space, with the same weights and marker lists.
This prevents substituting different probability laws for different
tiles. Extra samples with no hits may be present.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

abbrev Label (X W J β A O : Type) (p q : ℕ) :=
  RowMap J β p q × ((Slot J p q → A) × ((X → W) × (Slot J p q → O)))

variable {X W G M J D S β O Z : Type} [Fintype X] [DecidableEq X] [Fintype W]
  [AddCommGroup G] [Fintype M] [DecidableEq M] [Fintype J] [Fintype D] [Fintype S]
  [Fintype β] [Fintype O] [Fintype Z] {p q : ℕ}

namespace Launch
variable (a : Launch X W G J β (D × S) p q)

def scale : ℝ :=
  (Fintype.card (Slot J p q → D × S) : ℝ) * Fintype.card (RowMap J β p q) *
    (norm J β (D × S) * a.layer.card)

theorem mass_as_sum (f : RowMap J β p q → (Slot J p q → D × S) → (X → W) → ℝ) :
    a.mass f = (∑ σ, ∑ w, a.load f σ w) / a.scale := by
  simp only [mass,mean,← sum_div,div_div,scale]

theorem scale_pos [Nonempty D] [Nonempty S]
    (rows : Fintype.card J + p + q ≤ Fintype.card β) (pos : 0 < a.layer.card) :
    0 < a.scale := by
  have hR : 0 < Fintype.card (RowMap J β p q) := by
    rw [Fintype.card_embedding_eq]
    apply Nat.descFactorial_pos.mpr
    simp only [Slot,Fintype.card_sum,Fintype.card_fin]
    omega
  have hT : 0 < Fintype.card (Slot J p q → D × S) := Fintype.card_pos
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hR))
    (mul_pos (norm_pos J β (D × S) (by omega)) (Nat.cast_pos.mpr pos))

variable (g : J ↪ β) (d : J → D × S) (e : Ends p q β D S)
  (F : RowMap J β p q → (Slot J p q → D × S) → Frame M J X W p q)
  (P : Z → ℝ) (H : Z → M × Bool → Finset X) (A : Z → MarkerEvent (M × Bool) X)

/-- Only matching, admissible anchors require local draws. -/
structure Chart (O : Type) where
  label : Label X W J β (D × S) O p q ↪ Z
  draw : ∀ σ w, ∀ y ∈ a.layer, a.passes σ w y → assigns g σ → matchesTag d w →
    (F σ w).allowed e σ w y →
    Paths (F σ w) e σ w y P H A a.scale (fun c => label (σ,w,y,c))

theorem compare [Nonempty D] [Nonempty S]
    (rows : Fintype.card J + p + q ≤ Fintype.card β) (pos : 0 < a.layer.card)
    (nn : ∀ z, 0 ≤ P z) (table : a.Chart g d e F P H A O) :
    a.mass (designated g d e F) ≤ markerMass P H (fun z ω => (A z).hit ω) := by
  have hp := a.scale_pos rows pos
  let cost (z : Z) := a.scale * pay P H A z
  have hn (z : Z) : 0 ≤ cost z := mul_nonneg hp.le (pay_nn H A nn z)
  rw [mass_as_sum,div_le_iff₀ hp,mul_comm]
  have big : (∑ t, cost (table.label t)) ≤ a.scale * markerMass P H (fun z ω => (A z).hit ω) := by
    rw [markerMass,mul_sum]
    change (∑ t, cost (table.label t)) ≤ ∑ z, cost z
    rw [← sum_image table.label.injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hn z)
  refine le_trans ?_ big
  simp only [Fintype.sum_prod_type]
  apply sum_le_sum
  intro σ _
  apply sum_le_sum
  intro w _
  unfold load
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ a.layer)
    (fun y _ _ => sum_nonneg fun _ _ => hn _))
  apply sum_le_sum
  intro y hy
  have zero : 0 ≤ ∑ c, cost (table.label (σ,w,y,c)) := sum_nonneg fun _ _ => hn _
  by_cases pass : a.passes σ w y
  · rw [ite_eq_left pass,designated]
    split
    next ha =>
      by_cases yes : (F σ w).allowed e σ w y
      · exact paths_lower nn hp.le yes (table.draw σ w y hy pass ha.1 ha.2 yes)
      rw [Frame.weight,ite_eq_right yes]
      exact zero
    exact zero
  rw [ite_eq_right pass]
  exact zero

#print axioms mass_as_sum
#print axioms scale_pos
#print axioms compare
end Launch
end
end Reversal
