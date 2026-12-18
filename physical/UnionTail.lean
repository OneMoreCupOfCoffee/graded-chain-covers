import BlockMean

/-! Finite union bounds for events under the uniform law.
These estimates do not require independence. -/
namespace BlockMean
open Finset
open scoped Classical
noncomputable section
variable {A ι : Type} [Fintype A]

theorem prob_mono {p q : A → Prop} (h : ∀ y, p y → q y) : prob p ≤ prob q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (card_le_card fun y hy =>
    mem_filter.mpr ⟨mem_univ _,h y (mem_filter.mp hy).2⟩)

theorem prob_or (p q : A → Prop) :
    prob (fun y => p y ∨ q y) ≤ prob p + prob q := by
  unfold prob
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (card_union_le (univ.filter p) (univ.filter q))
  intro y hy
  simpa using hy

theorem prob_any (I : Finset ι) (p : ι → A → Prop) :
    prob (fun y => ∃ i ∈ I, p i y) ≤ ∑ i ∈ I, prob (p i) := by
  unfold prob
  rw [← sum_div,← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (card_biUnion_le (s := I) (t := fun i => univ.filter (p i)))
  intro y hy
  simpa using hy

theorem prob_exists [Fintype ι] (p : ι → A → Prop) :
    prob (fun y => ∃ i, p i y) ≤ ∑ i, prob (p i) := by
  simpa only [mem_univ,true_and] using prob_any univ p

#print axioms prob_mono
#print axioms prob_or
#print axioms prob_any
#print axioms prob_exists
end
end BlockMean
