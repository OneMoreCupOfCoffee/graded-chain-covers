import FreePartition
import FreeFiber

/-! A partition of all weak words by independent Boolean choices.
The sum over realized rectangles is bounded by the sum of the local
charges, without conditioning on rank or on any sampling process. -/
namespace Tickets.Deck.Space.Free
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] [BoundedOrder P] [Fintype X] {r : ℕ}

theorem box_full (g : X → Fin r) (y : X → W r P) : Full (box g y) :=
  fun _ => ⟨rfl,rfl⟩

theorem class_count [Fintype P] [Nontrivial P] (g : X → Fin r) (y : X → W r P) :
    (univ.filter (box g y).inside).card = ∏ j, 2^(active g y j).card :=
  population _ (box_full g y) (box_strict g y)

theorem family_fee (P : Type) [PartialOrder P] [BoundedOrder P] [Nontrivial P] [Fintype P]
    (g : X → Fin r) :
    (∑ R ∈ family P g, (R.fee:ℝ)) ≤ ∑ y : X → W r P, charge g y := by
  let rate (R : Rectangle X P r) := ∏ j, 1 / Real.sqrt (((R.band j).sites.card:ℝ) + 1)
  have h : ∀ y : X → W r P, y ∈ univ → box g y ∈ family P g :=
    fun y hy => mem_image_of_mem _ hy
  change _ ≤ ∑ y : X → W r P, rate (box g y)
  rw [← sum_fiberwise_of_maps_to' h rate]
  apply sum_le_sum
  intro R hr
  obtain ⟨y,_,rfl⟩ := mem_image.mp hr
  have eq : (univ.filter fun z => box g z = box g y) = univ.filter (box g y).inside := by
    ext z
    simp only [mem_filter,inside_iff g]
  rw [sum_const,nsmul_eq_mul,eq]
  exact fee_bound _ (box_full g y) (box_strict g y)

theorem free_boxes (P : Type) [PartialOrder P] [BoundedOrder P] [Nontrivial P] [Fintype P]
    (g : X → Fin r) :
    ∃ C : Finset (Rectangle X P r),
      (∀ y : X → W r P, ∃ R ∈ C, R.inside y) ∧
      (∑ R ∈ C, (R.fee:ℝ)) ≤ ∑ y : X → W r P, charge g y := by
  refine ⟨family P g,?_,family_fee P g⟩
  intro y
  obtain ⟨R,⟨mem,inside⟩,_⟩ := partition g y
  exact ⟨R,mem,inside⟩

#print axioms box_full
#print axioms class_count
#print axioms family_fee
#print axioms free_boxes

end
end Tickets.Deck.Space.Free
