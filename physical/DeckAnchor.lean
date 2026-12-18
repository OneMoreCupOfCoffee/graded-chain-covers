import DeckPlan
import Extrema

/-! The anchor sees precisely one profile of strict flags when the
prescribed levels strictly increase and are attained by a word. No hash restriction
appears in the layer. The projection from words to flags is bijective. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}

def transpose (y : X → W r P) (j : Fin r) (x : X) := (y x).val j

omit [Fintype P] in
theorem transpose_injective : Function.Injective (transpose (X:=X) (P:=P) (r:=r)) := by
  intro y z eq
  funext x
  exact Subtype.ext (funext fun j => congrFun (congrFun eq j) x)

variable [Fintype X] [Nonempty β] [Nonempty S] [AddCommGroup H]
  (B : Space A X β S H K)

def total (rank : P → ℕ) (u : X → P) := ∑ x, rank (u x)

theorem anchor_mem (y : X → W r P) :
    y ∈ B.experiment.plan.layer ↔ ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j := by
  rw [Plan.layer,mem_filter,and_iff_right (mem_univ y)]
  change (∀ j, ((∑ x, B.score x (y x)) j).1 = B.level j) ↔ _
  simp only [Finset.sum_apply,Prod.fst_sum,score]

theorem profile (strict : StrictMono B.level) (y : X → W r P)
    (hy : y ∈ B.experiment.plan.layer) :
    transpose y ∈ History.layer (total rank) (fun j => (B.level j).toNat) := by
  have point (j : Fin r) : (total rank (transpose y j):ℤ) = B.level j := by
    rw [total,Nat.cast_sum]
    exact (B.anchor_mem y).mp hy j
  rw [History.mem_layer]
  constructor
  · intro i j lt
    refine lt_of_le_of_ne (fun x => (y x).property lt.le) ?_
    intro eq
    have wrong := strict lt
    rw [← point i,← point j,eq] at wrong
    exact (lt_irrefl _ wrong)
  intro j
  rw [← point j,Int.toNat_natCast]

theorem anchor_image (strict : StrictMono B.level)
    (nonnegative : ∀ j, 0 ≤ B.level j) :
    B.experiment.plan.layer.image transpose =
      History.layer (total rank (X:=X)) (fun j => (B.level j).toNat) := by
  ext f
  constructor
  · intro hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    exact B.profile strict y hy
  intro hf
  obtain ⟨increasing,levels⟩ := History.mem_layer.mp hf
  let y : X → W r P := fun x => ⟨fun j => f j x,fun _ _ h => increasing.monotone h x⟩
  refine mem_image.mpr ⟨y,(B.anchor_mem y).mpr ?_,rfl⟩
  intro j
  change (∑ x, (rank (f j x):ℤ)) = B.level j
  rw [← Nat.cast_sum]
  change (total rank (f j):ℤ) = _
  rw [levels,Int.toNat_of_nonneg (nonnegative j)]

theorem anchor_card (strict : StrictMono B.level) (nonnegative : ∀ j, 0 ≤ B.level j) :
    B.experiment.plan.layer.card =
      (History.layer (total rank (X:=X)) (fun j => (B.level j).toNat)).card := by
  rw [← B.anchor_image strict nonnegative,card_image_of_injective _ transpose_injective]

theorem anchor (strict : StrictMono B.level) (y : X → W r P)
    (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j) :
    0 < B.experiment.plan.layer.card ∧
      B.experiment.plan.layer.card ≤ History.largest r (fun u : X → P => ∑ x, rank (u x)) := by
  have nonnegative (j : Fin r) : 0 ≤ B.level j := by
    rw [← word j]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨card_pos.mpr ⟨y,(B.anchor_mem y).mpr word⟩,?_⟩
  rw [B.anchor_card strict nonnegative]
  exact History.layer_le _ _

#print axioms transpose_injective
#print axioms anchor_mem
#print axioms profile
#print axioms anchor_image
#print axioms anchor_card
#print axioms anchor
end
end Tickets.Deck.Space
