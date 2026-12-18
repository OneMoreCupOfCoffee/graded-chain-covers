import DeckPlan

/-!
A word determines one request whenever its rank differences lie in the
box and distinct cuts decode to distinct rows. Signed Euclidean division
places negative differences in the correct band, including the slot
immediately below zero.
-/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Reversal.Walk
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  [Fintype X] [Nonempty β] [Nonempty S] [AddCommGroup H]
  (B : Space A X β S H K) (y : X → W r P)

def decoded (j : Fin r) : β × (Fin A.D × S) :=
  B.unpack j (B.experiment.plan.scoreOf y j).2

def distinctRows : Prop := Function.Injective (fun j => (B.decoded y j).1)

def difference (j : Fin r) : ℤ := (B.experiment.plan.scoreOf y j).1 - B.level j

def coordinate (j : Fin r) : ℤ := B.difference y j / ((B.span:ℤ) + 1)

def offset (j : Fin r) : ℕ := (B.difference y j % ((B.span:ℤ) + 1)).toNat

def inBox : Prop :=
  ∀ j, -(K:ℤ) * ((B.span:ℤ) + 1) ≤ B.difference y j ∧
    B.difference y j < (K:ℤ) * ((B.span:ℤ) + 1)

theorem inBox_iff :
    B.inBox y ↔ ∀ j, B.coordinate y j ∈ bands K := by
  have pos : 0 < (B.span:ℤ) + 1 := by omega
  simp only [inBox,coordinate,bands,mem_Ico,
    Int.le_ediv_iff_mul_le pos,Int.ediv_lt_iff_lt_mul pos]

theorem offset_le (j : Fin r) : B.offset y j ≤ B.span := by
  have pos : 0 < (B.span:ℤ) + 1 := by omega
  have lt := Int.emod_lt_of_pos (B.difference y j) pos
  unfold offset
  omega

theorem split_rank (j : Fin r) :
    (B.experiment.plan.scoreOf y j).1 =
      B.level j + ((B.span:ℤ)+1) * B.coordinate y j + B.offset y j := by
  have pos : 0 < (B.span:ℤ) + 1 := by omega
  rw [coordinate,offset,Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
  have split := Int.emod_add_mul_ediv (B.difference y j) ((B.span:ℤ) + 1)
  unfold difference at split ⊢
  omega

theorem split_hash (onto : ∀ j, Function.Surjective (B.encode j)) (j : Fin r) :
    (B.experiment.plan.scoreOf y j).2 = B.encode j (B.decoded y j) := by
  obtain ⟨⟨b,t⟩,e⟩ := onto j (B.experiment.plan.scoreOf y j).2
  rw [decoded,B.unpack_encode j _ b t e.symm]
  exact e.symm

def request (box : B.inBox y) (inj : B.distinctRows y) :
    Request X (W r P) (Fin r) β (Fin A.D) S K :=
  Request.make y (fun j => ⟨B.coordinate y j,(B.inBox_iff y).mp box j⟩) (B.offset y)
    ⟨fun j => (B.decoded y j).1,inj⟩ (fun j => (B.decoded y j).2)

theorem target (box : B.inBox y) (inj : B.distinctRows y) :
    (B.request y box inj).target = y := rfl

theorem pricing (box : B.inBox y) (inj : B.distinctRows y)
    (onto : ∀ j, Function.Surjective (B.encode j)) :
    (B.request y box inj).priced B.experiment B.span B.level :=
  fun j => Prod.ext (B.split_rank y j) (B.split_hash y onto j)

#print axioms inBox_iff
#print axioms offset_le
#print axioms split_rank
#print axioms split_hash
#print axioms target
#print axioms pricing
end
end Tickets.Deck.Space
