import RowSplit
import FreezePrice

/-! Restrict a bad event to the coordinates on which it depends.
Each projected word has exactly the full number of completions.
The other side of a two-part split is handled by exchanging the sides. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [PartialOrder P] [Fintype P]
  [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ} {a : ℝ}

namespace Cylinder

def restrict (s : X ≃ Y ⊕ Z) (y : X → W r P) (i : Y) := y (s.symm (.inl i))

def words (s : X ≃ Y ⊕ Z) (bad : (X → W r P) → Prop) : Finset (Y → W r P) :=
  (univ.filter bad).image (restrict s)

omit [Fintype Z] in
theorem contains (s : X ≃ Y ⊕ Z) (bad : (X → W r P) → Prop)
    {y : X → W r P} (hy : bad y) : restrict s y ∈ words s bad :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hy⟩)

theorem count (s : X ≃ Y ⊕ Z) (bad : (X → W r P) → Prop)
    (dep : ∀ y z : X → W r P, (∀ i, y (s.symm (.inl i)) = z (s.symm (.inl i))) →
      bad y → bad z) :
    (words s bad).card * (Fintype.card (W r P))^Fintype.card Z = (univ.filter bad).card := by
  let E : (X → W r P) ≃ (Y → W r P) × (Z → W r P) :=
    (Equiv.arrowCongr s (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have fst (y : X → W r P) : (E y).1 = restrict s y := rfl
  have eq : (univ.filter bad).image E = words s bad ×ˢ (univ : Finset (Z → W r P)) := by
    ext t
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨contains s bad (mem_filter.mp hy).2,mem_univ _⟩
    intro h
    obtain ⟨y,hy,eqy⟩ := mem_image.mp (mem_product.mp h).1
    have key : restrict s y = restrict s (E.symm t) := by
      rw [← fst (E.symm t),E.apply_symm_apply]
      exact eqy
    refine mem_image.mpr ⟨E.symm t,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply t⟩
    exact dep y _ (congrFun key) (mem_filter.mp hy).2
  have cards := congrArg Finset.card eq
  rw [card_image_of_injective _ E.injective,card_product,card_univ,Fintype.card_fun] at cards
  exact cards.symm

theorem fraction [Nonempty P] (s : X ≃ Y ⊕ Z) (bad : (X → W r P) → Prop)
    (dep : ∀ y z : X → W r P, (∀ i, y (s.symm (.inl i)) = z (s.symm (.inl i))) →
      bad y → bad z)
    (h : rare (univ.filter bad) a) : rare (words s bad) a := by
  let _ : Nonempty (W r P) :=
    ⟨⟨fun _ => Classical.arbitrary P,fun _ _ _ => le_rfl⟩⟩
  have sz := (Fintype.card_congr s).trans Fintype.card_sum
  unfold rare at *
  rw [← count s bad dep,Nat.cast_mul,Nat.cast_pow,sz,pow_add,← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)

#print axioms contains
#print axioms count
#print axioms fraction
end Cylinder

variable {β S H : Type} {rank : P → ℕ} {K : ℕ} {A : Deck rank r}

theorem split_rare [Nonempty P] (B : Space A X β S H K) (I : Finset β)
    (badL badR : (X → W r P) → Prop)
    (hL : ∀ y z, (∀ x ∈ B.rowSites I, y x = z x) → badL y → badL z)
    (hR : ∀ y z, (∀ x, x ∉ B.rowSites I → y x = z x) → badR y → badR z)
    (l : rare (univ.filter badL) a) (rgt : rare (univ.filter badR) a)
    (R : (X → W r P) → Prop) (fail : ∀ z, R z → badL z ∨ badR z) :
    ∃ (U : Finset (B.RowLeft I → W r P)) (V : Finset (B.RowRight I → W r P)),
      rare U a ∧ rare V a ∧ ∀ z, R z →
      (fun i => z ((B.rowSplit I).symm (.inl i))) ∈ U ∨
      (fun i => z ((B.rowSplit I).symm (.inr i))) ∈ V := by
  let s := B.rowSplit I
  let t := s.trans (Equiv.sumComm _ _)
  refine ⟨Cylinder.words s badL,Cylinder.words t badR,
    Cylinder.fraction s badL ?_ l,Cylinder.fraction t badR ?_ rgt,?_⟩
  · exact fun y z h => hL y z (fun x hx => h ⟨x,hx⟩)
  · exact fun y z h => hR y z (fun x hx => h ⟨x,hx⟩)
  intro z hz
  exact (fail _ hz).imp (Cylinder.contains s badL) (Cylinder.contains t badR)

#print axioms split_rare
end
end Tickets.Deck.Space
