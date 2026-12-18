import Atlas
import VisitedCells

/-! Canonical slots are the physical cut and its signed band index.
Every address gives a decomposition into current, moved and kept. -/
namespace Reversal.Walk
open Finset
open scoped Classical
noncomputable section

abbrev Place (J : Type) (K : ℕ) := J × ↥(bands K)

variable {J : Type} {K : ℕ}

def sameSide (c : Address J K) (i : Place J K) : Prop :=
  (i.2.val < (c i.1).val ↔ i.2.val < 0)

structure Layout (c : Address J K) where
  p : ℕ
  q : ℕ
  order : Slot J p q ≃ Place J K
  here : ∀ j, order (.inl j) = (j,c j)
  other : ∀ k, (order (.inr k)).2 ≠ c (order (.inr k)).1
  moved : ∀ k, ¬sameSide c (order (.inr (.inl k)))
  idle : ∀ k, sameSide c (order (.inr (.inr k)))

namespace Layout
variable (c : Address J K)

abbrev Rest := {i : Place J K // i.2 ≠ c i.1}

def split : J ⊕ Rest c ≃ Place J K where
  toFun := Sum.elim (fun j => (j,c j)) Subtype.val
  invFun := fun i => if h : i.2 = c i.1 then .inl i.1 else .inr ⟨i,h⟩
  left_inv := by
    rintro (j|⟨i,h⟩) <;> simp_all [Sum.elim_inl,Sum.elim_inr]
  right_inv := by
    rintro ⟨j,b⟩
    by_cases h : b = c j <;> simp [h,Sum.elim_inl,Sum.elim_inr]

def arrange [Fintype J] : Layout c := by
  let U := {x : Rest c // ¬sameSide c x.val}
  let V := {x : Rest c // ¬¬sameSide c x.val}
  let u := (Fintype.equivFin U).symm
  let v := (Fintype.equivFin V).symm
  let both := (Equiv.sumCongr u v).trans (Equiv.sumCompl (fun i : Rest c => ¬sameSide c i.val))
  let e := (Equiv.sumCongr (Equiv.refl J) both).trans (split c)
  exact ⟨_,_,e,fun _ => rfl,fun k => (both k).property,
    fun k => (u k).property,fun k => not_not.mp (v k).property⟩

variable {c} (b : Layout c)

theorem slots [Fintype J] : Fintype.card (Place J K) = Fintype.card J * (2*K) := by
  rw [Fintype.card_prod,Fintype.card_coe,bands_card]

theorem moved_iff (i : Place J K) (ne : i.2 ≠ c i.1) :
    ¬sameSide c i ↔ i.2.val ∈ traversed K (c i.1).val := by
  have h : i.2.val ≠ (c i.1).val := fun h => ne (Subtype.ext h)
  rw [traversed,mem_filter,and_iff_right i.2.property]
  unfold sameSide
  omega

theorem traverses (k : Fin b.p) :
    (b.order (.inr (.inl k))).2.val ∈ traversed K (c (b.order (.inr (.inl k))).1).val :=
  (moved_iff _ (b.other _)).mp (b.moved k)

#print axioms split
#print axioms arrange
#print axioms slots
#print axioms traverses
end Layout
end
end Reversal.Walk
