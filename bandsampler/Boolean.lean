import Partition
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Uniform inclusion kernels in both directions between Boolean levels.
Repeated levels are permitted. They allow a finite band to be padded
by copies of its peak when constructing an infinite family of kernels. -/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V]

private theorem regular (R : U → V → Prop) [DecidableRel' : ∀ x y, Decidable (R x y)]
    (a b : ℕ) (ha : 0 < a) (hv : 0 < Fintype.card V)
    (row : ∀ x, (univ.filter (R x)).card = a)
    (col : ∀ y, (univ.filter (fun x => R x y)).card = b) :
    ∃ K : Kernel U V, ∀ x y, 0 < K.k x y → R x y := by
  let w (x : U) (y : V) : ℝ := if R x y then 1/(a:ℝ) else 0
  have unit (x : U) : ∑ y, w x y = 1 := by
    simp only [w,← sum_filter,sum_const,row,nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr ha.ne')
  have uniform (y : V) : ∑ x, w x y = (b:ℝ) * (1/(a:ℝ)) := by
    simp only [w,← sum_filter,sum_const,col,nsmul_eq_mul]
  have mass : ((Fintype.card U:ℝ)) =
      (Fintype.card V:ℝ) * ((b:ℝ) * (1/(a:ℝ))) := by
    have eq : (∑ x, ∑ y, w x y) = ∑ y, ∑ x, w x y := sum_comm
    simpa only [unit,uniform,sum_const,card_univ,nsmul_eq_mul,mul_one] using eq
  have target (y : V) : ∑ x, w x y = (Fintype.card U:ℝ)/Fintype.card V := by
    rw [uniform,mass,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hv.ne')]
  have nn (x y) : 0 ≤ w x y := by
    unfold w
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact le_rfl
  refine ⟨⟨w,nn,unit,target⟩,fun x y h => ?_⟩
  by_contra no
  change 0 < w x y at h
  simp [w,no] at h

variable {X : Type}
abbrev Level (U : Finset X) (i : ℕ) := ↥(U.powersetCard i)

theorem level_card (U : Finset X) (i : ℕ) :
    Fintype.card (Level U i) = U.card.choose i := by
  rw [Fintype.card_coe,card_powersetCard]

theorem level_live (U : Finset X) (i : ℕ) (hi : i ≤ U.card) :
    Nonempty (Level U i) := by
  apply Fintype.card_pos_iff.mp
  rw [level_card]
  exact Nat.choose_pos hi

variable [DecidableEq X] (U : Finset X) {i j : ℕ}

private theorem card_on {A : Type} (t : Finset A) (p : A → Prop) [DecidablePred p] :
    (univ.filter fun a : ↥t => p a.val).card = (t.filter p).card := by
  rw [card_filter,card_filter]
  exact sum_attach t (fun a => if p a then (1:ℕ) else 0)

private theorem below (x : Level U j) (i : ℕ) :
    (univ.filter fun y : Level U i => y.val ⊆ x.val).card = j.choose i := by
  obtain ⟨hx,hj⟩ := mem_powersetCard.mp x.property
  have eq : (U.powersetCard i).filter (fun y => y ⊆ x.val) = x.val.powersetCard i := by
    ext y
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hx,h.2⟩,h.1⟩⟩
  rw [card_on (U.powersetCard i) (fun y => y ⊆ x.val),eq,card_powersetCard,hj]

private theorem above (x : Level U i) (le : i ≤ j) :
    (univ.filter fun y : Level U j => x.val ⊆ y.val).card =
      (U.card-i).choose (j-i) := by
  obtain ⟨hx,hi⟩ := mem_powersetCard.mp x.property
  rw [card_on (U.powersetCard j) (fun y => x.val ⊆ y),
    card_filter_powersetCard_subset _ _ _ hx (hi.trans_le le),hi]

theorem lower (le : i ≤ j) (hj : j ≤ U.card) :
    ∃ K : Kernel (Level U j) (Level U i), ∀ x y, 0 < K.k x y → y.val ⊆ x.val := by
  apply regular (fun (x : Level U j) (y : Level U i) => y.val ⊆ x.val)
    (j.choose i) ((U.card-i).choose (j-i))
    (Nat.choose_pos le)
  · rw [level_card]
    exact Nat.choose_pos (le.trans hj)
  · exact fun x => below U x i
  exact fun y => above U y le

theorem upper (le : i ≤ j) (hj : j ≤ U.card) :
    ∃ K : Kernel (Level U i) (Level U j), ∀ x y, 0 < K.k x y → x.val ⊆ y.val := by
  apply regular (fun (x : Level U i) (y : Level U j) => x.val ⊆ y.val)
    ((U.card-i).choose (j-i)) (j.choose i)
    (Nat.choose_pos (Nat.sub_le_sub_right hj i))
  · rw [level_card]
    exact Nat.choose_pos hj
  · exact fun x => above U x le
  exact fun y => below U y i

#print axioms level_card
#print axioms level_live
#print axioms lower
#print axioms upper
end
end BandSampler
