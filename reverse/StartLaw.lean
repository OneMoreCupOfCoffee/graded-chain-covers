import Schedule
import TagLaw
import Mathlib.Logic.Equiv.Fintype

/-!
Averaging schedules first recovers precisely the number of usable
starting words, multiplied by the single agreement mass. The positions
called zero may be any distinct slots, regardless of which other
positions are currently being inspected.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

def agree {J β A : Type} {p q : ℕ} (e : J ↪ Slot J p q) (h : J → β) (t : J → A)
    (σ : RowMap J β p q) (w : Slot J p q → A) : Prop :=
  (∀ j, σ (e j) = h j) ∧ (∀ j, w (e j) = t j)

def norm (J β A : Type) [Fintype J] [Fintype β] [Fintype A] : ℝ :=
  (1 / (Fintype.card (J ↪ β) : ℝ)) * tagMass J A

theorem norm_pos (J β A : Type) [Fintype J] [Fintype β] [Fintype A] [Nonempty A]
    (rows : Fintype.card J ≤ Fintype.card β) : 0 < norm J β A := by
  have inj : 0 < Fintype.card (J ↪ β) := by
    rw [Fintype.card_embedding_eq]
    exact Nat.descFactorial_pos.mpr rows
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr inj))
    (pow_pos (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)

variable {J β A Y : Type} [Fintype J] [Fintype β] [Fintype A] [Fintype Y] {p q : ℕ}

theorem mean_permute (π : Equiv.Perm A) (f g : A → ℝ) (same : ∀ a, f a = g (π a)) :
    mean f = mean g := by
  unfold mean
  rw [Fintype.sum_equiv π f g same]

theorem start_sum (f : A → Y → ℝ) :
    mean (fun a => ∑ y, f a y) = ∑ y, mean (fun a => f a y) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem start_tags [Nonempty A] (e : J ↪ Slot J p q) (t : J → A) :
    mean (fun w : Slot J p q → A => if (∀ j, w (e j) = t j) then (1:ℝ) else 0) =
      tagMass J A := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair e
    (fun j => Sum.inl j : J → Slot J p q) e.injective Sum.inl_injective
  trans mean (fun w : Slot J p q → A =>
    if (∀ j, w (.inl j) = t j) then (1:ℝ) else 0)
  · apply mean_permute (Equiv.arrowCongr π (Equiv.refl A))
    intro w
    change (if (∀ j, w (e j) = t j) then (1:ℝ) else 0) =
      if (∀ j, w (π.symm (.inl j)) = t j) then (1:ℝ) else 0
    simp only [← hπ,Equiv.symm_apply_apply]
  have mass := reveal_tags t (fun (_ : Fin p) (_ : A) => 1) (fun (_ : Fin q) (_ : A) => 1)
  simpa only [tailWeight,prod_const_one,mean_const,mul_one] using mass

theorem start_rows (e : J ↪ Slot J p q) (h : J → β)
    (rows : Fintype.card J + p + q ≤ Fintype.card β) :
    mean (fun σ : RowMap J β p q => if (∀ j, σ (e j) = h j) then (1:ℝ) else 0) =
      if Function.Injective h then 1 / (Fintype.card (J ↪ β) : ℝ) else 0 := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair e
    (fun j => Sum.inl j : J → Slot J p q) e.injective Sum.inl_injective
  trans mean (fun σ : RowMap J β p q =>
    if (∀ j, σ (.inl j) = h j) then (1:ℝ) else 0)
  · apply mean_permute (Equiv.embeddingCongr π (Equiv.refl β))
    intro σ
    change (if (∀ j, σ (e j) = h j) then (1:ℝ) else 0) =
      if (∀ j, σ (π.symm (.inl j)) = h j) then (1:ℝ) else 0
    simp only [← hπ,Equiv.symm_apply_apply]
  split
  next inj => exact schedule_probability p q ⟨h,inj⟩ rows
  next bad => exact schedule_conflict p q h bad (fun _ => 1)

variable [Nonempty A]

theorem agreement_mass (e : J ↪ Slot J p q) (h : J → β) (t : J → A)
    (rows : Fintype.card J + p + q ≤ Fintype.card β) :
    mean (fun σ => mean (fun w => if agree e h t σ w then (1 : ℝ) else 0)) =
      if Function.Injective h then norm J β A else 0 := by
  have tag (σ : RowMap J β p q) :
      mean (fun w => if agree e h t σ w then (1:ℝ) else 0) =
       tagMass J A * (if (∀ j, σ (e j) = h j) then 1 else 0) := by
    by_cases ok : ∀ j, σ (e j) = h j
    · simpa only [agree,ok,implies_true,true_and,ite_true,mul_one] using start_tags e t
    simp only [agree,ok,false_and,ite_false,mean_const,mul_zero]
  simp_rw [tag]
  rw [mean_scale,start_rows e h rows,norm,mul_comm]
  split <;> simp

theorem start_exact (e : J ↪ Slot J p q) (h : Y → J → β) (t : Y → J → A)
    (rows : Fintype.card J + p + q ≤ Fintype.card β) :
    mean (fun σ => mean (fun w => ∑ y, if agree e (h y) (t y) σ w then (1:ℝ) else 0)) =
      norm J β A * ((univ.filter fun y => Function.Injective (h y)).card : ℝ) := by
  simp_rw [start_sum,agreement_mass e _ _ rows]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem start_bound (e : J ↪ Slot J p q) (h : Y → J → β) (t : Y → J → A)
    (rows : Fintype.card J + p + q ≤ Fintype.card β) :
    mean (fun σ => mean (fun w => ∑ y, if agree e (h y) (t y) σ w then (1:ℝ) else 0)) ≤
      norm J β A * Fintype.card Y := by
  rw [start_exact e h t rows]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _))
    (norm_pos J β A (by omega)).le

#print axioms norm_pos
#print axioms mean_permute
#print axioms start_sum
#print axioms start_tags
#print axioms start_rows
#print axioms agreement_mass
#print axioms start_exact
#print axioms start_bound
end
end Reversal
