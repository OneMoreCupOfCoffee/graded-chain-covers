import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Finite rank data determine an overlap. The argument uses the
specified duality and the expansion of each mean displacement in the
rank functions.
There are no stochastic assumptions in the identities below.
-/
namespace Flux
open Finset

universe u v w
variable {A : Type u} {J : Type v} {B : Type w}
variable [Fintype A] [Fintype J]

/-- Aggregate displacement from cut totals and individual means. -/
noncomputable def D (d : J → A → ℝ) (p : J → ℝ) (a : A) : ℝ :=
  ∑ j, p j * d j a

theorem dot_D (v : A → ℝ) (d : J → A → ℝ) (q : J → ℝ) :
    (∑ a, v a * D d q a) = ∑ j, q j * (∑ a, v a * d j a) := by
  simp only [D, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (z : A → J → ℝ) (d : J → A → ℝ) (c : J → J → ℝ)
    (span : ∀ j a, d j a = ∑ l, c j l * z a l)

include span in
/-- Equal rank totals imply equal overlap with every aggregate mean. -/
theorem same_overlap (v w : A → ℝ) (q : J → ℝ)
    (same : ∀ k, (∑ a, v a * z a k) = ∑ a, w a * z a k) :
    (∑ a, v a * D d q a) = ∑ a, w a * D d q a := by
  rw [dot_D, dot_D]
  refine sum_congr rfl (fun j _ => congrArg (q j * ·) ?_)
  have hj : d j = D (fun l a => z a l) (c j) := funext (span j)
  rw [hj, dot_D, dot_D]
  simp only [same]

variable [DecidableEq J]
variable (dual : ∀ j k, (∑ a, d j a * z a k) = if j = k then -1 else 0)

include dual in
theorem ranks_D (p : J → ℝ) (k : J) : (∑ a, D d p a * z a k) = -p k := by
  calc
    _ = ∑ a, z a k * D d p a := sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ j, p j * (∑ a, z a k * d j a) := dot_D (fun a => z a k) d p
    _ = ∑ j, p j * (if j = k then -1 else 0) := by
      refine sum_congr rfl (fun j _ => congrArg (p j * ·) ?_)
      rw [← dual j k]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = -p k := by simp

include span dual

theorem overlap (p q : J → ℝ) (v : A → ℝ)
    (ranks : ∀ k, (∑ a, v a * z a k) = -p k) :
    (∑ a, v a * D d q a) = ∑ a, D d p a * D d q a :=
  same_overlap z d c span v (D d p) q
    (fun k => (ranks k).trans (ranks_D z d dual p k).symm)

variable [Fintype B]

/-- The row displacements need only meet the rank constraints in total.
The scale m is arbitrary. For a uniform average use a positive row count. -/
theorem row_overlap (p q : J → ℝ) (v : B → A → ℝ) (m : ℝ)
    (ranks : ∀ k, (∑ a, (∑ b, v b a) * z a k) = -p k) :
    (∑ b, ∑ a, v b a * (D d q a / m)) = (∑ a, D d p a * D d q a) / m := by
  rw [sum_comm, ← overlap z d c span dual p q (fun a => ∑ b, v b a) ranks]
  simp only [div_eq_mul_inv, sum_mul, mul_assoc]

/-- Only the second displacement on rows contributing a nonzero first
displacement affects the overlap. The agreement of these means with the
model on usable rows is a hypothesis. -/
theorem usable_overlap (p q : J → ℝ) (v w : B → A → ℝ) (m : ℝ)
    (ranks : ∀ k, (∑ a, (∑ b, v b a) * z a k) = -p k)
    (usable : ∀ b a, v b a ≠ 0 → w b a = D d q a / m) :
    (∑ b, ∑ a, v b a * w b a) = (∑ a, D d p a * D d q a) / m := by
  rw [← row_overlap z d c span dual p q v m ranks]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases h : v b a = 0
  · rw [h, zero_mul, zero_mul]
  · rw [usable b a h]

/-- When m counts all rows, subtracting the product of the two modeled
row means gives total zero. Here w may differ from the modeled second
mean away from the support of v. -/
theorem centered_overlap [Nonempty B] (p q : J → ℝ) (v w : B → A → ℝ)
    (ranks : ∀ k, (∑ a, (∑ b, v b a) * z a k) = -p k)
    (usable : ∀ b a, v b a ≠ 0 → w b a = D d q a / (Fintype.card B : ℝ)) :
    (∑ b, ∑ a, (v b a * w b a -
      (D d p a / (Fintype.card B : ℝ)) * (D d q a / (Fintype.card B : ℝ)))) = 0 := by
  let m : ℝ := Fintype.card B
  let u (_ : B) (a : A) := D d p a / m
  have hm : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hu (a : A) : (∑ b, u b a) = D d p a := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hm
  have hr (k : J) : (∑ a, (∑ b, u b a) * z a k) = -p k := by
    simp only [hu]
    exact ranks_D z d dual p k
  simp only [sum_sub_distrib]
  exact sub_eq_zero.mpr ((usable_overlap z d c span dual p q v w m ranks usable).trans
    (row_overlap z d c span dual p q u m hr).symm)

#print axioms dot_D
#print axioms same_overlap
#print axioms ranks_D
#print axioms overlap
#print axioms row_overlap
#print axioms usable_overlap
#print axioms centered_overlap

end Flux
