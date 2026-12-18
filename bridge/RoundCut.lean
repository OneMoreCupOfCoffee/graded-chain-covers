import TwoLayerGap
import Threshold

/-!
A common threshold rounds the two opposite weights with no loss.
Consecutive levels partition the score interval into strips. The
largest cut count is at least the width-weighted average of the counts.
Ties belong to the first side only, even when the two finsets overlap.
-/
namespace TwoLayerGap
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

private def cutCount (A B : Finset X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ((A.filter (fun x => t ≤ f x)).card : ℝ) +
  ((B.filter (fun x => f x < t)).card : ℝ)

private theorem cut_levels (A B : Finset X) (S : Finset ℝ) (f : X → ℝ) (u : ℝ)
    (zero : 0 ∈ S) (top : u ∈ S) (high : ∀ y ∈ S, y ≤ u)
    (mem : ∀ x ∈ A ∪ B, f x ∈ S) (low : ∀ x, 0 ≤ f x) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ u ∧
      (∑ x ∈ A, f x) + (∑ x ∈ B, (u - f x)) ≤ u * cutCount A B f t := by
  induction S using Finset.strongInductionOn generalizing f u
  rename_i S ih
  have le (x) (hx : x ∈ A ∪ B) := high (f x) (mem x hx)
  rcases (high 0 zero).eq_or_lt with eq | pos
  · subst u
    refine ⟨0,le_rfl,le_rfl,?_⟩
    rw [zero_mul]
    exact add_nonpos (sum_nonpos fun x hx => le x (mem_union_left B hx))
      (sum_nonpos fun x _ => sub_nonpos.mpr (low x))
  have bot : 0 ∈ S.erase u := mem_erase.mpr ⟨pos.ne,zero⟩
  let v := (S.erase u).max' ⟨0,bot⟩
  have vm : v ∈ S.erase u := max'_mem _ _
  have vu : v < u := lt_of_le_of_ne (high v (mem_of_mem_erase vm)) (mem_erase.mp vm).1
  have vmax (y) (hy : y ∈ S.erase u) : y ≤ v := le_max' _ y hy
  have below (x) (hx : x ∈ A ∪ B) (hne : f x ≠ u) : f x ≤ v :=
    vmax _ (mem_erase.mpr ⟨hne,mem x hx⟩)
  let g := fun x => min (f x) v
  have inside (x) (hx : x ∈ A ∪ B) : g x ∈ S.erase u := by
    by_cases h : f x = u
    · simpa only [g,h,min_eq_right vu.le] using vm
    · unfold g
      rw [min_eq_left (below x hx h)]
      exact mem_erase.mpr ⟨h,mem x hx⟩
  obtain ⟨t,t0,tv,small⟩ := ih _ (erase_ssubset top) g v bot vm vmax inside
    (fun x => le_min (low x) (vmax _ bot))
  have equal : cutCount A B g t = cutCount A B f t := by
    simp only [cutCount,g,le_min_iff,tv,and_true,min_lt_iff,not_lt.mpr tv,or_false]
  rw [equal] at small
  have left : (∑ x ∈ A, f x) = (∑ x ∈ A, g x) +
      (u-v) * ((A.filter (fun x => u ≤ f x)).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have ha := mem_union_left B hx
    by_cases h : u ≤ f x
    · rw [ite_eq_left h]
      unfold g
      rw [le_antisymm (le x ha) h,min_eq_right vu.le,add_sub_cancel]
    · rw [ite_eq_right h,add_zero]
      exact (min_eq_left (below x ha (not_le.mp h).ne)).symm
  have right : (∑ x ∈ B, (u - f x)) = (∑ x ∈ B, (v - g x)) +
      (u-v) * ((B.filter (fun x => f x < u)).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hb := mem_union_right A hx
    by_cases h : f x < u
    · rw [ite_eq_left h]
      unfold g
      rw [min_eq_left (below x hb h.ne)]
      ring
    · rw [ite_eq_right h]
      unfold g
      rw [le_antisymm (le x hb) (le_of_not_gt h),min_eq_right vu.le]
      ring
  have bound : (∑ x ∈ A, f x) + (∑ x ∈ B, (u - f x)) ≤
      v * cutCount A B f t + (u-v) * cutCount A B f u := by
    rw [left,right,add_add_add_comm,← mul_add]
    exact add_le_add_left small _
  rcases le_total (cutCount A B f u) (cutCount A B f t) with h | h
  · refine ⟨t,t0,tv.trans vu.le,bound.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr vu.le)]
  · refine ⟨u,pos.le,le_rfl,bound.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h (vmax _ bot)]

theorem round_cut_bounded (A B : Finset X) (H : X → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ x ∈ A, clip (H x)) + (∑ x ∈ B, clip (-H x)) ≤
      2 * (((A.filter (fun x => t ≤ clip (H x))).card : ℝ) +
           ((B.filter (fun x => clip (H x) < t)).card : ℝ)) := by
  let f := fun x => clip (H x)
  let S := insert (0 : ℝ) (insert 2 ((A ∪ B).image f))
  have high (y : ℝ) (hy : y ∈ S) : y ≤ 2 := by
    simp only [S,mem_insert,mem_image] at hy
    rcases hy with rfl|rfl|⟨x,_,rfl⟩
    · norm_num
    · exact le_rfl
    · exact cap _
  have mem (x) (hx : x ∈ A ∪ B) : f x ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hx))
  obtain ⟨t,ht,h2,cut⟩ := cut_levels A B S f 2 (by simp [S]) (by simp [S])
    high mem (fun _ => nonneg _)
  refine ⟨t,ht,h2,le_trans (add_le_add le_rfl ?_) cut⟩
  refine sum_le_sum fun x _ => ?_
  exact le_sub_iff_add_le.mpr (pair _ _ (by simp))

theorem round_cut (A B : Finset X) (H : X → ℝ) :
    ∃ t : ℝ, (∑ x ∈ A, clip (H x)) + (∑ x ∈ B, clip (-H x)) ≤
      2 * (((A.filter (fun x => t ≤ clip (H x))).card : ℝ) +
           ((B.filter (fun x => clip (H x) < t)).card : ℝ)) := by
  obtain ⟨t,_,_,h⟩ := round_cut_bounded A B H
  exact ⟨t,h⟩

#print axioms round_cut_bounded
#print axioms round_cut
end
end TwoLayerGap
