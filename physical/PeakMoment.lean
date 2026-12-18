import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite centered sums over all words. The bound is deliberately
unnormalized, so it applies even to sums on an empty site set. -/
namespace PeakMoment
open Finset
open scoped Classical
noncomputable section
variable {A X J : Type} [Fintype A] [Fintype X] [Fintype J]

theorem cross_zero (f : A → ℝ) (hf : ∑ a, f a = 0) {i k : X} (ne : k ≠ i) :
    (∑ y : X → A, f (y i) * f (y k)) = 0 := by
  let g (l x : X) (a : A) := if x = l then f a else 1
  have single (l : X) (y : X → A) : (∏ x, g l x (y x)) = f (y l) := by
    simp [g]
  calc
    _ = ∏ x : X, ∑ a, g i x a * g k x a := by
      rw [Fintype.prod_sum (fun x a => g i x a * g k x a)]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib,single,single]
    _ = 0 := prod_eq_zero (mem_univ i) (by simp [g,ne.symm,hf])

theorem second_bound (X : Type) [Fintype X] (f : A → ℝ) (hf : ∑ a, f a = 0) :
    (∑ y : X → A, (∑ x, f (y x))^2) ≤
      (Fintype.card X:ℝ) * (Fintype.card (X → A):ℝ) * ∑ a, (f a)^2 := by
  conv_lhs => simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  have one (i : X) : (∑ y : X → A, ∑ k, f (y k) * f (y i)) ≤
      (Fintype.card (X → A):ℝ) * ∑ a, (f a) * f a := by
    rw [sum_comm,sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => cross_zero f hf ne.symm)]
    have each (y : X → A) : f (y i) * f (y i) ≤ ∑ a, (f a) * f a :=
      single_le_sum (f := fun a => f a * f a) (fun _ _ => mul_self_nonneg _) (mem_univ _)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun y _ => each y)
  have h := sum_le_sum (s := univ) (fun i _ => one i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_assoc]
  simpa only [sq] using h

def cost (f : J → A → ℝ) (y : X → A) : ℝ := ∑ j, (∑ x, f j (y x))^2

def scale (f : J → A → ℝ) : ℝ := Real.sqrt (2*(1+∑ j, ∑ a, f j a ^ 2))

theorem scale_pos (f : J → A → ℝ) : 0 < scale f := by
  unfold scale
  positivity

theorem near_mass (X : Type) [Fintype X] (hx : 0 < Fintype.card X)
    (f : J → A → ℝ) (hf : ∀ j, ∑ a, f j a = 0) :
    ∃ G : Finset (X → A), (Fintype.card (X → A):ℝ) ≤ 2*(G.card:ℝ) ∧
      ∀ y ∈ G, ∀ j, |∑ x, f j (y x)| ≤ scale f * Real.sqrt (Fintype.card X) := by
  let D := scale f * Real.sqrt (Fintype.card X)
  have hD : 0 < D := mul_pos (scale_pos f) (by positivity)
  let G := univ.filter (fun y : X → A => cost f y ≤ D^2)
  let T := univ.filter (fun y : X → A => ¬ cost f y ≤ D^2)
  refine ⟨G,?_,?_⟩
  · have low : (T.card:ℝ) * D^2 ≤ ∑ y : X → A, cost f y := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (s:=T) fun y hy => (not_le.mp (mem_filter.mp hy).2).le).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _)
    have high : (∑ y : X → A, cost f y) ≤
        (Fintype.card X:ℝ) * (Fintype.card (X → A):ℝ) * ∑ j, ∑ a, f j a ^ 2 := by
      unfold cost
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun j _ => second_bound X (f j) (hf j)
    have d : D^2 = 2 * (1+∑ j, ∑ a, f j a ^ 2) * (Fintype.card X:ℝ) := by
      unfold D scale
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have p : (G.card:ℝ)+T.card = Fintype.card (X → A) := by
      norm_cast
      exact (card_filter_add_card_filter_not _).trans (card_univ)
    have small : 2*(T.card:ℝ) ≤ Fintype.card (X → A) := by
      apply (mul_le_mul_iff_left₀ (pow_pos hD 2)).mp
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (low.trans high) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [d]
      nlinarith only [show 0 ≤ (Fintype.card X:ℝ) * (Fintype.card (X → A):ℝ) by positivity]
    linarith only [small,p]
  intro y hy j
  have h : (∑ x, f j (y x))^2 ≤ cost f y :=
    single_le_sum (f:=fun k => (∑ x, f k (y x))^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have h2 : |∑ x, f j (y x)|^2 ≤ D^2 := by
    rw [sq_abs]
    exact h.trans (mem_filter.mp hy).2
  exact le_of_sq_le_sq h2 hD.le

#print axioms cross_zero
#print axioms second_bound
#print axioms scale_pos
#print axioms near_mass
end
end PeakMoment
