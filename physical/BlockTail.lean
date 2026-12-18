import BlockMean

/-! One exponential estimate suffices for a uniform coordinate cap
and the fourth moment needed by the empirical covariance bound. -/
namespace BlockMean
open Finset Reversal
open scoped Classical
noncomputable section
variable {X A : Type} [Fintype X] [Fintype A] [Nonempty A]

theorem abs_delta (a x : A) : |delta a x| ≤ 1 := by
  have pos : 1 ≤ (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have nn : 0 ≤ 1/(Fintype.card A:ℝ) := by positivity
  have le := one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) pos
  rw [abs_le,delta]
  split <;> constructor <;> linarith

private theorem one (a : A) (t : ℝ) (ht : |t| ≤ 1) :
    mean (fun x => Real.exp (t*delta a x)) ≤ Real.exp (t^2) := by
  have h (x : A) : Real.exp (t*delta a x) ≤ Real.exp (t^2) + t*delta a x := by
    have le : |t*delta a x| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_delta a x)
    have ub := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (le.trans ht))
    have sq : (t*delta a x)^2 ≤ t^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2
    linarith [Real.add_one_le_exp (t^2)]
  simpa only [add,mean_const,mean_scale,centered,mul_zero,add_zero] using mean_le h

theorem moment_exp (s : Finset X) (hs : 0 < s.card) (a : A) (z : ℝ) (hz : |z| = 1) :
    mean (fun y : X → A => Real.exp (z * score s a y)) ≤ Real.exp 1 := by
  let t := z / Real.sqrt (s.card:ℝ)
  have pos : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs
  have ht : |t| ≤ 1 := by
    have le : 1 ≤ Real.sqrt (s.card:ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ s.card by exact_mod_cast hs)
    rw [show t = _ from rfl,abs_div,hz,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ le (Real.sqrt_nonneg _)
  let g (i : X) (x : A) := if i ∈ s then Real.exp (t*delta a x) else 1
  have eq (y : X → A) :
      Real.exp (z * score s a y) = ∏ i, g i (y i) := by
    simp only [g,← prod_filter,filter_mem_eq_inter,univ_inter,← Real.exp_sum,← mul_sum]
    unfold t score
    rw [div_mul_eq_mul_div, mul_div_assoc]
  have ub (i : X) : mean (g i) ≤ if i ∈ s then Real.exp (t^2) else 1 := by
    by_cases h : i ∈ s
    · simp only [g,h,ite_true]
      exact one a t ht
    simp only [g,h,ite_false,mean_const,le_refl]
  simp only [eq,mean_product g]
  refine le_trans (prod_le_prod₀ (fun i _ => mean_nn fun x => ?_) (fun i _ => ub i)) ?_
  · unfold g; split <;> positivity
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,← Real.exp_nat_mul]
  have zz : z^2 = 1 := by rw [← sq_abs,hz,one_pow]
  unfold t
  rw [div_pow,zz,Real.sq_sqrt pos.le,mul_one_div,div_self pos.ne']

theorem exp_abs (s : Finset X) (hs : 0 < s.card) (a : A) :
    mean (fun y => Real.exp |score s a y|) ≤ 2 * Real.exp 1 := by
  have h := moment_exp s hs a 1 (by norm_num)
  have k := moment_exp s hs a (-1) (by norm_num)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h k)
  rw [← add]
  apply mean_le
  intro y
  rcases le_total 0 (score s a y) with p | p
  · rw [abs_of_nonneg p,one_mul]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos p,neg_one_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem fourth (s : Finset X) (hs : 0 < s.card) (a : A) :
    mean (fun y : X → A => (score s a y)^4) ≤ 48 * Real.exp 1 := by
  have h (y : X → A) : score s a y ^ 4 ≤ 24 * Real.exp |score s a y| := by
    have v := Real.pow_div_factorial_le_exp _ (abs_nonneg (score s a y)) 4
    rw [show (4:ℕ).factorial = 24 by decide,show |score s a y| ^ 4 = (score s a y)^4 by rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,pow_mul]] at v
    norm_num at v
    linarith
  apply le_trans (mean_le h)
  rw [mean_scale]
  linarith [exp_abs s hs a]

theorem cap_tail (s : Finset X) (hs : 0 < s.card) (a : A) (L : ℝ) :
    prob (fun y : X → A => L < |score s a y|) ≤ 2 * Real.exp 1 / Real.exp L := by
  rw [le_div_iff₀ (Real.exp_pos _),prob,div_mul_eq_mul_div]
  apply le_trans _ (exp_abs s hs a)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.filter fun y : X → A => L < |score s a y|)) (fun _ _ _ => (Real.exp_pos _).le))
  exact sum_le_sum fun y hy => Real.exp_le_exp.mpr (mem_filter.mp hy).2.le

#print axioms abs_delta
#print axioms moment_exp
#print axioms exp_abs
#print axioms fourth
#print axioms cap_tail
end
end BlockMean
