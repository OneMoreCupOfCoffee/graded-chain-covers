import BlockMean
import RevGram

/-! Exact covariance of the standardized counts in a block, and a
Chebyshev bound on empirical second moments over disjoint blocks. -/
namespace BlockMean
open Finset Reversal
open scoped Classical
noncomputable section

variable {X A β : Type} [Fintype X] [Fintype A]

theorem letter_cov (a b : A) :
    mean (fun u => delta a u * delta b u) = gammaEntry (1/(Fintype.card A:ℝ)) a b := by
  have eq (u : A) : delta a u * delta b u =
      (if u = a then delta b u else 0) - (1/(Fintype.card A:ℝ)) * delta b u := by
    rw [delta,sub_mul,ite_mul,one_mul,zero_mul]
  simp_rw [eq]
  rw [sub (fun u => if u = a then delta b u else 0)
    (fun u => (1/(Fintype.card A:ℝ)) * delta b u),mean_scale,centered,mul_zero,sub_zero]
  rw [mean,sum_ite_eq',ite_eq_left (mem_univ _),delta,gammaEntry]
  split <;> ring

theorem cross_sum (I : Finset β) (f g : β → A → ℝ)
    (orth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → mean (fun y => f i y * g j y) = 0) :
    mean (fun y => (∑ i ∈ I, f i y) * (∑ j ∈ I, g j y)) =
      ∑ i ∈ I, mean (fun y => f i y * g i y) := by
  simp only [sum_mul_sum]
  rw [sums I (fun i y => ∑ j ∈ I, f i y * g j y)]
  refine sum_congr rfl fun i hi => ?_
  rw [sums I (fun j y => f i y * g j y)]
  exact sum_eq_single_of_mem i hi (fun j hj ne => orth i hi j hj ne.symm)

theorem covariance [Nonempty A] (s : Finset X) (hs : 0 < s.card) (a b : A) :
    mean (fun y : X → A => score s a y * score s b y) =
      gammaEntry (1/(Fintype.card A:ℝ)) a b := by
  have single (i : X) : mean (fun y : X → A => delta a (y i) * delta b (y i)) =
      gammaEntry (1/(Fintype.card A:ℝ)) a b :=
    (at_site i (fun u => delta a u * delta b u)).trans (letter_cov a b)
  have zero (i : X) (_hi : i ∈ s) (j : X) (_hj : j ∈ s) (ne : i ≠ j) :
      mean (fun y : X → A => delta a (y i) * delta b (y j)) = 0 := by
    rw [independent_sites ne (delta a) (delta b),centered,zero_mul]
  simp only [score,div_mul_div_comm,← sq (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div (fun y : X → A => (∑ i ∈ s, delta a (y i)) * (∑ j ∈ s, delta b (y j))) _,
    cross_sum s (fun i (y : X → A) => delta a (y i)) (fun j y => delta b (y j)) zero]
  simp only [single,sum_const,nsmul_eq_mul]
  rw [mul_comm,mul_div_cancel_right₀ _ (Nat.cast_pos (α:=ℝ) |>.mpr hs).ne']

theorem prob_abs_sq (f : A → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    prob (fun y => ξ < |f y|) ≤ mean (fun y => (f y)^2) / ξ^2 := by
  let S := univ.filter (fun y => ξ < |f y|)
  have low : (S.card:ℝ)*ξ^2 ≤ ∑ y, (f y)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s:=S) ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _))
    intro y hy
    rw [← sq_abs (f y)]
    exact pow_le_pow_left₀ hξ.le (mem_filter.mp hy).2.le 2
  rw [le_div_iff₀ (by positivity),prob,div_mul_eq_mul_div,mean]
  exact div_le_div_of_nonneg_right low (Nat.cast_nonneg _)

omit [Fintype X] in
theorem score_depends (s : Finset X) (a : A) : Depends s (score s a) := by
  intro y z h
  unfold score
  exact congrArg (· / Real.sqrt (s.card:ℝ)) (sum_congr rfl fun i hi => congrArg _ (h i hi))

theorem variance_le [Nonempty A] (f : A → ℝ) :
    mean (fun y => (f y - mean f)^2) ≤ mean (fun y => (f y)^2) := by
  have e (y) : (f y - mean f)^2 = (f y)^2 - (2*mean f)*f y + mean f^2 := by ring
  simp_rw [e]
  rw [add (fun y => (f y)^2 - (2*mean f)*f y) (fun _ => mean f^2),
    sub (fun y => (f y)^2) (fun y => (2*mean f)*f y),mean_const,mean_scale]
  nlinarith only [sq_nonneg (mean f)]


theorem block_tail [Nonempty A]
    (I : Finset β) (hi : 0 < I.card) (row : β → Finset X)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (row i) (row j))
    (f : β → (X → A) → ℝ) (dep : ∀ i ∈ I, Depends (row i) (f i))
    (μ C : ℝ) (avg : ∀ i ∈ I, mean (f i) = μ)
    (budget : ∀ i ∈ I, mean (fun y => (f i y)^2) ≤ C) {ξ : ℝ} (hξ : 0 < ξ) :
    prob (fun y => ξ < |(∑ i ∈ I, f i y)/(I.card:ℝ) - μ|) ≤ C / ((I.card:ℝ) * ξ^2) := by
  let g (i : β) (y : X → A) := f i y - μ
  have hp : (0:ℝ) < I.card := Nat.cast_pos.mpr hi
  have center (i) (h : i ∈ I) : mean (g i) = 0 := by
    unfold g
    rw [sub (f i) (fun _ => μ),avg i h,mean_const,sub_self]
  have loc (i) (h : i ∈ I) : Depends (row i) (g i) :=
    fun y z e => congrArg (· - μ) (dep i h y z e)
  have orth (i) (h : i ∈ I) (j) (k : j ∈ I) (ne : i ≠ j) :
      mean (fun y => g i y * g j y) = 0 := by
    rw [independent (apart i h j k ne) (loc i h) (loc j k),center i h,zero_mul]
  have price : mean (fun y => (∑ i ∈ I, g i y)^2) ≤ (I.card:ℝ) * C := by
    simp only [sq]
    rw [cross_sum I g g orth,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i h => ?_
    simp only [g,← sq]
    rw [← avg i h]
    exact (variance_le _).trans (budget i h)
  have identity (y) : (∑ i ∈ I, f i y)/(I.card:ℝ) - μ =
      (∑ i ∈ I, g i y)/(I.card:ℝ) := by
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
    rw [mul_comm (I.card:ℝ),mul_div_cancel_right₀ _ hp.ne']
  refine (prob_abs_sq (fun y => (∑ i ∈ I, f i y)/(I.card:ℝ) - μ) hξ).trans ?_
  simp_rw [identity,div_pow]
  rw [div (fun y => (∑ i ∈ I, g i y)^2) _]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right price
    (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  rw [sq (I.card:ℝ),mul_div_mul_left _ _ hp.ne',div_div]

theorem product_sq (f g : A → ℝ) {C : ℝ}
    (hf : mean (fun y => (f y)^4) ≤ C) (hg : mean (fun y => (g y)^4) ≤ C) :
    mean (fun y => (f y * g y)^2) ≤ C := by
  have h (y) : (f y * g y)^2 ≤ ((f y)^4 + (g y)^4)/2 := by
    nlinarith only [sq_nonneg ((f y)^2 - (g y)^2)]
  refine (mean_le h).trans ?_
  rw [div (fun y => (f y)^4 + (g y)^4) 2,add (fun y => (f y)^4) (fun y => (g y)^4)]
  linarith only [hf,hg]

theorem covariance_tail [Nonempty A]
    (I : Finset β) (hi : 0 < I.card) (row : β → Finset X)
    (rows : ∀ i ∈ I, 0 < (row i).card)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (row i) (row j))
    (fourth : ∀ s : Finset X, 0 < s.card → ∀ a : A,
      mean (fun y : X → A => (score s a y)^4) ≤ 48 * Real.exp 1)
    (a b : A) {ξ : ℝ} (hξ : 0 < ξ) :
    prob (fun y : X → A =>
      ξ < |(∑ i ∈ I, score (row i) a y * score (row i) b y)/(I.card:ℝ) -
        gammaEntry (1/(Fintype.card A:ℝ)) a b|) ≤
      (48 * Real.exp 1) / ((I.card:ℝ) * ξ^2) := by
  refine block_tail I hi row apart (fun i y => score (row i) a y * score (row i) b y)
    ?_ _ _ (fun i h => covariance _ (rows i h) a b) ?_ hξ
  · exact fun i _ y z e => congrArg₂ (· * ·) (score_depends _ a y z e) (score_depends _ b y z e)
  exact fun i h => product_sq _ _ (fourth _ (rows i h) a) (fourth _ (rows i h) b)

#print axioms block_tail
#print axioms product_sq
#print axioms covariance_tail

#print axioms letter_cov
#print axioms cross_sum
#print axioms covariance
#print axioms prob_abs_sq
#print axioms score_depends
#print axioms variance_le
end
end BlockMean
