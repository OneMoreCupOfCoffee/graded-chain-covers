import BlockMean
import PeakMoment

/-! Exact variance on an arbitrary fixed set of sites. The rank and
letter-count tail estimates use the uniform distribution on all words. -/
namespace BlockMean
open Finset Reversal
open scoped Classical
noncomputable section

variable {X A : Type} [Fintype X] [Fintype A]

theorem tail_sq (f : A → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    prob (fun a => d < |f a|) * d^2 ≤ mean (fun a => f a ^ 2) := by
  unfold prob mean
  rw [div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sum_le_sum (g := fun a => f a ^ 2) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  intro a ha
  simpa only [sq_abs] using pow_le_pow_left₀ hd (mem_filter.mp ha).2.le 2

variable [Nonempty A]

theorem centered_square (s : Finset X) (f : A → ℝ) (hf : mean f = 0) :
    mean (fun y : X → A => (∑ i ∈ s, f (y i))^2) =
      (s.card:ℝ) * mean (fun a => f a ^ 2) := by
  have sep (y : X → A) : (∑ i ∈ s, f (y i))^2 = ∑ i ∈ s, ∑ j ∈ s, f (y i) * f (y j) := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [sep]
  rw [sums s (fun i (y : X → A) => ∑ j ∈ s, f (y i) * f (y j)),
    ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [sums s (fun j (y : X → A) => f (y i) * f (y j)),sum_eq_single_of_mem i hi]
  · simpa only [sq] using at_site i (fun a => f a * f a)
  intro j _ ne
  rw [independent_sites ne.symm f f,hf,zero_mul]

theorem rank_tail (s : Finset X) (f : A → ℝ) (hx : 0 < Fintype.card X) {T : ℝ} (hT : 0 < T) :
    prob (fun y : X → A => T * Real.sqrt (Fintype.card X:ℝ) / 4 <
      |∑ i ∈ s, (f (y i) - mean f)|) ≤ 16*(∑ a, (f a - mean f)^2)/T^2 := by
  let g (a : A) := f a - mean f
  have hg : mean g = 0 := by
    rw [show g = fun a => f a - mean f from rfl,sub f (fun _ => mean f),mean_const,sub_self]
  have variance : mean (fun a => g a ^ 2) ≤ ∑ a, g a ^ 2 := by
    rw [← mean_const (A:=A) (∑ a, g a ^ 2)]
    exact mean_le fun a => single_le_sum (f := fun u => g u ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)
  have h := tail_sq (fun y : X → A => ∑ i ∈ s, g (y i))
    (d := T * Real.sqrt (Fintype.card X:ℝ) / 4) (by positivity)
  rw [centered_square s g hg, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h
  have h' := h.trans (mul_le_mul (Nat.cast_le.mpr (card_le_univ s)) variance
    (mean_nn fun _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (Fintype.card X:ℝ)/16 by positivity)).mp
  change prob (fun y : X → A => T * Real.sqrt (Fintype.card X:ℝ) / 4 <
    |∑ i ∈ s, g (y i)|) * T^2 * _ ≤ 16 * (∑ a, g a ^ 2) * _
  convert h' using 1 <;> ring

private theorem delta_square (a : A) : mean (fun u => delta a u ^ 2) ≤ 1 := by
  rw [← mean_const (A:=A) 1]
  refine mean_le fun u => ?_
  have one : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have le : 1/(Fintype.card A:ℝ) ≤ 1 := div_le_self (by norm_num) one
  have ge : (0:ℝ) ≤ 1/(Fintype.card A:ℝ) := by positivity
  have h : |delta a u| ≤ 1 := by
    rw [abs_le,delta]
    split <;> constructor <;> linarith only [ge,le]
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem marker_tail (s : Finset X) (hs : 0 < s.card) (a : A) {δ : ℝ} (hd : 0 < δ) :
    prob (fun y : X → A => δ * (s.card:ℝ) / Fintype.card A <
      |∑ i ∈ s, delta a (y i)|) ≤ (Fintype.card A:ℝ)^2/((s.card:ℝ)*δ^2) := by
  have h := tail_sq (fun y : X → A => ∑ i ∈ s, delta a (y i))
    (d := δ * (s.card:ℝ) / Fintype.card A) (by positivity)
  rw [centered_square s (delta a) (centered a)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (delta_square a) (Nat.cast_nonneg _))
  have hp : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (s.card:ℝ)/(Fintype.card A:ℝ)^2 by positivity)).mp
  convert h' using 1 <;> field_simp

#print axioms tail_sq
#print axioms centered_square
#print axioms rank_tail
#print axioms marker_tail
end
end BlockMean
