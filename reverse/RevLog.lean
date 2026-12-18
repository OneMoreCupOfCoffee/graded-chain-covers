import RevTicket
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite error bound for a shifted binomial ratio, obtained by
summing the logarithms of the individual factors. -/
namespace Reversal
open Finset
noncomputable section

def stockError (w : ℕ) (ρ γ L : ℝ) := ρ * L + ρ^2 * γ * w

def logError (w : ℕ) (ρ γ L : ℝ) := 4 * w * (stockError w ρ γ L)^2

def shift (w : ℕ) (ρ γ u v : ℝ) :=
  ∏ k ∈ range w, (1 + (ρ*u-ρ^2*γ*k)) / (1 + (ρ*v+ρ^2*γ*(k+1:ℝ)))

theorem stock_log {u B : ℝ} (hu : |u| ≤ B) (hb : B ≤ 1/2) :
    |Real.log (1+u)-u| ≤ 2*B^2 := by
  have low : 1/2 ≤ 1+u := by linarith only [(abs_le.mp hu).1,hb]
  have pos : 0 < 1+u := by linarith only [low]
  have hi := Real.log_le_sub_one_of_pos pos
  have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at lo
  have h := mul_le_mul_of_nonneg_right lo pos.le
  rw [sub_mul,inv_mul_cancel₀ pos.ne'] at h
  have sq : u^2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [sq,h,mul_le_mul_of_nonneg_right low (sq_nonneg B)]
  · linarith only [hi,sq_nonneg B]

theorem step_stock {w k : ℕ} {ρ γ u v L : ℝ}
    (hr : 0 ≤ ρ) (hg : 0 ≤ γ) (hu : |u| ≤ L) (hv : |v| ≤ L) (hk : k < w) :
    |ρ*u-ρ^2*γ*k| ≤ stockError w ρ γ L ∧
    |ρ*v+ρ^2*γ*(k+1:ℝ)| ≤ stockError w ρ γ L := by
  have le1 : (k:ℝ) ≤ w := by exact_mod_cast hk.le
  have le2 : (k:ℝ)+1 ≤ w := by exact_mod_cast hk
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hr,abs_of_nonneg (by positivity : 0 ≤ ρ^2*γ*k)]
    exact add_le_add (mul_le_mul_of_nonneg_left hu hr)
      (mul_le_mul_of_nonneg_left le1 (by positivity))
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hr,abs_of_nonneg (by positivity : 0 ≤ ρ^2*γ*(k+1:ℝ))]
    exact add_le_add (mul_le_mul_of_nonneg_left hv hr)
      (mul_le_mul_of_nonneg_left le2 (by positivity))

theorem sum_shift (w : ℕ) (ρ γ u v : ℝ) :
    (∑ k ∈ range w, ((ρ*u-ρ^2*γ*k)-(ρ*v+ρ^2*γ*(k+1:ℝ)))) =
      -(w*ρ)*(v-u) - (w*ρ)^2*γ := by
  induction w with
  | zero => simp
  | succ w h => rw [sum_range_succ,h,Nat.cast_succ]; ring

theorem log_shift {w : ℕ} {ρ γ u v L : ℝ}
    (hr : 0 ≤ ρ) (hg : 0 ≤ γ) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (small : stockError w ρ γ L ≤ 1/2) :
    ∃ y, shift w ρ γ u v = Real.exp y ∧
      |y - (-(w*ρ)*(v-u) - (w*ρ)^2*γ)| ≤ logError w ρ γ L := by
  let a := fun k : ℕ => ρ*u-ρ^2*γ*k
  let b := fun k : ℕ => ρ*v+ρ^2*γ*(k+1:ℝ)
  let B := stockError w ρ γ L
  let y := ∑ k ∈ range w, (Real.log (1+a k) - Real.log (1+b k))
  refine ⟨y,?_,?_⟩
  · unfold y shift
    rw [Real.exp_sum]
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨ha,hb⟩ := step_stock hr hg hu hv (mem_range.mp hk)
    have pa : 0 < 1+a k := by unfold a; linarith only [(abs_le.mp ha).1,small]
    have pb : 0 < 1+b k := by unfold b; linarith only [(abs_le.mp hb).1,small]
    rw [Real.exp_sub,Real.exp_log pa,Real.exp_log pb]
  have step (k : ℕ) (hk : k ∈ range w) :
      |(Real.log (1+a k)-Real.log (1+b k)) - (a k-b k)| ≤ 4*B^2 := by
    obtain ⟨ha,hb⟩ := step_stock hr hg hu hv (mem_range.mp hk)
    have eq : (Real.log (1+a k)-Real.log (1+b k)) - (a k-b k) =
        (Real.log (1+a k)-a k) - (Real.log (1+b k)-b k) := by ring
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add (stock_log ha small)
      (stock_log hb small)).trans_eq (by unfold B; ring))
  unfold y
  rw [← sum_shift w ρ γ u v,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold B logError
  ring

#print axioms stock_log
#print axioms step_stock
#print axioms sum_shift
#print axioms log_shift
end
end Reversal
