import RevTaylor
import Mathlib.Data.Nat.Choose.Basic

/-! Identify the shifted product with the exact reverse ratio of
binomial coefficients, covering both choices of high endpoint. -/
namespace Reversal
open Finset
noncomputable section

def binRatio (A B w : ℕ) : ℝ := ((A+B).choose (B+w):ℝ) / (A+B).choose B

theorem bin_symmetric (A B w : ℕ) (stock : w ≤ A) :
    binRatio A B w = ((A+B).choose (A-w):ℝ) / (A+B).choose A := by
  have h : B+w ≤ A+B := by omega
  unfold binRatio
  rw [← Nat.choose_symm h,show A+B-(B+w)=A-w by omega,
    ← Nat.choose_symm (show B ≤ A+B by omega),show A+B-B=A by omega]

theorem bin_product (A B w : ℕ) (stock : w ≤ A) :
    binRatio A B w = ∏ k ∈ range w, ((A:ℝ)-k)/(B+(k:ℝ)+1) := by
  have pos : 0 < ((A+B).choose B : ℝ) := by
    exact_mod_cast Nat.choose_pos (show B ≤ A+B by omega)
  induction w with
  | zero => simp [binRatio,div_self pos.ne']
  | succ w h =>
    rw [prod_range_succ,← h (by omega)]
    have aux := Nat.choose_succ_right_eq (A+B) (B+w)
    rw [show A+B-(B+w)=A-w by omega] at aux
    have eq := congrArg Nat.cast (α:=ℕ) (β:=ℝ) aux
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show w ≤ A by omega)] at eq
    unfold binRatio
    rw [show B+w.succ = B+w+1 by omega,div_mul_div_comm,
      div_eq_div_iff pos.ne' (by positivity),← mul_assoc,mul_right_comm]
    linarith only [congrArg (fun x : ℝ => ((A+B).choose B:ℝ) * x) eq]

theorem shift_bin {A B w : ℕ} {ρ γ u v : ℝ}
    (stock : w ≤ A) (unit : 0 < ρ^2*γ)
    (src : 1+ρ*u = A*(ρ^2*γ)) (dst : 1+ρ*v = B*(ρ^2*γ)) :
    binRatio A B w = shift w ρ γ u v := by
  rw [bin_product A B w stock]
  refine prod_congr rfl fun k _ => ?_
  have eq1 : 1 + (ρ*u-ρ^2*γ*k) = ((A:ℝ)-k)*(ρ^2*γ) := by linarith only [src]
  have eq2 : 1 + (ρ*v+ρ^2*γ*(k+1:ℝ)) = ((B:ℝ)+k+1)*(ρ^2*γ) := by linarith only [dst]
  rw [eq1,eq2,mul_div_mul_right _ _ unit.ne']

#print axioms bin_symmetric
#print axioms bin_product
#print axioms shift_bin
end
end Reversal
