import InverseBox
import Mathlib.Tactic.Linarith

/-!
A quantitative bound for the actual sum over inverse marker choices.
Untouched rows contribute exactly one. The exponent counts steps,
even if several steps used the same row.
-/
namespace Reversal.Box
open Finset
open scoped Classical
noncomputable section

theorem price_desc {A B v : ℕ} {b : ℝ} (hb : 0 ≤ b) (stock : v ≤ A)
    (price : b * B ≤ (A:ℝ) - v + 1) :
    b^v * (B.descFactorial v : ℝ) ≤ A.descFactorial v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.cast_succ] at price
    have prev := ih (by omega) (by linarith)
    have step : b * ((B-v:ℕ) : ℝ) ≤ ((A-v:ℕ) : ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le B v)) hb)
      rw [Nat.cast_sub (by omega : v ≤ A)]
      linarith
    rw [pow_succ',Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,
      mul_mul_mul_comm]
    exact mul_le_mul step prev (by positivity) (Nat.cast_nonneg _)

theorem price_choose {A B v : ℕ} {b : ℝ} (hb : 0 ≤ b) (stock : v ≤ A) (den : v ≤ B)
    (price : b * B ≤ (A:ℝ) - v + 1) :
    b^v ≤ (A.choose v : ℝ) / B.choose v := by
  have comp := price_desc hb stock price
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_left_comm] at comp
  have pf : 0 < (v.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos v
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos den))).mpr
    ((mul_le_mul_iff_right₀ pf).mp comp)

variable {X M J : Type} [DecidableEq X] {p q : ℕ} [Fintype M]

theorem mark_lower (r : Box M J X p q) {b : ℝ} (hb : 0 ≤ b)
    (stock : ∀ m, r.steps m ≤ (r.sites (.inl m)).card)
    (price : ∀ m, b * ((r.other m).card + (r.steps m : ℝ)) ≤
      ((r.sites (.inl m)).card : ℝ) - r.steps m + 1) :
    b ^ (∑ m, r.steps m) ≤ r.mark := by
  rw [← prod_pow_eq_pow_sum]
  unfold mark
  refine prod_le_prod₀ (fun _ _ => pow_nonneg hb _) fun m _ => ?_
  apply price_choose hb (stock m) (Nat.le_add_left _ _)
  rw [Nat.cast_add]
  exact price m

/-- Only the lower bound for A and upper bound for C are needed. -/
theorem marker_price {A C v : ℕ} {t δ : ℝ} (ht : 0 < t)
    (_hd : 0 ≤ δ) (small : δ ≤ 1/4) (ha : (1-δ)*t ≤ A)
    (hc : (C:ℝ) ≤ (1+δ)*t) (hv : (v:ℝ) ≤ δ*t) :
    v ≤ A ∧ (1-4*δ) * (C + (v:ℝ)) ≤ (A:ℝ) - v + 1 := by
  have nn : 0 ≤ 1-4*δ := by linarith
  constructor
  · have h : (v:ℝ) ≤ A := by nlinarith
    exact_mod_cast h
  calc
    _ ≤ (1-4*δ) * ((1+δ)*t + δ*t) :=
      mul_le_mul_of_nonneg_left (add_le_add hc hv) nn
    _ = (1-δ)*t - δ*t - 8*δ^2*t := by ring
    _ ≤ _ := by linarith [show 0 ≤ 8*δ^2*t by positivity]

theorem mark_regular (r : Box M J X p q) (t : M → ℝ) {δ : ℝ}
    (ht : ∀ m, 0 < t m) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (ha : ∀ m, |((r.sites (.inl m)).card:ℝ) - t m| ≤ δ * t m)
    (hc : ∀ m, |((r.other m).card:ℝ) - t m| ≤ δ * t m)
    (hv : ∀ m, (r.steps m:ℝ) ≤ δ * t m) :
    (1-4*δ) ^ (∑ m, r.steps m) ≤ r.mark := by
  have row (m : M) := marker_price (A:=(r.sites (.inl m)).card) (C:=(r.other m).card)
    (ht m) hd small (by linarith only [(abs_le.mp (ha m)).1])
    (by linarith only [(abs_le.mp (hc m)).2]) (hv m)
  exact r.mark_lower (by linarith) (fun m => (row m).1) (fun m => (row m).2)

#print axioms price_desc
#print axioms price_choose
#print axioms mark_lower
#print axioms marker_price
#print axioms mark_regular
end
end Reversal.Box
