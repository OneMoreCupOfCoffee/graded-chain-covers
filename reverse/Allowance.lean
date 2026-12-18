import ReversalBound

/-! Four deterministic error bounds suffice to price an entire tile.
The local parameter is a relative allowance over the actual anchor layer.
It may be smaller than the global rounding tolerance. -/
namespace Reversal
open Finset
noncomputable section
variable {W β J D : Type} [Fintype W] [Fintype J] [Fintype D] {p : ℕ}

structure Allowance (R : ReverseData W β J D p) (w steps q n : ℕ)
    (ρ δ η b budget : ℝ) : Prop where
  bounded : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (1+u)*n ≤ budget ∧
    (steps:ℝ)*(4*δ) ≤ u/8 ∧
    ((w*Fintype.card J:ℕ):ℝ)*(2*η) ≤ u/8 ∧
    ((p+q:ℕ):ℝ)*(1-b) ≤ u/8 ∧
    -(R.exponent (R.remainder w ρ)) ≤ u/8

private theorem power_floor (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 - (n:ℝ)*(1-x) ≤ x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hx,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (1-x))]

private theorem quarter (n : ℕ) (x u : ℝ) (hx : 0 ≤ x)
    (h : (n:ℝ)*(1-x) ≤ u/8) : 1-u/8 ≤ x^n :=
  (sub_le_sub_left h 1).trans (power_floor n x hx)

private theorem combine {x y c : ℝ} (h : c ≤ 1) (a : 1-c ≤ x) (b : 1-c ≤ y) :
    1-2*c ≤ x*y := by
  have e : 0 ≤ 1-c := by linarith
  exact le_trans (by nlinarith [sq_nonneg c] : 1-2*c ≤ (1-c)*(1-c))
    (mul_le_mul a b e (e.trans a))

theorem Allowance.paid {R : ReverseData W β J D p} {w steps q n : ℕ}
    {ρ δ η b budget : ℝ} (a : Allowance R w steps q n ρ δ η b budget)
    (hn : 0 < n) (sd : δ ≤ 1/4) (se : η ≤ 1/2) (hb : 0 ≤ b) :
    1 / budget ≤ price R w steps q ρ δ η b / n := by
  obtain ⟨u,hu,su,base,mark,curr,seed,inj⟩ := a.bounded
  have a₁ := quarter steps (1-4*δ) u (by linarith) (by simpa using mark)
  have a₂ := quarter (w*Fintype.card J) (1-2*η) u (by linarith) (by simpa using curr)
  have a₃ := quarter (p+q) b u hb seed
  have a₄ : 1-u/8 ≤ Real.exp (R.exponent (R.remainder w ρ)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have pair := combine (by linarith) a₁ a₂
  have tail := combine (by linarith) a₃ a₄
  have low : 1-u/2 ≤ price R w steps q ρ δ η b := by
    unfold price
    rw [mul_assoc _ (b^(p+q))]
    exact le_trans (by linarith) (combine (by linarith) pair tail)
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd : 0 < budget := lt_of_lt_of_le (by positivity) base
  apply (div_le_div_iff₀ hd hp).mpr
  calc
    _ ≤ (1-u/2)*((1+u)*n) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le
    _ ≤ _ := mul_le_mul low base (by positivity) (by linarith)
#print axioms Allowance.paid
end
end Reversal
