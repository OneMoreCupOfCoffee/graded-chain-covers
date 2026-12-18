import ExponentCost

/-! A scalar target independent of the experiment, site set, central
word, decoding and choice of rows. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ} {r : ℕ}

def residualCap (rank : P → ℕ) (r s T d : ℕ) (C : ℝ) (a : Fin r) : ℝ :=
  (C + ((s^128:ℕ):ℝ) + ((2*T*d:ℕ):ℝ)) / ((s^48*d:ℕ):ℝ) +
    (s:ℝ) * ((r:ℝ)+1) * (∑ x : W r P, |rankF rank a x|)

def sampleCap (r s : ℕ) : ℝ :=
  (((s^160:ℕ):ℝ)*(1/(s:ℝ)^48) + (r:ℝ)*(1+(s:ℝ)^2)) / (((s^160:ℕ):ℝ)-r)

def ScalarBound (A : Deck rank r) (s T d : ℕ) (C e : ℝ) : Prop :=
  let w := 2*T*d
  let γ := gamma r P
  let ρ := rho r P ((s^48*d:ℕ):ℝ)
  let θ := (w:ℝ)*ρ
  let rem := expError (2*θ*s) (θ^2*γ) (logError w ρ γ s)
  r < s^160 ∧ 2*(r*s^128) ≤ s^160-r ∧
    stockError w ρ γ s ≤ 1/2 ∧
    2*θ*s + θ^2*γ + logError w ρ γ s ≤ 1 ∧
    entryCap γ θ s rem ≤ 1/4 ∧
    feeCap A (s^128) (s^160-r) γ θ s (sampleCap r s) rem (residualCap rank r s T d C) ≤ e/8

theorem sampleCap_nn {s : ℕ} (large : r < s^160) : 0 ≤ sampleCap r s := by
  unfold sampleCap
  exact div_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr large.le))

#print axioms sampleCap_nn
end
end Tickets.Deck.Space
