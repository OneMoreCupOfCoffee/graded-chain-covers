import RevExperiment
import RevBinomial

/-! A lower bound for the actual average of products of shifted
binomial ratios. All comparisons of counts are on available rows. -/
namespace Reversal.ReverseData
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I J T : Type} [Fintype X] [Fintype J] [Fintype T] {p : ℕ}
variable (D : ReverseData X I J T p)

def remainder (w : ℕ) (ρ : ℝ) :=
  expError (2*D.θ*D.L) (D.θ^2*D.γ) (logError w ρ D.γ D.L)

/-- The normalization in the application is ρ = q/√b, γ = 1/q, θ = wρ.
The count equation is exactly U = (count - b/q)/√b. -/
structure ShiftLaw (w : ℕ) (ρ : ℝ) where
  count : I → X → ℕ
  hr : 0 ≤ ρ
  unit : 0 < ρ^2*D.γ
  scale : D.θ = w*ρ
  center : ∀ i ∈ D.S, ∀ x, 1 + ρ*D.U i x = count i x * (ρ^2*D.γ)
  stock : ∀ j t, ∀ i ∈ D.S, w ≤ count i (D.src j t)
  log_small : stockError w ρ D.γ D.L ≤ 1/2
  exp_small : 2*D.θ*D.L + D.θ^2*D.γ + logError w ρ D.γ D.L ≤ 1
  cap_small : entryCap D.γ D.θ D.L (D.remainder w ρ) ≤ 1/4

variable {w : ℕ} {ρ : ℝ}

theorem remainder_nn (w : ℕ) (ρ : ℝ) : 0 ≤ D.remainder w ρ := by
  have := D.hL
  have := D.hθ
  have := D.hγ
  unfold remainder expError logError
  positivity

theorem accurate_binomial (law : D.ShiftLaw w ρ) (r : Fin p → T → I → ℝ)
    (matches' : ∀ j t, ∀ i ∈ D.S, r j t i =
      binRatio (law.count i (D.src j t)) (law.count i (D.dst j t)) w) :
    D.Accurate r (D.remainder w ρ) := by
  intro j t i hi
  rw [matches' j t i hi,shift_bin (law.stock j t i hi) law.unit
    (law.center i hi (D.src j t)) (law.center i hi (D.dst j t))]
  exact shift_approx law.hr D.hγ (D.rows i hi _) (D.rows i hi _) law.scale
    law.log_small law.exp_small

theorem lower_binomial [Nonempty T] (law : D.ShiftLaw w ρ) (r : Fin p → T → I → ℝ)
    (matches' : ∀ j t, ∀ i ∈ D.S, r j t i =
      binRatio (law.count i (D.src j t)) (law.count i (D.dst j t)) w) :
    Real.exp (D.exponent (D.remainder w ρ)) ≤ D.likelihood r :=
  D.lower r (D.remainder_nn w ρ) (D.accurate_binomial law r matches') law.cap_small

#print axioms remainder_nn
#print axioms accurate_binomial
#print axioms lower_binomial
end
end Reversal.ReverseData
