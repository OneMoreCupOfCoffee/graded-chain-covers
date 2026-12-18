import NibbleBase

/-! A uniform weighted one-step guarantee. The weight C prices the
remaining fractional solution in the same objective as the chosen sets. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical

def Step : Prop :=
  ∀ (s : ℕ) (τ ρ : ℝ), 0 < τ → exp (-τ) < ρ →
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V) (S : Finset V)
          (w : E → ℝ) (κ C : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ C →
        (∀ i, (B i).card ≤ s) → (∀ v, ∃ i, B i = {v}) → Regular B S w κ →
        ∃ X : Finset E, ∃ b : E → ℝ,
          Regular B (left B S X) b (exp (τ * s) * κ) ∧
          (X.card : ℝ) + C * (∑ i, b i) ≤ (τ + C * ρ) * ∑ i, w i

theorem cost_identity (a τ ρ : ℝ) (ha : τ + a * ρ = a) (s m : ℕ) :
    τ + (a + ρ ^ m * s) * ρ = a + ρ ^ (m + 1) * s := by
  rw [pow_succ,add_mul,← add_assoc,ha]
  ring

#print axioms cost_identity
end Dasef.Nibble
