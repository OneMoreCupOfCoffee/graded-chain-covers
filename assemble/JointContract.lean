import JointCount

/-! A finite weighted covering problem. Sets may have different sizes.
The implication from this fractional input to rounding is a definition
of a remaining problem. No matching or rounding result is assumed here. -/
noncomputable section
namespace Dasef.Joint
open Finset
open scoped Classical
variable {Ω V : Type} [Fintype Ω] [Fintype V]

structure Fractional (s : ℕ) (D κ : ℝ) (μ : Ω → ℝ) (I : Ω → V → Prop) : Prop where
  pos : 0 < D
  nonneg : ∀ o, 0 ≤ μ o
  norm : ∑ o, μ o = 1
  size : ∀ o, (univ.filter (I o)).card ≤ s
  single : ∀ v, chance μ (fun o => I o v) = 1/D
  pair : ∀ u v, u ≠ v → chance μ (fun o => I o u ∧ I o v) ≤ κ * (1/D)

theorem population {s : ℕ} {D κ : ℝ} {μ : Ω → ℝ} {I : Ω → V → Prop}
    (h : Fractional s D κ μ I) : (Fintype.card V : ℝ) ≤ s * D := by
  have he := cap_count μ h.nonneg h.norm I (1/D) (fun v => (h.single v).ge) s
    (fun o _ => h.size o)
  rw [← mul_div_assoc,mul_one] at he
  exact (div_le_iff₀ h.pos).mp he

def Rounds (s : ℕ) (δ κ : ℝ) : Prop :=
  ∀ {Ω V : Type} [Fintype Ω] [Fintype V] {D : ℝ} {μ : Ω → ℝ} {I : Ω → V → Prop},
    Fractional s D κ μ I →
      ∃ X : Finset Ω, (X.card : ℝ) ≤ (1+δ)*D ∧ ∀ v, ∃ o ∈ X, I o v

def Rounding : Prop :=
  ∀ (s : ℕ) (δ : ℝ), 0 < δ → ∃ κ : ℝ, 0 < κ ∧ Rounds s δ κ

#print axioms population
end Dasef.Joint
