import RevData

/-! A single-ticket second-order estimate implies the injection inequality.
No hypothesis on the mean of the transformed entries is needed. -/
namespace Reversal.ReverseData
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I J T : Type} [Fintype X] [Fintype J] [Fintype T] {p : ℕ}
variable (D : ReverseData X I J T p)

def exponent (ξ : ℝ) :=
  let f := (p:ℝ) / D.S.card
  let μ := meanError D.θ D.ε ξ
  let α := entryError D.γ D.θ D.L ξ
  let δ := entryCap D.γ D.θ D.L ξ
  let H := D.a₀ + μ + 4*f*δ
  gain D.S.card p D.V D.β D.τ D.γ δ α μ D.ε -
    2*p*H^2 - (p:ℝ)^2 * loss f δ H / (2*(D.S.card:ℝ))

def likelihood (r : Fin p → T → I → ℝ) : ℝ :=
  (∑ e : Fin p ↪ ↥D.S, ∏ j, avg univ (fun t => r j t (e j).val)) / Fintype.card (Fin p ↪ ↥D.S)

theorem lower [Nonempty T] (r : Fin p → T → I → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (accurate : D.Accurate r ξ) (small : entryCap D.γ D.θ D.L ξ ≤ 1/4) :
    Real.exp (D.exponent ξ) ≤ D.likelihood r := by
  have hd : 0 ≤ entryCap D.γ D.θ D.L ξ := by
    have := D.hγ
    have := D.hθ
    have := D.hL
    unfold entryCap entryError
    positivity
  have result := reverse_injection D.S D.U D.v D.V (shifted r) D.R D.β D.τ D.c D.γ
    D.hS D.total D.affine D.zero D.bound (D.cap_bound accurate)
    (D.entry_bound accurate) (D.mean_bound accurate) D.empirical D.hp hd small (D.cap_mean accurate)
  simp only [shifted_one] at result
  exact result

#print axioms lower
end
end Reversal.ReverseData
