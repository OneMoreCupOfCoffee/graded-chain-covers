import RevSquare

/-! The rank projections pay for the mean and the covariance pays for the
second moment. This proves the aggregate hypothesis required by the
finite injection inequality, including a positive displacement term. -/
namespace Reversal
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I J : Type} [Fintype X] [Fintype J] {p : ℕ} {α δ μ ε a : ℝ}

def gain (N p : ℕ) (V : X → ℝ) (β τ : J → ℝ) (γ δ α μ ε : ℝ) : ℝ :=
  (γ * energy V - 2*(∑ j, |β j| * τ j) - ε * (sizeOne V)^2 -
    (p:ℝ)^2 * α * (2*δ+α)) / (2*(N:ℝ)) - p * μ

theorem balance (S : Finset I) (U : I → X → ℝ) (v : Fin p → X → ℝ)
    (V : X → ℝ) (z : Fin p → I → ℝ) (R : J → X → ℝ) (β τ : J → ℝ) (c γ : ℝ)
    (hS : 0 < S.card)
    (total : ∀ x, V x = ∑ j, v j x)
    (affine : ∀ x, V x = c + ∑ a, β a * R a x)
    (zero : ∑ x, residual S U V γ x = 0)
    (bound : ∀ a, |proj (R a) (residual S U V γ)| ≤ τ a)
    (cap : ∀ j, ∀ i ∈ S, |z j i| ≤ δ)
    (entry : ∀ j, ∀ i ∈ S, |z j i + proj (v j) (U i)| ≤ α)
    (approx : ∀ j, |avg S (z j) + avg S (fun i => proj (v j) (U i))| ≤ μ)
    (empirical : ∀ x y, |avg S (fun i => U i x * U i y) - gammaEntry γ x y| ≤ ε) :
    avg S (fun i => (∑ j, z j i)^2) / (2*(S.card:ℝ)) +
      gain S.card p V β τ γ δ α μ ε ≤ ∑ j, avg S (z j) := by
  refine le_trans ?_ (mean_lower S U v V z R β τ c γ μ total affine zero bound approx)
  have upper := square_upper S U v V z γ ε hS total cap entry empirical
  refine (add_le_add (div_le_div_of_nonneg_right upper
    (show (0:ℝ) ≤ 2 * S.card by positivity)) (le_refl _)).trans_eq ?_
  unfold gain
  ring

theorem reverse_injection (S : Finset I) (U : I → X → ℝ) (v : Fin p → X → ℝ)
    (V : X → ℝ) (z : Fin p → I → ℝ) (R : J → X → ℝ) (β τ : J → ℝ) (c γ : ℝ)
    (hS : 0 < S.card)
    (total : ∀ x, V x = ∑ j, v j x)
    (affine : ∀ x, V x = c + ∑ a, β a * R a x)
    (zero : ∑ x, residual S U V γ x = 0)
    (bound : ∀ a, |proj (R a) (residual S U V γ)| ≤ τ a)
    (cap : ∀ j, ∀ i ∈ S, |z j i| ≤ δ)
    (entry : ∀ j, ∀ i ∈ S, |z j i + proj (v j) (U i)| ≤ α)
    (approx : ∀ j, |avg S (z j) + avg S (fun i => proj (v j) (U i))| ≤ μ)
    (empirical : ∀ x y, |avg S (fun i => U i x * U i y) - gammaEntry γ x y| ≤ ε)
    (hp : 2*p ≤ S.card) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (hm : ∀ j, |avg S (z j)| ≤ a) :
    let f := (p:ℝ) / S.card
    let H := a+4*f*δ
    Real.exp (gain S.card p V β τ γ δ α μ ε -
      2*p*H^2 - (p:ℝ)^2 * loss f δ H / (2*(S.card:ℝ))) ≤
      (∑ e : Fin p ↪ ↥S, ∏ j, (1+z j (e j).val)) / Fintype.card (Fin p ↪ ↥S) := by
  have paid := balance S U v V z R β τ c γ hS total affine zero bound cap entry approx empirical
  have result := injection_aggregate S z (η := -gain S.card p V β τ γ δ α μ ε)
    hS hp hd small cap hm (by rw [sub_neg_eq_add]; exact paid)
  simpa only [neg_neg] using result

#print axioms balance
#print axioms reverse_injection
end
end Reversal
