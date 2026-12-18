import Qualify
import MoveCap

/-! A uniform finite upper bound for the loss in the injection estimate.
Keeping the six deductions separate makes their different orders visible.
Only the positive energy term is discarded. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r : ℕ}

def feeCap (A : Deck rank r) (K N : ℕ) (γ θ cap tol rem : ℝ) (τ : Fin r → ℝ) : ℝ :=
  let p := (r:ℝ)*K
  let f := p / N
  let μ := meanError θ tol rem
  let α := entryError γ θ cap rem
  let δ := entryCap γ θ cap rem
  let H := linearCap A K N γ θ τ + μ + 4*f*δ
  (∑ j, |θ| * K * (∑ k, |slope A k j|) * τ j) / N +
    tol*(2*(r:ℝ)*K*θ)^2/(2*N) + p^2*α*(2*δ+α)/(2*N) +
    p*μ + 2*p*H^2 + p^2*loss f δ H/(2*N)

private theorem fee_arithmetic {N p q e c C v V a μ α δ tol : ℝ}
    (hN : 0 ≤ N) (hp : 0 ≤ p) (pq : p ≤ q) (he : 0 ≤ e)
    (cc : c ≤ C) (hv : 0 ≤ v) (vv : v ≤ V)
    (ha : 0 ≤ a) (hm : 0 ≤ μ) (hn : 0 ≤ α) (hd : 0 ≤ δ) (ht : 0 ≤ tol) :
    let f := p/N
    let F := q/N
    let H := a + μ + 4*f*δ
    let B := a + μ + 4*F*δ
    (-((e - 2*c - tol*v^2 - p^2*α*(2*δ+α))/(2*N) - p*μ -
      2*p*H^2 - p^2*loss f δ H/(2*N))) ≤
    C/N + tol*V^2/(2*N) + q^2*α*(2*δ+α)/(2*N) +
      q*μ + 2*q*B^2 + q^2*loss F δ B/(2*N) := by
  intro f F H B
  have hq : 0 ≤ q := hp.trans pq
  have hf : 0 ≤ f := div_nonneg hp hN
  have fF : f ≤ F := div_le_div_of_nonneg_right pq hN
  have hH : 0 ≤ H := by unfold H; positivity
  have hB : H ≤ B := by unfold H B; gcongr
  have hl : 0 ≤ loss f δ H := by unfold loss; positivity
  have ll : loss f δ H ≤ loss F δ B := by unfold loss; gcongr
  calc
    _ = c/N + tol*v^2/(2*N) + p^2*α*(2*δ+α)/(2*N) +
        p*μ + 2*p*H^2 + p^2*loss f δ H/(2*N) - e/(2*N) := by
      rw [show c/N = 2*c/(2*N) by rw [mul_div_mul_left _ _ two_ne_zero]]
      ring
    _ ≤ c/N + tol*v^2/(2*N) + p^2*α*(2*δ+α)/(2*N) +
        p*μ + 2*p*H^2 + p^2*loss f δ H/(2*N) := sub_le_self _ (by positivity)
    _ ≤ _ := by gcongr

theorem linearCap_nonneg (A : Deck rank r) (K N : ℕ) (γ θ : ℝ)
    {τ : Fin r → ℝ} (hτ : ∀ j, 0 ≤ τ j) : 0 ≤ linearCap A K N γ θ τ := by
  unfold linearCap
  exact div_nonneg (mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (hτ j) (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))))) (Nat.cast_nonneg _)

variable {X β S H : Type} [Fintype β] {K : ℕ} {A : Deck rank r}
  {B : Space A X β S H K} {u : Request X (W r P) (Fin r) β (Fin A.D) S K}

theorem Empirical.exponent_le_feeCap (E : B.Empirical u) {rem : ℝ}
    (hr : 0 ≤ rem) (htol : 0 ≤ E.tolerance) (hτ : ∀ j, 0 ≤ E.τ j) :
    -(E.data.exponent rem) ≤ feeCap A K (available u.row).card E.data.γ E.data.θ
      E.cap E.tolerance rem E.τ := by
  let D := E.data
  have hγ := D.hγ
  have hθ := D.hθ
  have hc := D.hL
  have hp : (u.L.p:ℝ) ≤ (r:ℝ)*K := by exact_mod_cast moved_bound u
  have he : 0 ≤ D.γ * energy D.V :=
    mul_nonneg hγ (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : 0 ≤ sizeOne D.V := sum_nonneg fun _ _ => abs_nonneg _
  have hm : 0 ≤ meanError D.θ E.tolerance rem := by unfold meanError; positivity
  have ha : 0 ≤ entryError D.γ D.θ D.L rem := by unfold entryError; positivity
  have hd : 0 ≤ entryCap D.γ D.θ D.L rem := by unfold entryCap; positivity
  exact fee_arithmetic (Nat.cast_nonneg D.S.card) (Nat.cast_nonneg _) hp he
    (coef_total_bound u D.θ E.τ hτ) hv (combined_bound u D.θ hθ)
    (linearCap_nonneg A K D.S.card D.γ D.θ hτ) hm ha hd htol

#print axioms feeCap
#print axioms linearCap_nonneg
#print axioms Empirical.exponent_le_feeCap
end
end Tickets.Deck.Space
