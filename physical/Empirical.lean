import Measured
import DeckAffineLinear

/-! Convert actual word counts on unreserved rows into the finite
reverse bound. Only the residual rank sums, covariance and coordinate
bounds are statistical input. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K) (u : Request X (W r P) (Fin r) β (Fin A.D) S K)

variable [Fintype β]

def gamma (r : ℕ) (P : Type) [PartialOrder P] [Fintype P] : ℝ :=
  1/(Fintype.card (W r P):ℝ)

def rho (r : ℕ) (P : Type) [PartialOrder P] [Fintype P] (t : ℝ) : ℝ :=
  Fintype.card (W r P) / t

def theta (t : ℝ) : ℝ := B.span * rho r P t

structure Empirical where
  t : ℝ
  ht : 0 < t
  size : ∀ i, ((B.row i).card:ℝ) = t^2
  hq : 0 < (Fintype.card (W r P):ℝ)
  hS : 0 < (available u.row).card
  hp : 2*u.L.p ≤ (available u.row).card
  cap : ℝ
  hcap : 0 ≤ cap
  tolerance : ℝ
  τ : Fin r → ℝ
  ranks : ∀ a, |(∑ i ∈ available u.row, proj (rankF rank a) (B.centered u t i)) -
    gamma r P * B.theta t * crossings u a| ≤ τ a
  bounded : ∀ i ∈ available u.row, ∀ x, |B.centered u t i x| ≤ cap
  covariance : ∀ x y, |avg (available u.row)
    (fun i => B.centered u t i x * B.centered u t i y) - gammaEntry (gamma r P) x y| ≤ tolerance

namespace Empirical
variable {B u} (E : B.Empirical u)

theorem mean_zero (i : β) : ∑ x, B.centered u E.t i x = 0 :=
  B.balanced_row u E.t E.ht i (E.size i) E.hq

theorem scale_pos : 0 < rho r P E.t := div_pos E.hq E.ht

theorem width_nn : 0 ≤ B.theta E.t := mul_nonneg (Nat.cast_nonneg _) E.scale_pos.le

def data : ReverseData (W r P) β (Fin r) (Fin A.D) u.L.p where
  S := available u.row
  U := B.centered u E.t
  R := rankF rank
  v := vector u (B.theta E.t)
  V := combined u (B.theta E.t)
  src := source u
  dst := destination u
  β := coef u (B.theta E.t)
  τ := E.τ
  c := intercept u (B.theta E.t)
  γ := gamma r P
  θ := B.theta E.t
  L := E.cap
  ε := E.tolerance
  a₀ := linearCap A K (available u.row).card (gamma r P) (B.theta E.t) E.τ
  hS := E.hS
  hp := E.hp
  hγ := (one_div_pos.mpr E.hq).le
  hθ := E.width_nn
  hL := E.hcap
  distinct := signed_distinct u
  project := signed_project u _
  total := signed_total u _
  affine := signed_affine u _
  zero := residual_zero u _ _ _ _ (fun i _ => E.mean_zero i)
  bound := fun a => by rw [residual_moment]; exact E.ranks a
  rows := E.bounded
  empirical := E.covariance
  linear := signed_linear u _ _ _ _ E.τ (fun i _ => E.mean_zero i) E.ranks

#print axioms mean_zero
#print axioms scale_pos
#print axioms width_nn
#print axioms data
end Empirical
end
end Tickets.Deck.Space
