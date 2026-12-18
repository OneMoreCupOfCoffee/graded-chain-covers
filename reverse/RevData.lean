import RevTicket

/-! A compact specification of the finite reverse experiment.
The single-ticket estimate is kept separate from the structural data. -/
namespace Reversal
open Finset Simultaneous
open scoped Classical
noncomputable section

structure ReverseData (X I J T : Type) [Fintype X] [Fintype J] [Fintype T] (p : ℕ) where
  S : Finset I
  U : I → X → ℝ
  R : J → X → ℝ
  v : Fin p → X → ℝ
  V : X → ℝ
  src : Fin p → T → X
  dst : Fin p → T → X
  β : J → ℝ
  τ : J → ℝ
  c : ℝ
  γ : ℝ
  θ : ℝ
  L : ℝ
  ε : ℝ
  a₀ : ℝ
  hS : 0 < S.card
  hp : 2*p ≤ S.card
  hγ : 0 ≤ γ
  hθ : 0 ≤ θ
  hL : 0 ≤ L
  distinct : ∀ j t, dst j t ≠ src j t
  project : ∀ j y, proj (v j) y =
    avg univ (fun t => θ * (y (dst j t) - y (src j t)))
  total : ∀ x, V x = ∑ j, v j x
  affine : ∀ x, V x = c + ∑ a, β a * R a x
  zero : ∑ x, residual S U V γ x = 0
  bound : ∀ a, |proj (R a) (residual S U V γ)| ≤ τ a
  rows : ∀ i ∈ S, ∀ x, |U i x| ≤ L
  empirical : ∀ x y, |avg S (fun i => U i x * U i y) - gammaEntry γ x y| ≤ ε
  linear : ∀ j, |avg S (fun i => proj (v j) (U i))| ≤ a₀

namespace ReverseData
variable {X I J T : Type} [Fintype X] [Fintype J] [Fintype T] {p : ℕ}
variable (D : ReverseData X I J T p)

def gap (j : Fin p) (t : T) (i : I) := D.U i (D.dst j t) - D.U i (D.src j t)

def Accurate (r : Fin p → T → I → ℝ) (ξ : ℝ) : Prop :=
  ∀ j t, ∀ i ∈ D.S, |r j t i - model D.γ D.θ (D.gap j t i)| ≤ ξ

theorem gap_bound (j : Fin p) (t : T) (i : I) (hi : i ∈ D.S) :
    |D.gap j t i| ≤ 2*D.L := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (D.rows i hi _) (D.rows i hi _))

theorem projected (j : Fin p) (i : I) :
    proj (D.v j) (D.U i) = avg univ (fun t => D.θ * D.gap j t i) := D.project j (D.U i)

theorem gap_variance (j : Fin p) (t : T) :
    |avg D.S (fun i => (D.gap j t i)^2) - 2*D.γ| ≤ 4*D.ε :=
  edge_variance D.U _ _ (D.distinct j t) D.empirical

def shifted (r : Fin p → T → I → ℝ) (j : Fin p) (i : I) :=
  avg univ (fun t => r j t i - 1)

variable [Nonempty T] {r : Fin p → T → I → ℝ} {ξ : ℝ}

theorem shifted_one (r : Fin p → T → I → ℝ) (j : Fin p) (i : I) :
    1 + shifted r j i = avg univ (fun t => r j t i) := by
  rw [shifted,avg_sub_const (card_pos.mpr univ_nonempty),add_sub_cancel]

theorem entry_bound (accurate : D.Accurate r ξ) (j : Fin p) (i : I) (hi : i ∈ D.S) :
    |shifted r j i + proj (D.v j) (D.U i)| ≤ entryError D.γ D.θ D.L ξ := by
  rw [shifted,D.projected,← avg_add]
  exact avg_abs (card_pos.mpr univ_nonempty) fun t _ =>
    ticket_entry D.hγ (D.gap_bound j t i hi) (accurate j t i hi)

theorem mean_bound (accurate : D.Accurate r ξ) (j : Fin p) :
    |avg D.S (shifted r j) + avg D.S (fun i => proj (D.v j) (D.U i))| ≤ meanError D.θ D.ε ξ := by
  rw [← avg_add]
  simp_rw [shifted,D.projected,← avg_add]
  rw [avg_switch D.S univ (fun t i => r j t i - 1 + D.θ * D.gap j t i)]
  exact avg_abs (card_pos.mpr univ_nonempty) fun t _ =>
    ticket_mean D.hS _ _ (accurate j t) (D.gap_variance j t)

theorem cap_bound (accurate : D.Accurate r ξ) (j : Fin p) (i : I) (hi : i ∈ D.S) :
    |shifted r j i| ≤ entryCap D.γ D.θ D.L ξ := by
  have linear : |proj (D.v j) (D.U i)| ≤ 2*D.θ*D.L := by
    rw [D.projected]
    refine avg_abs (card_pos.mpr univ_nonempty) fun t _ => ?_
    rw [abs_mul,abs_of_nonneg D.hθ]
    exact (mul_le_mul_of_nonneg_left (D.gap_bound j t i hi) D.hθ).trans_eq (by ring)
  have cost := D.entry_bound accurate j i hi
  unfold entryCap
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp linear).2,(abs_le.mp cost).1],
    by linarith only [(abs_le.mp linear).1,(abs_le.mp cost).2]⟩

theorem cap_mean (accurate : D.Accurate r ξ) (j : Fin p) :
    |avg D.S (shifted r j)| ≤ D.a₀ + meanError D.θ D.ε ξ := by
  have cost := D.mean_bound accurate j
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (D.linear j)).2,(abs_le.mp cost).1],
    by linarith only [(abs_le.mp (D.linear j)).1,(abs_le.mp cost).2]⟩

#print axioms gap_bound
#print axioms projected
#print axioms gap_variance
#print axioms shifted_one
#print axioms entry_bound
#print axioms mean_bound
#print axioms cap_bound
#print axioms cap_mean
end ReverseData
end
end Reversal
