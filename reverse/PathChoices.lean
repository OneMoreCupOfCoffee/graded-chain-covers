import JointRows

/-! A local choice of path at each slot and a single global sample
space. A tile can use its own labelling of global samples. -/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

variable {Z M X W J D S β O : Type} [Fintype Z] [Fintype M] [DecidableEq M]
  [DecidableEq X] [Fintype J] [Fintype O] {p q : ℕ}

def pay (P : Z → ℝ) (H : Z → M × Bool → Finset X)
    (A : Z → MarkerEvent (M × Bool) X) (z : Z) :=
  P z * mean (fun ω : MarkerDraw (H z) => if (A z).hit ω then 1 else 0)

omit [Fintype Z] in
theorem pay_nn {P : Z → ℝ} (H : Z → M × Bool → Finset X)
    (A : Z → MarkerEvent (M × Bool) X) (nn : ∀ z, 0 ≤ P z) (z : Z) :
    0 ≤ pay P H A z :=
  mul_nonneg (nn z) (mean_nn fun _ => by split <;> norm_num)

/-- The local path weights only need to describe compatible ordinary
draws. The final comparison is on each individual skeleton outcome,
before any probability sum or averaging. -/
structure Paths (r : Frame M J X W p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W)
    (P : Z → ℝ) (H : Z → M × Bool → Finset X) (A : Z → MarkerEvent (M × Bool) X)
    (coef : ℝ) (address : (Slot J p q → O) → Z) where
  choices : Slot J p q → Finset O
  localMass : Slot J p q → O → ℝ
  enough : ∀ i, paths r e σ w y i ≤ ∑ v ∈ choices i, localMass i v
  atoms : ∀ c, (∀ i, c i ∈ choices i) →
    ∏ i, localMass i (c i) ≤ coef * P (address c)
  stock : ∀ c, (∀ i, c i ∈ choices i) →
    observed r y (H (address c)) (A (address c))

omit [Fintype Z] in
theorem paths_lower {r : Frame M J X W p q} {e : Ends p q β D S}
    {σ : RowMap J β p q} {w : Slot J p q → D × S} {y : X → W}
    {P : Z → ℝ} {H : Z → M × Bool → Finset X} {A : Z → MarkerEvent (M × Bool) X}
    {coef : ℝ} {address : (Slot J p q → O) → Z}
    (nn : ∀ z, 0 ≤ P z) (hc : 0 ≤ coef)
    (h : r.allowed e σ w y) (t : Paths r e σ w y P H A coef address) :
    r.weight e σ w y ≤ ∑ c, coef * pay P H A (address c) := by
  have m : 0 ≤ markers r y := prod_nonneg fun _ _ => marker_nonneg _ _ _
  rw [split_weight r e σ w h]
  refine (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => paths_nn r e σ w y i) (fun i _ => t.enough i)) m).trans ?_
  rw [prod_univ_sum t.choices t.localMass,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (Fintype.piFinset t.choices))
    (fun c _ _ => mul_nonneg hc (pay_nn H A nn (address c))))
  apply sum_le_sum
  intro c hc'
  have good := Fintype.mem_piFinset.mp hc'
  rw [pay,exact_marker r e σ w h _ _ (t.stock c good),← mul_assoc,mul_comm (markers r y)]
  exact mul_le_mul_of_nonneg_right (t.atoms c good) m

#print axioms pay_nn
#print axioms paths_lower
end
end Reversal
