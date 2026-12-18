import DeckAffineBounds

/-! The same measured rank residual controls every ticket column
mean. No separate assumption about signed linear projections is needed. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {P X β S : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}

def linearCap (A : Deck rank r) (K N : ℕ) (γ θ : ℝ) (τ : Fin r → ℝ) : ℝ :=
  |θ| * (∑ k, ∑ a, |slope A k a| * (τ a + |γ * θ| * K)) / N

variable (u : Request X (W r P) (Fin r) β (Fin A.D) S K)
  (θ : ℝ) (rows : Finset β) (U : β → W r P → ℝ) (γ : ℝ) (τ : Fin r → ℝ)

theorem vector_linear (j : Fin u.L.p) (y : W r P → ℝ) (zero : ∑ x, y x = 0) :
    proj (vector u θ j) y = (if up u j then θ else -θ) *
      (∑ a, slope A (moved u j).1 a * proj (rankF rank a) y) := by
  simp only [proj,vector,move,unsigned,mul_assoc,← mul_sum]
  apply congrArg ((if up u j then θ else -θ) * ·)
  simp only [add_mul,sum_add_distrib]
  rw [← mul_sum,zero,mul_zero,zero_add]
  simp only [sum_mul,mul_assoc,mul_sum]
  exact sum_comm

theorem vector_sum (balanced : ∀ i ∈ rows, ∑ x, U i x = 0) (j : Fin u.L.p) :
    (∑ i ∈ rows, proj (vector u θ j) (U i)) = (if up u j then θ else -θ) *
      (∑ a, slope A (moved u j).1 a * ∑ i ∈ rows, proj (rankF rank a) (U i)) := by
  rw [sum_congr rfl (fun i hi => vector_linear u θ j (U i) (balanced i hi)),
    ← mul_sum,sum_comm]
  simp only [mul_sum]

theorem rank_sum_bound (a : Fin r) (h :
    |(∑ i ∈ rows, proj (rankF rank a) (U i)) - γ * θ * crossings u a| ≤ τ a) :
    |∑ i ∈ rows, proj (rankF rank a) (U i)| ≤ τ a + |γ * θ| * K := by
  let v := ∑ i ∈ rows, proj (rankF rank a) (U i)
  let w := γ * θ * crossings u a
  have le : |w| ≤ |γ * θ| * K := by
    unfold w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (crossing_bound u a) (abs_nonneg _)
  calc
    _ = |v-w+w| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le (v-w) w).trans (add_le_add h le)

theorem signed_linear (balanced : ∀ i ∈ rows, ∑ x, U i x = 0)
    (hres : ∀ a, |(∑ i ∈ rows, proj (rankF rank a) (U i)) -
      γ * θ * crossings u a| ≤ τ a) (j : Fin u.L.p) :
    |avg rows (fun i => proj (vector u θ j) (U i))| ≤ linearCap A K rows.card γ θ τ := by
  have bound := fun a => rank_sum_bound u θ rows U γ τ a (hres a)
  have nn (a : Fin r) : 0 ≤ τ a + |γ * θ| * K := (abs_nonneg _).trans (bound a)
  have scale : |if up u j then θ else -θ| = |θ| := by split <;> simp
  rw [linearCap,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg rows.card : (0:ℝ) ≤ rows.card),
    vector_sum u θ rows U balanced j,abs_mul,scale]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (single_le_sum (fun k _ =>
    sum_nonneg fun a _ => mul_nonneg (abs_nonneg (slope A k a)) (nn a))
    (mem_univ (moved u j).1))
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound a) (abs_nonneg _)

#print axioms vector_linear
#print axioms vector_sum
#print axioms rank_sum_bound
#print axioms signed_linear
end
end Tickets.Deck.Space
