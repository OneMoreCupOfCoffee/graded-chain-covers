import DeckShift

/-!
The slot orientation is determined before the ticket is drawn. The
same two signed endpoints that the ordinary shift uses realize the
rank-affine vector. Choose the unsigned affine coefficients once per
deck and cut, so they do not depend on the request or scale.
-/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {P X β S : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}

def rankF (rank : P → ℕ) (a : Fin r) (x : W r P) : ℝ := rank (x.val a)

def constant (A : Deck rank r) (a : Fin r) : ℝ := (A.dual a).1.choose

def slope (A : Deck rank r) (a : Fin r) : Fin r → ℝ :=
  (A.dual a).1.choose_spec.choose

theorem unsigned (A : Deck rank r) (a : Fin r) (x : W r P) :
    A.d a x = constant A a + ∑ k, slope A a k * rankF rank k x :=
  (A.dual a).1.choose_spec.choose_spec x

variable (u : Request X (W r P) (Fin r) β (Fin A.D) S K) (θ : ℝ)

def vector (j : Fin u.L.p) (x : W r P) : ℝ :=
  A.move (moved u j).1 (up u j) θ x

def combined (x : W r P) : ℝ := ∑ j, vector u θ j x

def coef (k : Fin r) : ℝ :=
  ∑ j, (if up u j then θ else -θ) * slope A (moved u j).1 k

def intercept : ℝ :=
  ∑ j, (if up u j then θ else -θ) * constant A (moved u j).1

theorem signed_distinct (j : Fin u.L.p) (d : Fin A.D) :
    destination u j d ≠ source u j d :=
  A.endpoints _ _ _

theorem signed_project (j : Fin u.L.p) (y : W r P → ℝ) :
    proj (vector u θ j) y =
      avg univ (fun d => θ * (y (destination u j d) - y (source u j d))) := by
  rw [avg,card_univ,Fintype.card_fin]
  exact A.project (moved u j).1 (up u j) θ y

theorem signed_total (x : W r P) :
    combined u θ x = ∑ j, vector u θ j x := rfl

theorem signed_affine (x : W r P) :
    combined u θ x = intercept u θ + ∑ a, coef u θ a * rankF rank a x := by
  simp only [combined,vector,move,unsigned,mul_add,mul_sum,sum_add_distrib,
    intercept,coef,sum_mul,mul_assoc]
  exact congrArg (_ + ·) sum_comm

theorem signed_zero : ∑ x, combined u θ x = 0 := by
  unfold combined
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [show (∑ x, vector u θ j x) = (if up u j then θ else -θ) *
    ∑ x, A.d (moved u j).1 x from (mul_sum _ _ _).symm,
    (A.dual _).2.1,mul_zero]

theorem residual_zero (rows : Finset β) (U : β → W r P → ℝ) (γ : ℝ)
    (balanced : ∀ i ∈ rows, ∑ x, U i x = 0) :
    ∑ x, residual rows U (combined u θ) γ x = 0 := by
  simp only [Reversal.residual,sum_add_distrib,← mul_sum,signed_zero,mul_zero,add_zero]
  rw [sum_comm]
  exact sum_eq_zero balanced

/-- Count crossed slots with sign. Upward crossings give a negative
rank change in the reversed experiment. -/
def crossings (a : Fin r) : ℝ :=
  ∑ j, if (moved u j).1 = a then (if up u j then (1:ℝ) else -1) else 0

theorem signed_moment (a : Fin r) :
    proj (rankF rank a) (combined u θ) = -θ * crossings u a := by
  have turn : proj (rankF rank a) (combined u θ) = proj (combined u θ) (rankF rank a) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [turn,← sum_proj _ _ _ (signed_total u θ),crossings,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show proj (vector u θ j) (rankF rank a) =
    (if up u j then θ else -θ) * (if (moved u j).1 = a then -1 else 0) from
      A.rank_moment (moved u j).1 (up u j) θ a]
  by_cases h : (moved u j).1 = a <;> cases up u j <;> simp [h]

theorem residual_moment (rows : Finset β) (U : β → W r P → ℝ) (γ : ℝ) (a : Fin r) :
    proj (rankF rank a) (residual rows U (combined u θ) γ) =
      (∑ i ∈ rows, proj (rankF rank a) (U i)) - γ * θ * crossings u a := by
  have eq : proj (rankF rank a) (residual rows U (combined u θ) γ) =
      (∑ i ∈ rows, proj (rankF rank a) (U i)) + γ * proj (rankF rank a) (combined u θ) := by
    simp only [proj,Reversal.residual,mul_add,sum_add_distrib,mul_sum]
    exact congrArg₂ (· + ·) sum_comm (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  rw [eq,signed_moment]
  ring

#print axioms unsigned
#print axioms signed_distinct
#print axioms signed_project
#print axioms signed_total
#print axioms signed_affine
#print axioms signed_zero
#print axioms residual_zero
#print axioms signed_moment
#print axioms residual_moment
end
end Tickets.Deck.Space
