import UniformTickets

/-! Entrywise reversal is a legal cover step with its sign chosen by
the band. Test against any vector, formula for formula. -/
namespace Tickets
open Finset LocalFlags
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ} {rank : P → ℕ}

omit [Fintype P] in
theorem project_inc {j : Fin r} [Fintype (W r P)] (e : Step P j) (y : W r P → ℝ) :
    (∑ x, inc e x * y x) = y e.val.1 - y e.val.2 := by
  simp [inc,Flux.edge,sub_mul,ite_mul,sum_sub_distrib]

namespace Deck
variable (A : Deck rank r)

def src (j : Fin r) (up : Bool) (t : Fin A.D) :=
  if up then (A.draw j t).val.2 else (A.draw j t).val.1

def dst (j : Fin r) (up : Bool) (t : Fin A.D) :=
  if up then (A.draw j t).val.1 else (A.draw j t).val.2

def move (j : Fin r) (up : Bool) (θ : ℝ) (x : W r P) :=
  (if up then θ else -θ) * A.d j x

theorem endpoints (j : Fin r) (up : Bool) (t : Fin A.D) :
    A.dst j up t ≠ A.src j up t := by
  have ne : (A.draw j t).val.1 ≠ (A.draw j t).val.2 := by
    intro eq
    have lt := (A.draw j t).property.2.1
    rw [eq] at lt
    exact lt_irrefl _ lt
  cases up
  · exact ne.symm
  exact ne

theorem raw_project (j : Fin r) (y : W r P → ℝ) :
    (∑ x, A.d j x * y x) =
      (∑ t, (y (A.draw j t).val.1 - y (A.draw j t).val.2)) / A.D := by
  simp only [A.uniform,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp_rw [project_inc]

theorem project (j : Fin r) (up : Bool) (θ : ℝ) (y : W r P → ℝ) :
    (∑ x, A.move j up θ x * y x) =
      (∑ t, θ * (y (A.dst j up t) - y (A.src j up t))) / A.D := by
  simp only [move,mul_assoc,← mul_sum,A.raw_project,← mul_div_assoc]
  cases up
  · simp only [dst,src,ite_false,Bool.false_eq_true,neg_mul,← mul_neg,
      ← sum_neg_distrib,neg_sub]
  rfl

theorem affine (j : Fin r) (up : Bool) (θ : ℝ) :
    Affine (fun x => (rank x:ℝ)) (A.move j up θ) := by
  obtain ⟨c,b,expr⟩ := (A.dual j).1
  let k := if up then θ else -θ
  refine ⟨k*c,fun i => k*b i,fun x => ?_⟩
  simp only [move,k,expr,mul_add,mul_sum,mul_assoc]

theorem rank_moment (j : Fin r) (up : Bool) (θ : ℝ) (a : Fin r) :
    (∑ x, A.move j up θ x * (rank (x.val a):ℝ)) =
      (if up then θ else -θ) * (if j = a then -1 else 0) := by
  simp only [move,mul_assoc,← mul_sum,(A.dual j).2.2]

#print axioms Tickets.project_inc
#print axioms endpoints
#print axioms raw_project
#print axioms project
#print axioms affine
#print axioms rank_moment
end Deck
end
end Tickets
