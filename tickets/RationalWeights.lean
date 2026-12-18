import Minimal

/-! A rational-linear retraction fixes the law on its minimal support.
No claim that the retraction preserves positivity is required. -/
namespace Tickets
open Finset LocalFlags
open scoped Classical
noncomputable section
variable {X E : Type} [Fintype E] [DecidableEq X]

theorem rational_weights (lo hi : E → X) (d : X → ℝ)
    (rational : ∃ u : X → ℚ, ∀ x, (u x : ℝ) = d x)
    (law : Flux.Law lo hi d) :
    ∃ q : E → ℚ, (∀ e, 0 ≤ (q e : ℝ)) ∧ (∑ e, (q e : ℝ)) = 1 ∧
      ∀ x, d x = ∑ e, (q e : ℝ) * Flux.edge lo hi e x := by
  let A := fun p : E → ℝ => (∑ e, p e) = 1 ∧ ∀ x, d x = ∑ e, p e * Flux.edge lo hi e x
  have linear : ∀ p q, A p → A q → ∀ t : ℝ, A (fun e => p e+t*(q e-p e)) := by
    intro p q hp hq t
    constructor
    · rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hp.1,hq.1]
      ring
    intro x
    simp only [add_mul,mul_assoc,sub_mul,sum_add_distrib,← mul_sum,sum_sub_distrib]
    rw [← hp.2 x,← hq.2 x]
    ring
  obtain ⟨p,nn,hp,unique⟩ := sparse_unique A linear (fun _ h => h.1) law
  obtain ⟨T,id1,range⟩ := rational_retraction
  obtain ⟨u,hu⟩ := rational
  have fix (x : X) : T (d x) = d x := by
    rw [← hu x,← Rat.smul_one_eq_cast,map_smul,id1]
  have edge (x : X) (e : E) : T (p e * Flux.edge lo hi e x) =
      T (p e) * Flux.edge lo hi e x := by
    simp only [Flux.edge,mul_sub,mul_ite,mul_one,mul_zero,map_sub]
    split <;> split <;> simp
  have ha : A (fun e => T (p e)) := by
    constructor
    · rw [← map_sum,hp.1,id1]
    intro x
    have eq := congrArg T (hp.2 x)
    simpa only [fix,map_sum,edge] using eq
  have ident := unique _ ha (fun e eq => by rw [eq,map_zero])
  choose q hq using fun e => range (p e)
  have h (e : E) : (q e : ℝ) = p e := (hq e).symm.trans (congrFun ident e).symm
  exact ⟨q,by simpa only [h] using nn,by simpa only [h] using hp.1,
    by simpa only [h] using hp.2⟩

#print axioms rational_weights
end
end Tickets
