import NibbleIntegral

/-! Extend the inventory of outcomes by zero-weight placeholders.
A unit fractional degree is obtained by scaling the given outcome law. -/
noncomputable section
namespace Dasef.Nibble.Lift
open Finset
open scoped Classical
variable {Ω V : Type} [Fintype Ω] [Fintype V] {s : ℕ} {D κ : ℝ}
    {μ : Ω → ℝ} {I : Ω → V → Prop}

def edge (I : Ω → V → Prop) : Ω ⊕ V → Finset V
  | .inl o => univ.filter (I o)
  | .inr v => {v}

def weight (V : Type) (D : ℝ) (μ : Ω → ℝ) : Ω ⊕ V → ℝ
  | .inl o => D * μ o
  | .inr _ => 0

theorem scaled (I : Ω → V → Prop) (D : ℝ) (μ : Ω → ℝ) (v : V) :
    deg (edge I) (weight V D μ) v = D * Joint.chance μ (fun o => I o v) := by
  simp [deg,edge,weight,Fintype.sum_sum_type,Joint.chance,mul_sum,mul_ite]

theorem two (I : Ω → V → Prop) (D : ℝ) (μ : Ω → ℝ) (u v : V) :
    pair (edge I) (weight V D μ) u v = D * Joint.chance μ (fun o => I o u ∧ I o v) := by
  simp [pair,edge,weight,Fintype.sum_sum_type,Joint.chance,mul_sum,mul_ite]

theorem total (h : Joint.Fractional s D κ μ I) : ∑ i, weight V D μ i = D := by
  simp [Fintype.sum_sum_type,weight,← mul_sum,h.norm]

theorem regular (h : Joint.Fractional s D κ μ I) :
    Regular (edge I) univ (weight V D μ) κ := by
  refine ⟨?_,fun i _ => subset_univ (edge I i),?_,?_⟩
  · rintro (o|v)
    · exact mul_nonneg h.pos.le (h.nonneg o)
    · exact le_rfl
  · intro v
    rw [scaled,h.single,one_div,mul_inv_cancel₀ h.pos.ne',ite_eq_left (mem_univ v)]
  · intro u v hu
    rw [two]
    refine (mul_le_mul_of_nonneg_left (h.pair u v hu) h.pos.le).trans_eq ?_
    rw [one_div,mul_left_comm,mul_inv_cancel₀ h.pos.ne',mul_one]

theorem size (h : Joint.Fractional s D κ μ I) (i : Ω ⊕ V) : (edge I i).card ≤ s + 1 := by
  cases i with
  | inl o => exact (h.size o).trans (Nat.le_succ _)
  | inr v => simp [edge]

#print axioms scaled
#print axioms two
#print axioms total
#print axioms regular
#print axioms size
end Dasef.Nibble.Lift
