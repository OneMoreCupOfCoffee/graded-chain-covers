import NibbleBase

/-! Add a specified nonnegative mass to one singleton per vertex in
the original edge inventory. Pair masses on distinct vertices stay fixed. -/
noncomputable section
namespace Dasef.Nibble.Repair
open Finset
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V)
    (p : V → E) (u : E → ℝ) (d : V → ℝ)

def supply (i : E) := u i + ∑ v, if p v = i then d v else 0

theorem dot (g : E → ℝ) :
    (∑ i, g i * supply p u d i) = (∑ i, g i * u i) + (∑ v, g (p v) * d v) := by
  simp only [supply,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp [mul_ite]

theorem supply_sum : (∑ i, supply p u d i) = (∑ i, u i) + ∑ v, d v := by
  simpa only [one_mul] using dot p u d (fun _ => 1)

omit [Fintype E] in
theorem supply_nonneg (hu : ∀ i, 0 ≤ u i) (hd : ∀ v, 0 ≤ d v) (i : E) :
    0 ≤ supply p u d i := by
  refine add_nonneg (hu i) (sum_nonneg fun v _ => ?_)
  split
  · exact hd v
  · exact le_rfl

variable (hs : ∀ v, B (p v) = {v})

include hs in
theorem supply_deg (x : V) : deg B (supply p u d) x = deg B u x + d x := by
  simpa [deg,hs,ite_mul] using dot p u d (fun i => if x ∈ B i then 1 else 0)

include hs in
theorem supply_pair (x y : V) (h : x ≠ y) :
    pair B (supply p u d) x y = pair B u x y := by
  have hx (v : V) : ¬ (x ∈ B (p v) ∧ y ∈ B (p v)) := by
    rw [hs,mem_singleton,mem_singleton]
    exact fun e => h (e.1.trans e.2.symm)
  simpa only [pair,ite_mul,one_mul,zero_mul,hx,ite_false,sum_const_zero,add_zero] using
    dot p u d (fun i => if x ∈ B i ∧ y ∈ B i then 1 else 0)

omit [Fintype V] in
theorem inside (Y : Finset V) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ v, deg B u v = if v ∈ Y then 1 else 0)
    (i : E) (hi : 0 < u i) : B i ⊆ Y := by
  intro v hv
  have h : u i ≤ deg B u v := by
    unfold deg
    have hn (j : E) (_ : j ∈ univ) : 0 ≤ if v ∈ B j then u j else 0 := by
      split
      · exact h0 j
      · exact le_rfl
    simpa only [hv,ite_true] using single_le_sum hn (mem_univ i)
  by_contra hn
  rw [h1,ite_eq_right hn] at h
  exact hi.not_ge h

#print axioms dot
#print axioms supply_sum
#print axioms supply_nonneg
#print axioms supply_deg
#print axioms supply_pair
#print axioms inside
end Dasef.Nibble.Repair
