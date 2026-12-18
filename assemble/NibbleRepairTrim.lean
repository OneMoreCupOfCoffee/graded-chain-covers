import NibbleRepairProducts

/-! Multiplying by all incident factors caps every vertex degree,
preserves the support and cannot increase the weight on a pair. -/
noncomputable section
namespace Dasef.Nibble.Repair
open Finset
open scoped Classical
variable {E V : Type} [Fintype E] (B : E → Finset V) (a : E → ℝ)

def trim (i : E) := (∏ v ∈ B i, factor (deg B a v)) * a i

theorem trim_nonneg (hn : ∀ i, 0 ≤ a i) (i : E) : 0 ≤ trim B a i :=
  mul_nonneg (prod_nonneg fun _ _ => factor_nonneg _) (hn i)

theorem trim_le (hn : ∀ i, 0 ≤ a i) (i : E) : trim B a i ≤ a i :=
  mul_le_of_le_one_left (hn i)
    (prod_le_one₀ (fun _ _ => factor_nonneg _) (fun _ _ => factor_le _))

theorem trim_deg (hn : ∀ i, 0 ≤ a i) (v : V) : deg B (trim B a) v ≤ 1 := by
  refine le_trans ?_ (capped (deg B a v))
  rw [deg,deg,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hv : v ∈ B i
  · rw [ite_eq_left hv,ite_eq_left hv]
    apply mul_le_mul_of_nonneg_right _ (hn i)
    exact edge_le (fun u => factor (deg B a u)) (fun _ => factor_nonneg _)
      (fun _ => factor_le _) (B i) v hv
  · simp [hv]

theorem trim_unit (Y : Finset V) (hn : ∀ i, 0 ≤ a i)
    (ha : ∀ i, 0 < a i → B i ⊆ Y) (v : V) :
    deg B (trim B a) v ≤ if v ∈ Y then 1 else 0 := by
  by_cases hv : v ∈ Y
  · rw [ite_eq_left hv]
    exact trim_deg B a hn v
  · rw [ite_eq_right hv]
    refine sum_nonpos fun i _ => ?_
    split
    · next h => exact (trim_le B a hn i).trans (le_of_not_gt (fun hi => hv (ha i hi h)))
    · exact le_rfl

theorem trim_pair (hn : ∀ i, 0 ≤ a i) (x y : V) :
    pair B (trim B a) x y ≤ pair B a x y := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact trim_le B a hn i
  · exact le_rfl

#print axioms trim_nonneg
#print axioms trim_le
#print axioms trim_deg
#print axioms trim_unit
#print axioms trim_pair
end Dasef.Nibble.Repair
