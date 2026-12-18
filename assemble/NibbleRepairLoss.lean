import NibbleRepairTrim
import NibbleRepairDegree

/-! Summing the losses on incidences gives a bound by the total
absolute degree discrepancy before trimming. -/
noncomputable section
namespace Dasef.Nibble.Repair
open Finset
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V)
    (Y : Finset V) (a : E → ℝ)

theorem trim_loss (hn : ∀ i, 0 ≤ a i) :
    (∑ i, (a i - trim B a i)) ≤ ∑ v, |error B Y a v| := by
  let f (v : V) := factor (deg B a v)
  calc
    _ ≤ ∑ i, (∑ v ∈ B i, (1 - f v)) * a i := by
      refine sum_le_sum fun i _ => ?_
      have h := edge_loss f (fun _ => factor_nonneg _) (fun _ => factor_le _) (B i)
      simpa only [sub_mul,one_mul,f,trim] using mul_le_mul_of_nonneg_right h (hn i)
    _ = ∑ v, (1 - f v) * deg B a v := (degree_sum B a (fun v => 1 - f v)).symm
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      exact factor_loss (deg B a v) (if v ∈ Y then 1 else 0) (by split <;> norm_num)

def deficit (v : V) := (if v ∈ Y then 1 else 0) - deg B (trim B a) v

omit [Fintype V] in
theorem deficit_nonneg (hn : ∀ i, 0 ≤ a i) (ha : ∀ i, 0 < a i → B i ⊆ Y)
    (v : V) : 0 ≤ deficit B Y a v :=
  sub_nonneg.mpr (trim_unit B a Y hn ha v)

theorem deficit_sum {s : ℕ} (hn : ∀ i, 0 ≤ a i) (hsize : ∀ i, (B i).card ≤ s) :
    (∑ v, deficit B Y a v) ≤ ((s:ℝ)+1) * ∑ v, |error B Y a v| := by
  rw [add_mul,one_mul]
  calc
    _ ≤ ∑ v, ((deg B a v - deg B (trim B a) v) + |error B Y a v|) := by
      refine sum_le_sum fun v _ => ?_
      have h := neg_le_abs (error B Y a v)
      unfold error at h
      unfold deficit error
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (le_trans (degree_drop B a (trim B a) hsize (trim_le B a hn))
        (mul_le_mul_of_nonneg_left (trim_loss B Y a hn) (Nat.cast_nonneg s))) le_rfl

#print axioms trim_loss
#print axioms deficit_nonneg
#print axioms deficit_sum
end Dasef.Nibble.Repair
