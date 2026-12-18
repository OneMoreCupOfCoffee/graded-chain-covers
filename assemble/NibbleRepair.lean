import NibbleRepairLoss
import NibbleRepairSupply

/-! Restore exact unit degrees on the surviving vertices using the
original edge inventory with one singleton available per vertex. -/
noncomputable section
namespace Dasef.Nibble
open Finset Repair
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V]

theorem repair (B : E → Finset V) (Y : Finset V) (a : E → ℝ) {s : ℕ} {κ : ℝ}
    (hn : ∀ i, 0 ≤ a i) (hsize : ∀ i, (B i).card ≤ s)
    (hsing : ∀ v, ∃ i, B i = {v}) (ha : ∀ i, 0 < a i → B i ⊆ Y)
    (hp : ∀ u v, u ≠ v → pair B a u v ≤ κ) :
    ∃ b, Regular B Y b κ ∧
      (∑ i, b i) ≤ (∑ i, a i) + ((s:ℝ)+1) * ∑ v, |error B Y a v| := by
  choose p hs using hsing
  let u := trim B a
  let d := deficit B Y a
  let b := supply p u d
  have hb : ∀ i, 0 ≤ b i :=
    supply_nonneg p u d (trim_nonneg B a hn) (deficit_nonneg B Y a hn ha)
  have he (v : V) : deg B b v = if v ∈ Y then 1 else 0 := by
    rw [show b = supply p u d from rfl,supply_deg B p u d hs v]
    change deg B u v + ((if v ∈ Y then 1 else 0) - deg B u v) = _
    rw [add_comm,sub_add_cancel]
  refine ⟨b,⟨hb,inside B b Y hb he,he,?_⟩,?_⟩
  · intro x y h
    rw [show b = supply p u d from rfl,supply_pair B p u d hs x y h]
    exact (trim_pair B a hn x y).trans (hp x y h)
  · rw [show b = supply p u d from rfl,supply_sum p u d]
    exact add_le_add (sum_le_sum fun i _ => trim_le B a hn i) (deficit_sum B Y a hn hsize)

#print axioms repair
end Dasef.Nibble
