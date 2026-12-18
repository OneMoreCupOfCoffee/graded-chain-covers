import StockProfile

/-! Coordinate-level nesting of marker letters across all signed bands.
Repeated visits and zero crossings use the two fixed ordered lists. -/
namespace Reversal.Stock
open Finset Walk
open scoped Classical
noncomputable section
variable {J G M W X : Type} {K : ℕ}

theorem visits_mono [AddCommGroup G] (α : ℤ → G) {s t : ℤ} (g : G)
    (same : (0 ≤ s ↔ 0 ≤ t)) (longer : s.natAbs ≤ t.natAbs) :
    visits α s g ≤ visits α t g := by
  apply card_le_card
  intro n hn
  obtain ⟨low,eq⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp low).trans_le longer),?_⟩
  simpa only [Walk.markerRow,Walk.place,same] using eq

theorem signed_order [AddCommGroup G] (α : J → ℤ → G)
    (c d : Address J K) (m : J × G) (le : (c m.1).val ≤ (d m.1).val) :
    (sourceBand c m = true ∧ sourceBand d m = true ∧ rowSteps α d m ≤ rowSteps α c m) ∨
    (sourceBand c m = true ∧ sourceBand d m = false) ∨
    (sourceBand c m = false ∧ sourceBand d m = false ∧ rowSteps α c m ≤ rowSteps α d m) := by
  by_cases up : 0 ≤ (c m.1).val
  · have next := up.trans le
    right; right
    refine ⟨by simp [sourceBand,direction,up],by simp [sourceBand,direction,next],?_⟩
    exact visits_mono _ _ (iff_of_true up next) (by omega)
  by_cases down : 0 ≤ (d m.1).val
  · exact Or.inr (Or.inl ⟨by simp [sourceBand,direction,up],
      by simp [sourceBand,direction,down]⟩)
  left
  refine ⟨by simp [sourceBand,direction,up],by simp [sourceBand,direction,down],?_⟩
  exact visits_mono _ _ (iff_of_false down up) (by omega)

namespace Region
variable [DecidableEq X]

theorem advance_order (R : Region M X W) (y : X → W) (ω : MarkerDraw (R.stocks y))
    (m : M) {b c : Bool} {s t : ℕ}
    (order : (b = true ∧ c = true ∧ t ≤ s) ∨ (b = true ∧ c = false) ∨
      (b = false ∧ c = false ∧ s ≤ t)) (x : X) :
    R.advance y ω m b s x = R.advance y ω m c t x ∨
    (R.advance y ω m b s x = R.letter m false ∧
     R.advance y ω m c t x = R.letter m true) := by
  by_cases inside : x ∈ R.sites m
  · have high : R.advance y ω m b s x = R.letter m true →
        R.advance y ω m c t x = R.letter m true := by
      intro h
      have mem := R.high_nested y ω m order ((R.stock_mem _ _ _ _).mpr ⟨inside,h⟩)
      exact ((R.stock_mem _ _ _ _).mp mem).2
    by_cases active : y x = R.letter m true ∨ y x = R.letter m false
    · have binary (a : Bool) (n : ℕ) :
          R.advance y ω m a n x = R.letter m true ∨ R.advance y ω m a n x = R.letter m false := by
        unfold advance
        split
        · cases a <;> simp
        exact active
      rcases binary b s with h|h
      · exact Or.inl (h.trans (high h).symm)
      rcases binary c t with k|k
      · exact Or.inr ⟨h,k⟩
      exact Or.inl (h.trans k.symm)
    have no (a : Bool) : x ∉ R.stocks y (m,a) := by
      rw [R.stock_mem]
      cases a <;> grind
    simp [advance,no]
  have no (a : Bool) : x ∉ R.stocks y (m,a) := by simp [R.stock_mem,inside]
  simp [advance,no]

variable [AddCommGroup G]
variable {R : Region (J × G) X W} {α : J → ℤ → G}
  {y u v : X → W} {c d : Address J K} {left right : Prop}
  {ω : MarkerDraw (R.stocks y)}

theorem cell_order (hu : (R.cellEvent u y α c left).hit ω)
    (hv : (R.cellEvent v y α d right).hit ω)
    (m : J × G) (le : (c m.1).val ≤ (d m.1).val) {x : X} (hx : x ∈ R.sites m) :
    u x = v x ∨ u x = R.letter m false ∧ v x = R.letter m true := by
  have l := ((R.cell_hit_iff u y α c left ω).mp hu).2.2 m x hx
  have r := ((R.cell_hit_iff v y α d right ω).mp hv).2.2 m x hx
  have cmp := R.advance_order y ω m (signed_order α c d m le) x
  rw [l,r] at cmp
  exact cmp

theorem cell_same (hu : (R.cellEvent u y α c left).hit ω)
    (hv : (R.cellEvent v y α c right).hit ω) (m : J × G) {x : X} (hx : x ∈ R.sites m) :
    u x = v x :=
  (((R.cell_hit_iff u y α c left ω).mp hu).2.2 m x hx).symm.trans
    (((R.cell_hit_iff v y α c right ω).mp hv).2.2 m x hx)

#print axioms Reversal.Stock.visits_mono
#print axioms Reversal.Stock.signed_order
#print axioms advance_order
#print axioms cell_order
#print axioms cell_same
end Region
end
end Reversal.Stock
