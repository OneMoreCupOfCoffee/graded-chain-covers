import StockVisit

/-! Both source lists in the initial word contain K+L available sites.
The estimate is uniform in which list the target uses and includes
rows where the target was reached with zero marker changes. -/
namespace Reversal.Stock
open Finset
open scoped Classical
noncomputable section
variable {K L : ℕ}

theorem reserve_arithmetic {A B n : ℕ} {scale δ : ℝ} (positive : 0 < scale)
    (small : δ ≤ 1/4) (large : (K:ℝ) + L ≤ scale/2)
    (near : |(B:ℝ)-scale| ≤ δ * scale) (steps : (n:ℝ) ≤ δ * scale)
    (kept : B ≤ A+n) : K+L ≤ A := by
  have q : δ * scale ≤ 1/4 * scale := mul_le_mul_of_nonneg_right small positive.le
  have saved : (B:ℝ) ≤ A+(n:ℝ) := by exact_mod_cast kept
  have h : (K:ℝ)+L ≤ A := by linarith only [q,saved,(abs_le.mp near).1,steps,large]
  exact_mod_cast h

namespace Region
variable {X M W J D S β : Type} [DecidableEq X] {p q : ℕ}
  {R : Region M X W} {r : Frame M J X W p q} {target y : X → W} {source : M → Bool}
  {e : Ends p q β D S} {σ : RowMap J β p q} {tag : Slot J p q → D × S}

theorem Fits.stock_counts (ok : R.Fits r target source) (hy : r.allowed e σ tag y) (m : M) :
    ((R.stocks y (m,source m)).card = r.steps m + (r.other m).card) ∧
    ((R.stocks y (m,!(source m))).card + r.steps m = (r.sites (.inl m)).card) := by
  have size : (r.read y (.inl m)).card = r.steps m := hy.2 (.inl m)
  have sub : r.read y (.inl m) ⊆ r.sites (.inl m) := filter_subset _ _
  rw [ok.source_stock hy.1 m,ok.opposite_stock hy.1 m,← size]
  exact ⟨card_union_of_disjoint (Disjoint.mono_left sub (r.separate m)),
    card_sdiff_add_card_eq_card sub⟩

theorem Fits.reserve_of_allowed [Fintype M] [Fintype J] {w n : ℕ} {δ η : ℝ}
    (ok : R.Fits r target source) (hy : r.allowed e σ tag y)
    (sizes : Sizes r.toBox w n δ η) (sd : δ ≤ 1/4)
    (large : ∀ m, (K:ℝ)+L ≤ sizes.scale m / 2) :
    ∀ i, K+L ≤ (R.stocks y i).card := by
  rintro ⟨m,b⟩
  obtain ⟨same,other⟩ := ok.stock_counts hy m
  by_cases eq : b = source m
  · subst b
    exact reserve_arithmetic (sizes.pos m) sd (large m) (sizes.lows m)
      (sizes.moves m) (by omega)
  have neq : b = !(source m) := by cases b <;> cases h : source m <;> simp_all only
    [Bool.not_true,Bool.not_false,not_true_eq_false]
  rw [neq]
  exact reserve_arithmetic (sizes.pos m) sd (large m) (sizes.highs m)
    (sizes.moves m) other.ge

theorem Fits.reserve_remaining [Fintype M] [Fintype J] {w n : ℕ} {δ η : ℝ}
    (ok : R.Fits r target source) (hy : r.allowed e σ tag y)
    (sizes : Sizes r.toBox w n δ η) (sd : δ ≤ 1/4)
    (large : ∀ m, (K:ℝ)+L ≤ sizes.scale m / 2) (ω : MarkerDraw (R.stocks y))
    (i : M × Bool) {a : ℕ} (ha : a ≤ K) :
    L ≤ (remaining (ω i) a).card := by
  have h := ok.reserve_of_allowed hy sizes sd large i
  have count := stock_size (ω i) (show a ≤ (R.stocks y i).card by omega)
  omega

#print axioms Reversal.Stock.reserve_arithmetic
#print axioms Fits.stock_counts
#print axioms Fits.reserve_of_allowed
#print axioms Fits.reserve_remaining
end Region
end
end Reversal.Stock
