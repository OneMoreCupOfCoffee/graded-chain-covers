import UniformCost

/-! Once a contraction is available at each positive tolerance, a
single coarse bound controls all smaller powers. The strict-flag
minimum and the stronger tagged cost then have the same leading term. -/
namespace Tickets.Deck.Space
open Finset
open scoped Classical
noncomputable section

theorem limit {P : Type} [PartialOrder P] [Fintype P] [Nonempty P] {r : ℕ}
    (rank : P → ℕ) (hrank : StrictMono rank)
    (h : ∀ e : ℝ, 0 < e → e ≤ 1/2 → contracts rank r e) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      0 < peak rank r X ∧ (peak rank r X : ℝ) ≤ History.minimum r (X → P) ∧
      (History.minimum r (X → P) : ℝ) ≤ allCost P X r ∧
      (allCost P X r : ℝ) ≤ (1+ε)*peak rank r X := by
  obtain ⟨C,six,bound⟩ := uniform (h (1/2) (by norm_num) le_rfl)
  intro ε pos
  have den : 0 < 4 + C := by linarith
  let e := min (1/2 : ℝ) (ε / (4 + C))
  have ep : 0 < e := lt_min (by norm_num) (div_pos pos den)
  have small : e * (4 + C) ≤ ε := (le_div_iff₀ den).mp (min_le_right _ _)
  obtain ⟨N,step⟩ := h e ep (min_le_left _ _)
  refine ⟨N,?_⟩
  intro X _ ge
  obtain ⟨peakpos,Z,_,_,recurrence⟩ := step X ge
  have strict : StrictMono (total rank (X:=X)) := by
    intro x y lt
    obtain ⟨le,i,hi⟩ := Pi.lt_def.mp lt
    exact sum_lt_sum (fun j _ => hrank.monotone (le j)) ⟨i,mem_univ _,hrank hi⟩
  obtain ⟨floor,inner⟩ := History.sandwich strict r
  refine ⟨peakpos,floor.trans inner,Nat.cast_le.mpr (untag P X r),?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr peakpos : 0 < (peak rank r X : ℝ))).mp
  refine recurrence.trans ?_
  linarith [mul_le_mul_of_nonneg_left (bound Z) ep.le]

#print axioms limit
end
end Tickets.Deck.Space
