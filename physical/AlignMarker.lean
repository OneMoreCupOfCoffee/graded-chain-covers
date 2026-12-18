import AlignChange

/-! Group all visits to a marker row at once. The sign is taken from
the physical source letter rather than from the inverse frame. -/
namespace Reversal.Stock
open Finset Walk Experiment
open scoped Classical
noncomputable section
variable {J H : Type} [AddCommGroup H] [Fintype J] [Fintype H] {K : ℕ}

theorem marker_sum (τ : J → ℤ → H) (c : Address J K) (j : J) :
    (∑ m, rowSteps τ c m • (if sourceBand c m then stamp m else -stamp m)) j =
      (∑ m, visits (τ j) (c j).val m • (if 0 ≤ (c j).val then (-1:ℤ) else 1),
       ∑ m, visits (τ j) (c j).val m • (if 0 ≤ (c j).val then -m else m)) := by
  rw [Fintype.sum_prod_type,Finset.sum_apply,sum_eq_single j]
  · rw [Finset.sum_apply]
    apply Prod.ext
    · rw [Prod.fst_sum]
      by_cases sign : 0 ≤ (c j).val <;>
        simp [rowSteps,sourceBand,direction,stamp,sign]
    rw [Prod.snd_sum]
    by_cases sign : 0 ≤ (c j).val <;>
      simp [rowSteps,sourceBand,direction,stamp,sign]
  · intro k _ ne
    rw [Finset.sum_apply]
    by_cases sign : 0 ≤ (c k).val <;>
      simp [sourceBand,direction,stamp,ne,sign]
  exact fun h => (h (mem_univ j)).elim

#print axioms marker_sum
end
end Reversal.Stock
