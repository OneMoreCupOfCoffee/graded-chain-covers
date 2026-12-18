import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
A chain can contain at most one observation with specified rank totals
away from a chosen cut and a score at that cut in a fixed half-open
interval of width one. Only comparisons at corresponding cuts are used.
The base partial order itself need not be finite.
-/
namespace Bins

universe u
variable {P : Type u} {n r : ℕ}

def total (rk : P → ℤ) (z : Fin n → P) : ℤ := ∑ i, rk (z i)

noncomputable def score (rk : P → ℤ) (j : Fin r) (h : (Fin r → P) → ℝ)
    (ε : ℝ) (x : Fin r → Fin n → P) : ℝ :=
  (total rk (x j) : ℝ) + ε * ∑ i, h (fun l => x l i)

variable [PartialOrder P]

/-- Only one entry of a site's history is varied at a time. -/
def MonoAt (j : Fin r) (h : (Fin r → P) → ℝ) : Prop :=
  ∀ a b, (∀ l, l ≠ j → a l = b l) → a j ≤ b j → h a ≤ h b

variable {rk : P → ℤ} {j : Fin r} {h : (Fin r → P) → ℝ} {ε : ℝ}
    {x y : Fin r → Fin n → P}

theorem total_lt (hr : StrictMono rk) {z w : Fin n → P}
    (le : z ≤ w) (ne : z ≠ w) : total rk z < total rk w := by
  apply Finset.sum_lt_sum
  · exact fun i _ => hr.monotone (le i)
  · have ex : ∃ i, z i ≠ w i := by
      by_contra no
      apply ne
      funext i
      by_contra e
      exact no ⟨i, e⟩
    obtain ⟨i, hi⟩ := ex
    exact ⟨i, Finset.mem_univ i, hr (lt_of_le_of_ne (le i) hi)⟩

/-- Integrality gives a gap of one. A monotone term with nonnegative coefficient
cannot reduce that gap when the other cuts agree. -/
theorem score_step (hr : StrictMono rk) (hh : MonoAt j h) (he : 0 ≤ ε)
    (away : ∀ l, l ≠ j → x l = y l) (le : x j ≤ y j) (ne : x j ≠ y j) :
    score rk j h ε x + 1 ≤ score rk j h ε y := by
  have hz : total rk (x j) + 1 ≤ total rk (y j) := total_lt hr le ne
  have hz' : (total rk (x j) : ℝ) + 1 ≤ (total rk (y j) : ℝ) := by exact_mod_cast hz
  have hm : (∑ i, h (fun l => x l i)) ≤ ∑ i, h (fun l => y l i) := by
    apply Finset.sum_le_sum
    intro i _
    exact hh _ _ (fun l hl => congrFun (away l hl) i) (le i)
  unfold score
  rw [add_right_comm]
  exact add_le_add hz' (mul_le_mul_of_nonneg_left hm he)

/-- This form requires only the comparisons forced at corresponding
cuts by a common chain. No monotonicity across different cuts is used. -/
theorem bin_unique (hr : StrictMono rk) (hh : MonoAt j h) (he : 0 ≤ ε)
    (cmp : ∀ l, x l ≤ y l ∨ y l ≤ x l)
    (ranks : ∀ l, l ≠ j → total rk (x l) = total rk (y l))
    (near : |score rk j h ε x - score rk j h ε y| < 1) : x = y := by
  have away : ∀ l, l ≠ j → x l = y l := by
    intro l hl
    by_contra ne
    rcases cmp l with le | le
    · exact (total_lt hr le ne).ne (ranks l hl)
    · exact (total_lt hr le (Ne.symm ne)).ne (ranks l hl).symm
  funext l
  by_cases e : l = j
  · subst l
    by_contra ne
    obtain ⟨low, high⟩ := abs_lt.mp near
    rcases cmp j with le | le
    · linarith only [low, score_step hr hh he away le ne]
    · have rev : ∀ l, l ≠ j → y l = x l := fun l hl => (away l hl).symm
      linarith only [high, score_step hr hh he rev le (Ne.symm ne)]
  · exact away l e

/-- A common chain compares the states at every pair of cuts. -/
theorem chain_bin_unique (hr : StrictMono rk) (hh : MonoAt j h) (he : 0 ≤ ε)
    (chain : ∀ l m, x l ≤ y m ∨ y m ≤ x l)
    (ranks : ∀ l, l ≠ j → total rk (x l) = total rk (y l))
    (near : |score rk j h ε x - score rk j h ε y| < 1) : x = y :=
  bin_unique hr hh he (fun l => chain l l) ranks near

/-- Endpoint convention for the rank bin. Its lower boundary is
included and its upper boundary is excluded. -/
theorem half_open_unique (hr : StrictMono rk) (hh : MonoAt j h) (he : 0 ≤ ε)
    (cmp : ∀ l, x l ≤ y l ∨ y l ≤ x l)
    (ranks : ∀ l, l ≠ j → total rk (x l) = total rk (y l))
    (a : ℝ) (hx : a ≤ score rk j h ε x ∧ score rk j h ε x < a + 1)
    (hy : a ≤ score rk j h ε y ∧ score rk j h ε y < a + 1) : x = y := by
  apply bin_unique hr hh he cmp ranks
  exact abs_lt.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hy.1, hx.2]⟩

#print axioms total_lt
#print axioms score_step
#print axioms bin_unique
#print axioms chain_bin_unique
#print axioms half_open_unique

end Bins
