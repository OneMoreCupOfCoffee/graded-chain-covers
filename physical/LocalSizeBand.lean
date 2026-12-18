import DeckShift
import TileSightData

/-!
Two stock inequalities make the inverse Boolean window valid at
every offset. Both the initial level and the maximizer lie in this
window. Moving to its initial level changes twice the high count
by at most twice its span, with either choice of sign.
-/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
namespace Piece.Ticket
variable {X W : Type} (b : Ticket X W) (t : X → W) {u : ℕ}

theorem stock_fits (low : b.span ≤ (b.low t).card) (high : b.span ≤ (b.high t).card)
    (offset : u ≤ b.span) : b.fits t u := by
  refine ⟨offset,offset.trans high,?_⟩
  rw [Window.valid,reversed]
  simp only [b.population]
  omega

theorem start_range :
    (b.reversed t u).base ≤ b.start (b.reversed t u) ∧
      b.start (b.reversed t u) ≤ (b.reversed t u).base + (b.reversed t u).span := by
  simp only [start,reversed]
  split <;> omega

theorem start_le (fit : b.fits t u) : b.start (b.reversed t u) ≤ (b.active t).card :=
  (b.start_range t).2.trans fit.2.2

theorem peak_le (fit : b.fits t u) : (b.reversed t u).peak ≤ (b.active t).card :=
  (mem_Icc.mp (b.reversed t u).peak_mem).2.trans fit.2.2

theorem start_peak :
    b.start (b.reversed t u) ≤ (b.reversed t u).peak + b.span ∧
      (b.reversed t u).peak ≤ b.start (b.reversed t u) + b.span := by
  obtain ⟨a,h⟩ := b.start_range (u := u) t
  obtain ⟨l,m⟩ := mem_Icc.mp (b.reversed t u).peak_mem
  exact ⟨h.trans (Nat.add_le_add_right l _),m.trans (Nat.add_le_add_right a _)⟩

theorem start_middle {η : ℝ} (fit : b.fits t u)
    (central : |2*((b.high t).card:ℝ) - (b.active t).card| + 2*b.span ≤
      η*(b.active t).card) :
    |2*(b.start (b.reversed t u):ℝ) - (b.active t).card| ≤ η*(b.active t).card := by
  obtain ⟨a,h⟩ := b.start_range (u := u) t
  obtain ⟨l,m⟩ := b.in_band t fit
  have plus : (b.start (b.reversed t u):ℝ) ≤ (b.high t).card + (b.span:ℝ) := by
    exact_mod_cast h.trans (Nat.add_le_add_right l _)
  have minus : ((b.high t).card:ℝ) ≤ b.start (b.reversed t u) + (b.span:ℝ) := by
    exact_mod_cast m.trans (Nat.add_le_add_right a _)
  obtain ⟨left,right⟩ := abs_le.mp (le_sub_iff_add_le.mpr central)
  exact abs_le.mpr ⟨by linarith only [minus,left],by linarith only [plus,right]⟩

#print axioms stock_fits
#print axioms start_range
#print axioms start_le
#print axioms peak_le
#print axioms start_peak
#print axioms start_middle
end Piece.Ticket

namespace Stock
variable {J H : Type} [Fintype J] [Fintype H] [AddCommGroup H] {K : ℕ}

theorem rowSteps_sum (α : J → ℤ → H) (c : Address J K) :
    ∑ m, rowSteps α c m = ∑ j, (c j).val.natAbs := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => visits_total (α j) (c j).val

theorem rowSteps_budget (α : J → ℤ → H) (c : Address J K) :
    ∑ m, rowSteps α c m ≤ Fintype.card J * K :=
  all_visits α (fun j => (c j).val) (fun j => (c j).property)

#print axioms rowSteps_sum
#print axioms rowSteps_budget
end Stock
end
end Reversal
