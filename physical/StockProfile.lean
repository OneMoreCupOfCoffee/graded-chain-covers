import StockReserve
import VisitedCells

/-! The visit code indexes travel directions. Actual marker stocks
index the initial letter, so promotion uses false and demotion true. -/
namespace Reversal.Stock
open Finset Walk
open scoped Classical
noncomputable section
variable {J G X W : Type} {K : ℕ}

def sourceBand (c : Address J K) (m : J × G) : Bool :=
  !(direction (c m.1).val)

def stockGroup (G : Type) [Fintype G] (p : J × Bool) : Finset ((J × G) × Bool) :=
  visitGroup G (p.1,!p.2)

variable [AddCommGroup G]

def rowSteps (α : J → ℤ → G) (c : Address J K) (m : J × G) : ℕ :=
  visits (α m.1) (c m.1).val m.2

theorem rowSteps_le (α : J → ℤ → G) (c : Address J K) (m : J × G) :
    rowSteps α c m ≤ K := visits_bound _ (c m.1).property _

namespace Region
variable (R : Region (J × G) X W) (target y : X → W)
  (α : J → ℤ → G) (c : Address J K) (gate : Prop)

def cellEvent :=
  R.realEvent target y (sourceBand c) (rowSteps α c) gate

theorem time_flip (m : J × G) (b : Bool) :
    (R.cellEvent target y α c gate).time (m,!b) = rowTime α c (m,b) := by
  simp [cellEvent,realEvent,event,sourceBand,rowSteps,rowTime]

theorem profile [Fintype G] (p : J × Bool) :
    (∑ i ∈ stockGroup G p, (R.cellEvent target y α c gate).time i) = visitCode c p := by
  rw [← visit_profile α c p,stockGroup,visitGroup,visitGroup,sum_map,sum_map]
  exact sum_congr rfl fun m _ => R.time_flip target y α c gate (p.1,m) p.2

variable [DecidableEq X]

theorem observed_cell {p q : ℕ} {D S β : Type}
    {r : Frame (J × G) J X W p q} {e : Ends p q β D S} {σ : RowMap J β p q}
    {tag : Slot J p q → D × S}
    (ok : R.Fits r target (sourceBand c)) (hy : r.allowed e σ tag y)
    (times : r.steps = rowSteps α c) (hg : gate) :
    observed r y (R.stocks y) (R.cellEvent target y α c gate) := by
  rw [cellEvent,← times]
  exact real_observed_of_allowed ok hy hg

theorem cell_hit_iff (ω : MarkerDraw (R.stocks y)) :
    (R.cellEvent target y α c gate).hit ω ↔
      gate ∧ R.Enough y (sourceBand c) (rowSteps α c) ∧
      ∀ m, ∀ x ∈ R.sites m, R.advance y ω m (sourceBand c m) (rowSteps α c m) x = target x :=
  real_hit_iff ω

#print axioms Reversal.Stock.rowSteps_le
#print axioms time_flip
#print axioms profile
#print axioms observed_cell
#print axioms cell_hit_iff
end Region
end
end Reversal.Stock
