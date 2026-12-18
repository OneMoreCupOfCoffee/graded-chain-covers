import PhysicalSlots
import Screen
import PieceOrder

/-! Direct visibility of a word. This definition uses only physical
draws, with no reference to the inverse frame or the target labelling. -/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}
abbrev Trial (X W J β D S : Type) (K : ℕ) := Draws (Place J K) X W β D S
namespace Experiment
variable (a : Experiment X W G J β D S H K) (z : Trial X W J β D S K)

def ticket (i : Place J K) := a.T i (z.1 i) (z.2.1 i).1

structure Sight [AddCommGroup H] (ω : MarkerDraw (a.markers.stocks z.2.2.1))
    (c : Address J K) (t : X → W) : Prop where
  ordinary : ∀ i, (a.ticket z i).shows a.table (z.2.1 i).2 (z.2.2.2 i)
    z.2.2.1 t (c i.1).val
  marker : ∀ m, ∀ x ∈ a.markers.sites m,
    a.markers.advance z.2.2.1 ω m (Stock.sourceBand c m)
      (Stock.rowSteps (a.hash z.1 z.2.1) c m) x = t x
  frozen : ∀ x, (∀ m, x ∉ a.markers.sites m) → (∀ i, x ∉ (a.ticket z i).row) →
    z.2.2.1 x = t x

theorem indexes (i : Place J K) : (a.ticket z i).slot = i.2.val := a.track _ _ _

#print axioms indexes
end Experiment
end
end Reversal
