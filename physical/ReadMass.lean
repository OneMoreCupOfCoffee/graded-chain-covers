import PhysicalScreen
import Exchange
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}
namespace Request
variable (u : Request X W J β D S K)
  (a : Experiment X W G J β D S H K) [AddCommGroup H]

variable [Fintype X] [Fintype W] [AddCommGroup G]
  [Fintype J] [Fintype H] [Fintype β] [Fintype D] [Fintype S] [Nonempty D] [Nonempty S]

theorem exact_mass (h : u.legal a)
    (slots : Fintype.card J * (2*K) ≤ Fintype.card β) (pos : 0 < a.plan.layer.card) :
    markerMass a.plan.weight (Screen.stock a.markers) (fun z ω => (u.test a z).hit ω) =
    (a.plan.launch u.L.order).mass
      (designated u.row u.tag (u.view a).ends (u.frame a)) :=
  (u.screen a).on_space a.plan a.markers inferInstance inferInstance (u.compatible a h)
    (Layout.slots.le.trans slots) pos

#print axioms exact_mass
end Request
end
end Reversal
