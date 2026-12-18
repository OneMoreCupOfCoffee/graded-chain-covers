import PhysicalSlots
import ExactHit

/-! No frame, chart, path probability or marker lists are supplied by
a request. These are all computed from the fixed experiment. -/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}
namespace Request
variable (u : Request X W J β D S K)
  (a : Experiment X W G J β D S H K) [AddCommGroup H]

def trace (σ : RowMap J β u.L.p u.L.q) (w : Slot J u.L.p u.L.q → D × S) :=
  a.hash (Equiv.embeddingCongr u.L.order (Equiv.refl β) σ) (w ∘ u.L.order.symm)

def frame (σ : RowMap J β u.L.p u.L.q) (w : Slot J u.L.p u.L.q → D × S) :=
  Blocks.frame (u.view a) a.blocks σ w (Stock.sourceBand u.cell)
    (Stock.rowSteps (u.trace a σ w) u.cell)

def screen : Screen (Place J K) X W (J × H) J β D S u.L.p u.L.q where
  order := u.L.order
  row := u.row
  tag := u.tag
  target := u.target
  source := Stock.sourceBand u.cell
  ends := (u.view a).ends
  frame := u.frame a
  current := (u.view a).current
  visible := (u.view a).visible
  seen := (u.view a).seen

def legal : Prop :=
  ∀ σ w, assigns u.row σ → matchesTag u.tag w →
    ∀ i, ((u.view a).ticket σ w i).fits u.target ((u.view a).shift σ w i)

theorem marks (σ w) :
    a.markers.Fits (u.frame a σ w) u.target (Stock.sourceBand u.cell) :=
  Blocks.marker (u.view a) a.blocks σ w _ _

theorem ordinary (h : u.legal a) {σ w} (hr : assigns u.row σ) (ht : matchesTag u.tag w) :
    (u.view a).Fits (u.frame a σ w) σ w :=
  Blocks.ordinary (u.view a) a.blocks σ w _ _ (h σ w hr ht)

variable [Fintype X] [Fintype W] [AddCommGroup G]
def test := (u.screen a).event a.plan a.markers

theorem compatible (h : u.legal a) : (u.screen a).Fits a.plan a.markers := by
  refine ⟨fun σ w _ _ => u.marks a σ w,?_⟩
  intro σ w y ok
  exact (u.ordinary a h ok.2.2.1 ok.2.2.2.1).align ok.2.2.2.2

theorem profile [Fintype H] (z : Draws (Place J K) X W β D S) (p : J × Bool) :
    ∑ i ∈ Stock.stockGroup H p, (u.test a z).time i = visitCode u.cell p := by
  let l := (Plan.rename u.L.order).symm z
  exact a.markers.profile u.target l.2.2.1 (u.trace a l.1 l.2.1) u.cell
    ((u.screen a).accepts a.plan l.1 l.2.1 l.2.2.1 ∧
      ∀ i, l.2.2.2 i ∈ (u.screen a).choices a.plan l.1 l.2.1 l.2.2.1 i) p

#print axioms marks
#print axioms ordinary
#print axioms compatible
#print axioms profile

end Request
end
end Reversal
