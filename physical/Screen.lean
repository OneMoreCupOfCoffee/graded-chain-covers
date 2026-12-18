import MassTotal
import PieceChoice
import StockAdvance

/-! A screen for one request. It prescribes a current piece, the
visible endpoints of every other slot and an actual target word on
the marker regions. A shared draw is read in the request's order. -/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

abbrev Draws (I X W β D S : Type) := Sample I β (D × S) X W (Finset X)

structure Screen (I X W M J β D S : Type) (p q : ℕ) where
  order : Slot J p q ≃ I
  row : J ↪ β
  tag : J → D × S
  target : X → W
  source : M → Bool
  ends : Ends p q β D S
  frame : RowMap J β p q → (Slot J p q → D × S) → Frame M J X W p q
  current : RowMap J β p q → (Slot J p q → D × S) → J → Finset X
  visible : RowMap J β p q → (Slot J p q → D × S) →
    (Fin p ⊕ Fin q) → Finset X → Finset X
  seen : RowMap J β p q → (Slot J p q → D × S) → (Fin p ⊕ Fin q) → Finset X

namespace Screen
variable {I X W M G J β D S : Type} {p q : ℕ}
  (t : Screen I X W M J β D S p q)
  (a : Plan I X W G J β (D × S) (Finset X)) (R : Stock.Region M X W)
  (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W)

def choices :=
  Piece.choices (a.rack t.order σ w y) (t.current σ w) (t.visible σ w) (t.seen σ w)

def stock (R : Stock.Region M X W) (z : Draws I X W β D S) := R.stocks z.2.2.1

variable [Fintype X] [Fintype W] [AddCommGroup G]

def accepts : Prop :=
  y ∈ (a.launch t.order).layer ∧ (a.launch t.order).passes σ w y ∧
  assigns t.row σ ∧ matchesTag t.tag w ∧ (t.frame σ w).allowed t.ends σ w y

def event (z : Draws I X W β D S) : MarkerEvent (M × Bool) X :=
  let l := (Plan.rename t.order).symm z
  let u := l.1
  let v := l.2.1
  let b := l.2.2.1
  let c := l.2.2.2
  R.realEvent t.target b t.source (t.frame u v).steps
    (t.accepts a u v b ∧ ∀ i, c i ∈ t.choices a u v b i)

theorem read_event (c : Slot J p q → Finset X) :
    t.event a R (Plan.rename t.order (σ,w,y,c)) =
      R.realEvent t.target y t.source (t.frame σ w).steps
        (t.accepts a σ w y ∧ ∀ i, c i ∈ t.choices a σ w y i) := by
  unfold event
  rw [Equiv.symm_apply_apply]

structure Fits : Prop where
  marker : ∀ σ w y, t.accepts a σ w y → R.Fits (t.frame σ w) t.target t.source
  regular : ∀ σ w y, t.accepts a σ w y →
    Piece.Align (t.frame σ w) t.ends σ w (a.rack t.order σ w y)
      (t.current σ w) (t.visible σ w) (t.seen σ w)

theorem observe (good : t.Fits a R) (c : Slot J p q → Finset X)
    (h : t.accepts a σ w y) (ok : ∀ i, c i ∈ t.choices a σ w y i) :
    observed (t.frame σ w) y (stock R (Plan.rename t.order (σ,w,y,c)))
      (t.event a R (Plan.rename t.order (σ,w,y,c))) := by
  rw [read_event]
  exact Stock.Region.real_observed_of_allowed (good.marker σ w y h) h.2.2.2.2 ⟨h,ok⟩

theorem gate {c : Slot J p q → Finset X}
    (h : (t.event a R (Plan.rename t.order (σ,w,y,c))).gate) :
    t.accepts a σ w y ∧ ∀ i, c i ∈ t.choices a σ w y i := by
  rw [read_event] at h
  exact h.1

#print axioms read_event
#print axioms observe
#print axioms gate
end Screen
end
end Reversal
