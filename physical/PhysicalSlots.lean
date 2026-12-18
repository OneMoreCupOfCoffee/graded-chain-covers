import Layout
import Blocks
import PieceObserve
import StockOrder

/-! The data of the draw, fixed before any request, include one table,
one physical ticket at each row and position and one encoding of the
row and tag as a marker residue. The positions are all signed cut slots. -/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}

structure Experiment (X W G J β D S H : Type) (K : ℕ) where
  pos : 0 < K
  score : X → W → G
  central : G → Prop
  row : G → J → β
  tag : G → J → D × S
  encode : J → β → (D × S) → H
  T : Place J K → β → D → Piece.Ticket X W
  track : ∀ i b d, (T i b d).slot = i.2.val
  table : Piece.Table X S
  markers : Stock.Region (J × H) X W
  blocks : Blocks T markers

structure Request (X W J β D S : Type) (K : ℕ) where
  target : X → W
  cell : Address J K
  offset : J → ℕ
  row : J ↪ β
  tag : J → D × S
  L : Layout cell

namespace Experiment
variable (a : Experiment X W G J β D S H K)

def plan : Plan (Place J K) X W G J β (D × S) (Finset X) where
  zero := ⟨fun j => (j,⟨0,by rw [bands,mem_Ico]; have := a.pos; omega⟩),
    fun _ _ e => congrArg Prod.fst e⟩
  score := a.score
  central := a.central
  row := a.row
  tag := a.tag
  peaks := Piece.bands a.T

def hash [AddCommGroup H] (σ : Place J K ↪ β) (w : Place J K → D × S) (j : J) (k : ℤ) : H :=
  if h : k ∈ bands K then a.encode j (σ (j,⟨k,h⟩)) (w (j,⟨k,h⟩)) else 0

theorem hash_at [AddCommGroup H] (σ : Place J K ↪ β) (w : Place J K → D × S) (i : Place J K) :
    a.hash σ w i.1 i.2.val = a.encode i.1 (σ i) (w i) := by
  simp [hash,i.2.property]

#print axioms hash_at
end Experiment

namespace Request
variable (u : Request X W J β D S K)
  (a : Experiment X W G J β D S H K)

def make [Fintype J] (t : X → W) (c : Address J K) (o : J → ℕ) (g : J ↪ β) (d : J → D × S) :
    Request X W J β D S K := ⟨t,c,o,g,d,Layout.arrange c⟩

def view : Piece.View (Place J K) X W J β D S u.L.p u.L.q where
  T := a.T
  E := u.L.order
  table := a.table
  target := u.target
  offset := u.offset
  cell := fun k => (u.cell (u.L.order (.inr k)).1).val

variable (σ : RowMap J β u.L.p u.L.q)
  (w : Slot J u.L.p u.L.q → D × S)

theorem distinct : (u.view a).distinct σ w := by
  intro k
  rw [Piece.View.ticket]
  simp only [view,a.track]
  exact fun h => u.L.other k (Subtype.ext h)

theorem idle (k : Fin u.L.q) (b : β) (d : D) :
    (a.T (u.L.order (.inr (.inr k))) b d).slot < (u.view a).cell (.inr k) ↔
      (a.T (u.L.order (.inr (.inr k))) b d).slot < 0 := by
  rw [a.track]
  exact u.L.idle k

theorem moment (i : Slot J u.L.p u.L.q) :
    (u.view a).moment σ w i = (u.cell (u.L.order i).1).val := by
  cases i with
  | inl j =>
    change (a.T (u.L.order (.inl j)) (σ (.inl j)) (w (.inl j)).1).slot = _
    rw [a.track,u.L.here]
  | inr k => rfl

theorem endpoint [Fintype S] [Nonempty S] (good : a.table.Balanced) :
    (u.view a).ends.good (1-1/(Fintype.card S:ℝ)) :=
  (u.view a).good good (u.idle a)

#print axioms make
#print axioms idle
#print axioms moment
#print axioms distinct
#print axioms endpoint
end Request
end
end Reversal
