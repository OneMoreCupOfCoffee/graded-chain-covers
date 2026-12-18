import PieceBand
import SeedBound

/-!
The tables are fixed before the target or word. Only membership of the
owner and endpoint frequencies are needed for the mass argument.
The enclosing-chain geometry and existence of balanced tables are
separate obligations. Invalid inverse requests are given a dummy
endpoint. The physical frame theorem will require validity for every
ticket actually assigned.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section
variable {X W D S : Type}

structure Table (X S : Type) where
  owner : Window X → S → Finset X → Finset X
  side : Window X → S → Bool → Finset X → Finset X
  mem : ∀ t, t.valid → ∀ s A, A ⊆ t.sites → t.base ≤ A.card ∧ A.card ≤ t.base + t.span →
    owner t s A ∈ t.peaks

namespace Ticket
variable (b : Ticket X W) (c : ℤ)

def upper : Bool := decide (b.slot < c)
def boundary : ℕ := if b.upper c then b.span else 0

theorem endpoint_level (target : X → W) (h : b.fits target (b.boundary c)) :
    (b.high target).card = (b.reversed target (b.boundary c)).level (b.upper c) :=
  b.observed target h

theorem kept (target : X → W) (same : b.slot < c ↔ b.slot < 0)
    (h : b.fits target (b.boundary c)) :
    b.start (b.reversed target (b.boundary c)) = (b.high target).card := by
  rw [b.observed target h]
  simp only [start,boundary,upper,decide_eq_true_eq,same]

#print axioms endpoint_level
#print axioms kept
end Ticket

namespace Table
variable [DecidableEq X] (L : Table X S)

def hits (b : Ticket X W) (target : X → W) (c : ℤ) (s : S) :=
  let t := b.reversed target (b.boundary c)
  fibre t.peaks (L.side t s (b.upper c)) (b.high target)

def endpoint (B : D → Ticket X W) (target : X → W) (c : ℤ) : Endpoint D S where
  size d := let b := B d
            if b.fits target (b.boundary c) then (b.active target).card else 0
  start d := let b := B d
             if b.fits target (b.boundary c) then b.start (b.reversed target (b.boundary c)) else 0
  seen d := let b := B d
            if b.fits target (b.boundary c) then (b.high target).card else 0
  prob d s := let b := B d
              if b.fits target (b.boundary c) then
                ((L.hits b target c s).card : ℝ) / (b.reversed target (b.boundary c)).peaks.card
              else 1
  nn := by
    intro d s
    dsimp only
    split
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact zero_le_one

theorem idle (B : D → Ticket X W) (target : X → W) (c : ℤ)
    (same : ∀ d, (B d).slot < c ↔ (B d).slot < 0) :
    (L.endpoint B target c).idle := by
  intro d
  simp only [endpoint]
  split
  · exact (B d).kept c target (same d) ‹_›
  rfl

variable [Fintype S]

def Balanced : Prop :=
  ∀ t : Window X, t.valid → ∀ u : Bool, ∀ A ⊆ t.sites, A.card = t.level u →
    Fintype.card S * t.peaks.card / (t.sites.card.choose A.card) ≤
    ∑ s, (fibre t.peaks (L.side t s u) A).card

theorem balanced (h : L.Balanced) (B : D → Ticket X W) (target : X → W) (c : ℤ) :
    (L.endpoint B target c).balanced := by
  intro d
  let b := B d
  let t := b.reversed target (b.boundary c)
  by_cases fit : (B d).fits target ((B d).boundary c)
  · simp only [endpoint,fit,ite_true]
    refine ⟨card_le_card (b.high_subset target),t.peaks.card,
      (fun s => (L.hits b target c s).card),t.dominates _ (b.in_band target fit),
      fun _ => rfl,?_⟩
    exact h t fit.2.2 _ (b.high target) (b.high_subset target) (b.endpoint_level c target fit)
  simp only [endpoint,fit,ite_false]
  exact ⟨le_rfl,1,(fun _ => 1),by simp,by simp,by simp⟩

theorem regular [Nonempty S] (h : L.Balanced) (B : D → Ticket X W)
    (target : X → W) (c : ℤ) :
    (L.endpoint B target c).regular (1 - 1 / (Fintype.card S : ℝ)) :=
  Endpoint.regular_of_balanced _ (L.balanced h B target c)

#print axioms idle
#print axioms balanced
#print axioms regular
end Table
end
end Reversal.Piece
