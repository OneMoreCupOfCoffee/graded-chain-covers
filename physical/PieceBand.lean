import PieceChoice
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
A word determines an ordinary Boolean band from the physical row, a
ticket's two letters, and the sign of the slot. Peak ties are decided
once as a function of the band alone. A negative slot starts at its
upper boundary. Reversal uses the observed offset from the lower
boundary, which can be either endpoint or an interior level.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section
variable {I X W S D β : Type}

structure Window (X : Type) where
  sites : Finset X
  base : ℕ
  span : ℕ

namespace Window
variable (t : Window X)

def valid := t.base + t.span ≤ t.sites.card

def level (top : Bool) := t.base + if top then t.span else 0

theorem peak_exists : ∃ m ∈ Icc t.base (t.base + t.span),
    ∀ k ∈ Icc t.base (t.base + t.span), t.sites.card.choose k ≤ t.sites.card.choose m :=
  exists_max_image _ _ ⟨t.base,mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩⟩

def peak := t.peak_exists.choose

def peaks := t.sites.powersetCard t.peak

theorem peak_mem : t.peak ∈ Icc t.base (t.base + t.span) :=
  t.peak_exists.choose_spec.1

theorem peak_card : t.peaks.card = t.sites.card.choose t.peak :=
  card_powersetCard _ _

theorem dominates (k : ℕ) (h : t.base ≤ k ∧ k ≤ t.base + t.span) :
    t.sites.card.choose k ≤ t.peaks.card := by
  rw [peak_card]
  exact t.peak_exists.choose_spec.2 k (mem_Icc.mpr h)

theorem live (h : t.base ≤ t.sites.card) : t.peaks.Nonempty := by
  apply card_pos.mp
  exact (Nat.choose_pos h).trans_le (t.dominates _ ⟨le_rfl,Nat.le_add_right _ _⟩)

theorem boundary (b : Bool) : t.base ≤ t.level b ∧ t.level b ≤ t.base + t.span := by
  cases b <;> simp [level]

#print axioms peak_exists
#print axioms peak_mem
#print axioms peak_card
#print axioms dominates
#print axioms live
#print axioms boundary
end Window

structure Ticket (X W : Type) where
  row : Finset X
  lo : W
  hi : W
  distinct : lo ≠ hi
  span : ℕ
  slot : ℤ

namespace Ticket
variable (b : Ticket X W)

def active (y : X → W) := b.row.filter (fun x => y x = b.lo ∨ y x = b.hi)
def high (y : X → W) := b.row.filter (fun x => y x = b.hi)

theorem high_subset (y : X → W) : b.high y ⊆ b.active y := by
  intro x h
  obtain ⟨hx,e⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hx,Or.inr e⟩

def reversed (target : X → W) (u : ℕ) : Window X :=
  ⟨b.active target,(b.high target).card - u,b.span⟩

def forward (y : X → W) : Window X :=
  b.reversed y (if b.slot < 0 then b.span else 0)

def start (t : Window X) := t.base + if b.slot < 0 then b.span else 0

def fits (target : X → W) (u : ℕ) : Prop :=
  u ≤ b.span ∧ u ≤ (b.high target).card ∧ (b.reversed target u).valid

theorem live (y : X → W) : (b.forward y).peaks.Nonempty :=
  Window.live _ ((Nat.sub_le _ _).trans (card_le_card (b.high_subset y)))

theorem observed (target : X → W) {u : ℕ} (h : b.fits target u) :
    (b.high target).card = (b.reversed target u).base + u :=
  (Nat.sub_add_cancel h.2.1).symm

theorem in_band (target : X → W) {u : ℕ} (h : b.fits target u) :
    (b.reversed target u).base ≤ (b.high target).card ∧
    (b.high target).card ≤ (b.reversed target u).base + (b.reversed target u).span := by
  rw [b.observed target h]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left h.1 _⟩

theorem recover (target y : X → W) (u : ℕ)
    (act : b.active y = b.active target)
    (sz : (b.high y).card = b.start (b.reversed target u)) :
    b.forward y = b.reversed target u := by
  unfold forward
  rw [reversed,act,sz,start,Nat.add_sub_cancel]
  rfl

#print axioms high_subset
#print axioms live
#print axioms observed
#print axioms in_band
#print axioms recover
end Ticket

def Ticket.usable (b : Ticket X W) (y : X → W) : Prop :=
  (b.forward y).valid ∧ (b.high y).card = b.start (b.forward y)

theorem Ticket.usable_of_recover (b : Ticket X W) (target y : X → W) {u : ℕ}
    (fit : b.fits target u)
    (act : b.active y = b.active target)
    (sz : (b.high y).card = b.start (b.reversed target u)) :
    b.usable y := by
  unfold usable
  rw [b.recover target y u act sz]
  exact ⟨fit.2.2,sz⟩

def bands (T : I → β → D → Ticket X W) (σ : I ↪ β) (w : I → D × S)
    (y : X → W) (i : I) : Finset (Finset X) :=
  let b := T i (σ i) (w i).1
  if b.usable y then (b.forward y).peaks else ∅

theorem bands_live (T : I → β → D → Ticket X W) (σ : I ↪ β) (w : I → D × S)
    (y : X → W) (i : I) :
    (bands T σ w y i).Nonempty ↔ (T i (σ i) (w i).1).usable y := by
  let b := T i (σ i) (w i).1
  change (if b.usable y then (b.forward y).peaks else ∅).Nonempty ↔ b.usable y
  by_cases hu : b.usable y
  · rw [ite_eq_left hu]
    exact iff_of_true (b.live y) hu
  simp [hu]

#print axioms Ticket.usable_of_recover

#print axioms bands_live
end
end Reversal.Piece
