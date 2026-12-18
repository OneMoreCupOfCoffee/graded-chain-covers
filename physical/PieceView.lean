import PieceEndpoint

/-!
Coordinates of a target are expressed in a private order of the common
physical slots. Its visible endpoints and peak owners are evaluated by
the fixed table. The anchor word is read from the frame to recover
exactly the same active sites and signed starting band at every slot.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section

structure View (I X W J β D S : Type) (p q : ℕ) where
  T : I → β → D → Ticket X W
  E : Slot J p q ≃ I
  table : Table X S
  target : X → W
  offset : J → ℕ
  cell : (Fin p ⊕ Fin q) → ℤ

namespace View
variable {I X W J M β D S : Type} {p q : ℕ}
  (v : View I X W J β D S p q)
  (σ : RowMap J β p q) (w : Slot J p q → D × S)

def ticket (i : Slot J p q) := v.T (v.E i) (σ i) (w i).1

def shift : Slot J p q → ℕ :=
  Sum.elim v.offset (fun k => (v.ticket σ w (.inr k)).boundary (v.cell k))

def window (i : Slot J p q) :=
  (v.ticket σ w i).reversed v.target (v.shift σ w i)

def current (j : J) :=
  v.table.owner (v.window σ w (.inl j)) (w (.inl j)).2 ((v.ticket σ w (.inl j)).high v.target)

def visible (k : Fin p ⊕ Fin q) :=
  v.table.side (v.window σ w (.inr k)) (w (.inr k)).2
    ((v.ticket σ w (.inr k)).upper (v.cell k))

def seen (k : Fin p ⊕ Fin q) := (v.ticket σ w (.inr k)).high v.target

variable [DecidableEq X]

def other (k : Fin p ⊕ Fin q) (b : β) :=
  v.table.endpoint (v.T (v.E (.inr k)) b) v.target (v.cell k)

def ends : Ends p q β D S :=
  ⟨fun k => v.other (.inl k), fun k => v.other (.inr k)⟩

theorem tail_eq (k : Fin p ⊕ Fin q) (b : β) : tail v.ends k b = v.other k b := by
  cases k <;> rfl

theorem good [Fintype S] [Nonempty S] (h : v.table.Balanced)
    (idle : ∀ j b d, let a := (v.T (v.E (.inr (.inr j))) b d).slot
                     a < v.cell (.inr j) ↔ a < 0) :
    v.ends.good (1 - 1 / (Fintype.card S : ℝ)) :=
  ⟨fun _ _ => v.table.regular h _ _ _,fun j b =>
    ⟨v.table.regular h _ _ _,v.table.idle _ _ _ (idle j b)⟩⟩

/-- A row's target letters give its active sites. Overlapping physical
rows are excluded only where another frame block can alter this row.
The validity test uses the actual ticket and observed high count. -/
structure Fits (r : Frame M J X W p q) (σ : RowMap J β p q)
    (w : Slot J p q → D × S) : Prop where
  legal : ∀ i, (v.ticket σ w i).fits v.target (v.shift σ w i)
  base : ∀ i, ∀ x ∈ (v.ticket σ w i).row, r.base x = v.target x
  sites : ∀ i, r.sites (.inr i) = (v.ticket σ w i).active v.target
  lo : ∀ i, r.lo (.inr i) = (v.ticket σ w i).lo
  hi : ∀ i, r.hi (.inr i) = (v.ticket σ w i).hi
  free : ∀ i l, l ≠ .inr i → Disjoint (v.ticket σ w i).row (r.sites l)
  initial : ∀ j, r.initial j =
    (v.ticket σ w (.inl j)).start (v.window σ w (.inl j))
  pieces : ∀ j, r.pieces j = (v.window σ w (.inl j)).peaks.card

namespace Fits
variable {v σ w} {r : Frame M J X W p q} {y : X → W}
  (ok : v.Fits r σ w)
include ok

theorem keep (hy : r.word (r.read y) = y) (i : Slot J p q)
    {x : X} (hx : x ∈ (v.ticket σ w i).row) (out : x ∉ r.sites (.inr i)) :
    y x = v.target x := by
  have free : ¬ ∃ l, x ∈ r.sites l := by
    rintro ⟨l,h⟩
    by_cases eq : l = .inr i
    · exact out (eq ▸ h)
    exact disjoint_left.mp (ok.free i l eq) hx h
  have eq := congrFun hy x
  rw [Frame.word,put_out _ _ _ _ _ free] at eq
  exact eq.symm.trans (ok.base i x hx)

theorem active (hy : r.word (r.read y) = y) (i : Slot J p q) :
    (v.ticket σ w i).active y = (v.ticket σ w i).active v.target := by
  ext x
  by_cases sel : x ∈ r.sites (.inr i)
  · have a := sel
    rw [ok.sites] at a
    refine iff_of_true ?_ a
    refine mem_filter.mpr ⟨(mem_filter.mp a).1,?_⟩
    have eq := congrFun hy x
    rw [Frame.word,put_mem _ _ _ _ r.dis _ sel,ok.hi,ok.lo] at eq
    split at eq
    · exact Or.inr eq.symm
    exact Or.inl eq.symm
  by_cases inside : x ∈ (v.ticket σ w i).row
  · simp only [Ticket.active,mem_filter,ok.keep hy i inside sel]
  simp [Ticket.active,inside]

theorem high (hy : r.word (r.read y) = y) (i : Slot J p q) :
    (v.ticket σ w i).high y = r.read y (.inr i) := by
  ext x
  rw [Frame.read,mem_filter,ok.hi,ok.sites,← ok.active hy]
  exact ⟨fun h => ⟨(v.ticket σ w i).high_subset y h,(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨(mem_filter.mp h.1).1,h.2⟩⟩

theorem width (i : Slot J p q) :
    r.width v.ends σ w (.inr i) = (v.ticket σ w i).start (v.window σ w i) := by
  cases i with
  | inl j => exact ok.initial j
  | inr k =>
    have goal : (v.other k (σ (.inr k))).start (w (.inr k)).1 =
        (v.ticket σ w (.inr k)).start (v.window σ w (.inr k)) := by
      exact ite_eq_left (ok.legal (.inr k))
    cases k <;> exact goal

theorem compatible : r.fits v.ends σ w := by
  have size (k : Fin p ⊕ Fin q) :
      (r.sites (.inr (.inr k))).card = (v.other k (σ (.inr k))).size (w (.inr k)).1 := by
    rw [ok.sites]
    exact (ite_eq_left (ok.legal (.inr k))).symm
  exact ⟨fun j => size (.inl j),fun j => size (.inr j)⟩

theorem start (hy : r.allowed v.ends σ w y) (i : Slot J p q) :
    ((v.ticket σ w i).high y).card = (v.ticket σ w i).start (v.window σ w i) := by
  rw [ok.high hy.1,hy.2,ok.width]

theorem recover (hy : r.allowed v.ends σ w y) (i : Slot J p q) :
    (v.ticket σ w i).forward y = v.window σ w i :=
  (v.ticket σ w i).recover v.target y _ (ok.active hy.1 i) (ok.start hy i)

theorem usable (hy : r.allowed v.ends σ w y) (i : Slot J p q) :
    (v.ticket σ w i).usable y :=
  (v.ticket σ w i).usable_of_recover v.target y (ok.legal i) (ok.active hy.1 i) (ok.start hy i)

theorem peaks (hy : r.allowed v.ends σ w y) (i : Slot J p q) :
    bands v.T (Equiv.embeddingCongr v.E (Equiv.refl β) σ) (w ∘ v.E.symm) y (v.E i) =
      (v.window σ w i).peaks := by
  have eq : (Equiv.embeddingCongr v.E (Equiv.refl β) σ) (v.E i) = σ i := by
    change σ (v.E.symm (v.E i)) = σ i
    rw [Equiv.symm_apply_apply]
  simp only [bands,eq,Function.comp_apply,Equiv.symm_apply_apply]
  change (if (v.ticket σ w i).usable y then ((v.ticket σ w i).forward y).peaks else ∅) = _
  rw [ite_eq_left (ok.usable hy i),ok.recover hy]

theorem align (hy : r.allowed v.ends σ w y) :
    Align r v.ends σ w
      (fun i => bands v.T (Equiv.embeddingCongr v.E (Equiv.refl β) σ) (w ∘ v.E.symm) y (v.E i))
      (v.current σ w) (v.visible σ w) (v.seen σ w) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [ok.peaks hy]
    have fit := ok.legal (.inl j)
    exact v.table.mem _ fit.2.2 _ _ ((v.ticket σ w _).high_subset v.target)
      ((v.ticket σ w _).in_band v.target fit)
  · intro j
    rw [ok.peaks hy,ok.pieces]
  intro k
  dsimp only
  rw [tail_eq,ok.peaks hy]
  exact ite_eq_left (ok.legal (.inr k))

#print axioms keep
#print axioms active
#print axioms high
#print axioms width
#print axioms compatible
#print axioms start
#print axioms recover
#print axioms usable
#print axioms peaks
#print axioms align
end Fits
#print axioms tail_eq
#print axioms good
end View
end
end Reversal.Piece
