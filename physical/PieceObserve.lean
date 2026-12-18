import PieceView

/-!
Read an observation from the *forward* ordinary draw, with no inverse
data. Inside the row, all frozen letters are left untouched. On the
active positions the possible high subsets are the current piece, the
lower endpoint before the slot or the upper endpoint after the slot.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section

variable {I X W J M β D S : Type} {p q : ℕ}

def Window.contains (t : Window X) (A : Finset X) : Prop :=
  A ⊆ t.sites ∧ t.base ≤ A.card ∧ A.card ≤ t.base + t.span

def Table.reaches (L : Table X S) (t : Window X) (s : S) (o : Finset X)
    (a cell : ℤ) (A : Finset X) : Prop :=
  t.contains A ∧
    if a = cell then L.owner t s A = o else L.side t s (decide (a < cell)) o = A

variable [DecidableEq X]

def Ticket.shows (b : Ticket X W) (L : Table X S) (s : S) (o : Finset X)
    (y target : X → W) (cell : ℤ) : Prop :=
  b.usable y ∧ o ∈ (b.forward y).peaks ∧
  b.active y = b.active target ∧
  (∀ x ∈ b.row, x ∉ b.active y → y x = target x) ∧
  L.reaches (b.forward y) s o b.slot cell (b.high target)

namespace View
variable (v : View I X W J β D S p q) (σ : RowMap J β p q)
  (w : Slot J p q → D × S) (y : X → W)

def moment : Slot J p q → ℤ :=
  Sum.elim (fun j => (v.ticket σ w (.inl j)).slot) v.cell

def distinct : Prop := ∀ k, (v.ticket σ w (.inr k)).slot ≠ v.cell k

def forwardChoices :=
  choices
    (fun i => bands v.T (Equiv.embeddingCongr v.E (Equiv.refl β) σ) (w ∘ v.E.symm) y (v.E i))
    (v.current σ w) (v.visible σ w) (v.seen σ w)

namespace Fits
variable {v σ w y} {r : Frame M J X W p q}
  (ok : v.Fits r σ w)
include ok

theorem frozen (hy : r.allowed v.ends σ w y) (i : Slot J p q) :
    ∀ x ∈ (v.ticket σ w i).row, x ∉ (v.ticket σ w i).active y → y x = v.target x := by
  intro x hx out
  apply ok.keep hy.1 i hx
  rw [ok.sites,← ok.active hy.1]
  exact out

theorem inside (hy : r.allowed v.ends σ w y) (i : Slot J p q) :
    ((v.ticket σ w i).forward y).contains ((v.ticket σ w i).high v.target) := by
  rw [ok.recover hy]
  exact ⟨(v.ticket σ w i).high_subset v.target,
    (v.ticket σ w i).in_band v.target (ok.legal i)⟩

theorem shows_iff (hy : r.allowed v.ends σ w y) (different : v.distinct σ w)
    (i : Slot J p q) (o : Finset X) :
    o ∈ v.forwardChoices σ w y i ↔
      (v.ticket σ w i).shows v.table (w i).2 o y v.target (v.moment σ w i) := by
  rw [Ticket.shows,Table.reaches,and_iff_right (ok.usable hy i),
    and_iff_right (ok.active hy.1 i),and_iff_right (ok.frozen hy i),and_iff_right (ok.inside hy i),
    ok.recover hy i]
  cases i with
  | inl j =>
    change o ∈ ({v.current σ w j} : Finset (Finset X)) ↔
      o ∈ (v.window σ w (.inl j)).peaks ∧ _
    rw [mem_singleton,show v.moment σ w (.inl j) = (v.ticket σ w (.inl j)).slot from rfl,
      ite_eq_left rfl]
    constructor
    · rintro rfl
      exact ⟨by rw [← ok.peaks hy]; exact (ok.align hy).mem j,rfl⟩
    exact fun h => h.2.symm
  | inr k =>
    rw [show v.moment σ w (.inr k) = v.cell k from rfl,ite_eq_right (different k)]
    simp only [forwardChoices,choices,Sum.elim_inr,fibre,mem_filter,ok.peaks hy]
    rfl

theorem physical_iff (hy : r.allowed v.ends σ w y) (different : v.distinct σ w)
    (c : Slot J p q → Finset X) :
    (∀ i, c i ∈ v.forwardChoices σ w y i) ↔
      ∀ i, (v.T i ((Equiv.embeddingCongr v.E (Equiv.refl β) σ) i)
        ((w ∘ v.E.symm) i).1).shows v.table ((w ∘ v.E.symm) i).2 ((c ∘ v.E.symm) i)
          y v.target (v.moment σ w (v.E.symm i)) := by
  simp only [ok.shows_iff hy different]
  constructor
  · intro h i
    have hit := h (v.E.symm i)
    simp only [ticket,Equiv.apply_symm_apply] at hit
    exact hit
  intro h i
  have hit := h (v.E i)
  have eq : (Equiv.embeddingCongr v.E (Equiv.refl β) σ) (v.E i) = σ i := by
    change σ (v.E.symm (v.E i)) = σ i
    rw [Equiv.symm_apply_apply]
  simp only [eq,Function.comp_apply,Equiv.symm_apply_apply] at hit
  exact hit

#print axioms frozen
#print axioms inside
#print axioms shows_iff
#print axioms physical_iff
end Fits
end View
end
end Reversal.Piece
