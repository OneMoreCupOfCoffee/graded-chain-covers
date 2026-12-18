import PieceObserve

/-! The shared draw fixes one peak in each physical slot. For two
targets seen by it, increasing the cell can only promote a low letter.
Within the current cell it suffices to order the two observed subsets
by size. At every other slot the same cell forces equality. -/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section
variable {X W S : Type}

namespace Table
structure Ordered (L : Table X S) : Prop where
  peak : ∀ t, t.valid → ∀ s o, o ∈ t.peaks → L.owner t s o = o
  nested : ∀ t, t.valid → ∀ s A B, t.contains A → t.contains B →
    L.owner t s A = L.owner t s B → A ⊆ B ∨ B ⊆ A
  bounds : ∀ t, t.valid → ∀ s A, t.contains A →
    L.side t s false (L.owner t s A) ⊆ A ∧ A ⊆ L.side t s true (L.owner t s A)

variable {L : Table X S} {t : Window X} {s : S} {o A B : Finset X} {a c d : ℤ}

theorem reaches.before (h : L.reaches t s o a c A) (lt : c < a) :
    A = L.side t s false o := by
  have e := h.2
  rw [ite_eq_right lt.ne',decide_eq_false (not_lt_of_ge lt.le)] at e
  exact e.symm

theorem reaches.here (h : L.reaches t s o a c A) (same : a = c) : L.owner t s A = o := by
  simpa only [ite_eq_left same] using h.2

theorem reaches.after (h : L.reaches t s o a c A) (lt : a < c) :
    A = L.side t s true o := by
  have e := h.2
  rw [ite_eq_right lt.ne,decide_eq_true lt] at e
  exact e.symm

namespace Ordered
variable (good : L.Ordered) (valid : t.valid) (peak : o ∈ t.peaks)
include good valid peak

theorem sides :
    L.side t s false o ⊆ L.side t s true o := by
  have ok := good.bounds t valid s o
    ⟨(mem_powersetCard.mp peak).1,by
      rw [(mem_powersetCard.mp peak).2]
      exact mem_Icc.mp t.peak_mem⟩
  rw [good.peak t valid s o peak] at ok
  exact Subset.trans ok.1 ok.2

theorem between (h : L.reaches t s o a c A) :
    L.side t s false o ⊆ A ∧ A ⊆ L.side t s true o := by
  rcases lt_trichotomy c a with lt|eq|gt
  · rw [h.before lt]
    exact ⟨Subset.refl _,good.sides valid peak⟩
  · have ok := good.bounds t valid s A h.1
    rw [h.here eq.symm] at ok
    exact ok
  rw [h.after gt]
  exact ⟨good.sides valid peak,Subset.refl _⟩

theorem mono (h : L.reaches t s o a c A) (k : L.reaches t s o a d B)
    (le : c ≤ d) (tie : c = d → a = c → A.card ≤ B.card) : A ⊆ B := by
  by_cases early : c < a
  · rw [h.before early]
    exact (good.between valid peak k).1
  by_cases late : a < d
  · rw [k.after late]
    exact (good.between valid peak h).2
  have eq : a = c := by omega
  have same : c = d := by omega
  have owners := (h.here eq).trans (k.here (eq.trans same)).symm
  rcases good.nested t valid s A B h.1 k.1 owners with ab|ba
  · exact ab
  exact (eq_of_subset_of_card_le ba (tie same eq)).symm.subset

#print axioms sides
#print axioms between
#print axioms mono
end Ordered
#print axioms reaches.before
#print axioms reaches.here
#print axioms reaches.after
end Table

namespace Ticket
variable {b : Ticket X W} {L : Table X S} {s : S}
  {o : Finset X} {y u v : X → W} {c d : ℤ}

def step (b : Ticket X W) (u v : X → W) : Prop :=
  ∀ x ∈ b.row, u x = v x ∨ u x = b.lo ∧ v x = b.hi

theorem shows.high_mono (ord : L.Ordered)
    (hu : b.shows L s o y u c) (hv : b.shows L s o y v d)
    (le : c ≤ d) (tie : c = d → b.slot = c → (b.high u).card ≤ (b.high v).card) :
    b.high u ⊆ b.high v :=
  ord.mono hu.1.1 hu.2.1 hu.2.2.2.2 hv.2.2.2.2 le tie

theorem shows.step_of_subset (hu : b.shows L s o y u c) (hv : b.shows L s o y v d)
    (sub : b.high u ⊆ b.high v) : b.step u v := by
  intro x hx
  by_cases active : x ∈ b.active y
  · have left := active
    rw [hu.2.2.1] at left
    have right := active
    rw [hv.2.2.1] at right
    rcases (mem_filter.mp left).2 with h|h
    · rcases (mem_filter.mp right).2 with k|k
      · exact Or.inl (h.trans k.symm)
      exact Or.inr ⟨h,k⟩
    exact Or.inl (h.trans (mem_filter.mp (sub (mem_filter.mpr ⟨hx,h⟩))).2.symm)
  exact Or.inl ((hu.2.2.2.1 x hx active).symm.trans (hv.2.2.2.1 x hx active))

theorem shows.cell_order (ord : L.Ordered)
    (hu : b.shows L s o y u c) (hv : b.shows L s o y v d)
    (le : c ≤ d) (tie : c = d → b.slot = c → (b.high u).card ≤ (b.high v).card) :
    b.step u v := hu.step_of_subset hv (hu.high_mono ord hv le tie)

theorem shows.cell_same (hu : b.shows L s o y u c) (hv : b.shows L s o y v c)
    (ne : b.slot ≠ c) : ∀ x ∈ b.row, u x = v x := by
  have eq : b.high u = b.high v := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact (hu.2.2.2.2.after h).trans (hv.2.2.2.2.after h).symm
    exact (hu.2.2.2.2.before h).trans (hv.2.2.2.2.before h).symm
  intro x hx
  rcases hu.step_of_subset hv eq.subset x hx with h|h
  · exact h
  rcases hv.step_of_subset hu eq.symm.subset x hx with k|k
  · exact k.symm
  exact (b.distinct (h.1.symm.trans k.2)).elim

/-- All ordinary rows at any given cut agree on one direction of
comparison, even when the two observations are in the same cell.
Only one slot at that cut is allowed to have the current band label. -/
theorem compare_slots {I J : Type} (cut : I → J) (B : I → Ticket X W)
    (uniq : ∀ i k, cut i = cut k → (B i).slot = (B k).slot → i = k)
    {seeds : I → S} {peaks : I → Finset X} {left right : J → ℤ}
    (ord : L.Ordered)
    (hu : ∀ i, (B i).shows L (seeds i) (peaks i) y u (left (cut i)))
    (hv : ∀ i, (B i).shows L (seeds i) (peaks i) y v (right (cut i))) (j : J) :
    (left j ≤ right j ∧ ∀ i, cut i = j → (B i).step u v) ∨
    (right j ≤ left j ∧ ∀ i, cut i = j → (B i).step v u) := by
  rcases lt_trichotomy (left j) (right j) with lt|same|gt
  · left
    refine ⟨lt.le,?_⟩
    rintro i rfl
    exact (hu i).cell_order ord (hv i) lt.le (fun e => (lt.ne e).elim)
  · by_cases h : ∀ i, cut i = j → (B i).slot = left j →
        ((B i).high u).card ≤ ((B i).high v).card
    · left
      refine ⟨same.le,?_⟩
      rintro i rfl
      exact (hu i).cell_order ord (hv i) same.le (fun _ => h i rfl)
    push Not at h
    obtain ⟨k,hk,sk,rev⟩ := h
    right
    refine ⟨same.ge,?_⟩
    rintro i rfl
    apply (hv i).cell_order ord (hu i) same.ge
    intro _ si
    have eq := uniq k i hk (sk.trans (same.trans si.symm))
    subst k
    exact rev.le
  right
  refine ⟨gt.le,?_⟩
  rintro i rfl
  exact (hv i).cell_order ord (hu i) gt.le (fun e => (gt.ne e).elim)

#print axioms compare_slots
#print axioms shows.high_mono
#print axioms shows.step_of_subset
#print axioms shows.cell_order
#print axioms shows.cell_same
end Ticket
end
end Reversal.Piece
