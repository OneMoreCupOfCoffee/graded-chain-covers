import PieceShape
import PieceOrder

/-!
Two partitions indexed by the same peak subsets give a single
partition on the full Boolean band. The only overlap is at the peak,
where both owners must be the identity. Endpoint multiplicities persist
without any requirement on their joint distribution.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section
variable {X S : Type} [DecidableEq X] [Fintype S]

def Table.Terminal (L : Table X S) : Prop :=
  ∀ t, t.valid → ∀ s u o, o ∈ t.peaks →
    L.side t s u o ⊆ t.sites ∧ (L.side t s u o).card = t.level u

namespace Half
variable {t : Window X} {A B : Finset X}

private theorem sub (h : Half t S false) (s : S) (a : t.half false A) :
    A ⊆ h.owner s A := by
  have m := h.mem s A a
  rcases h.nested s A _ a (t.half_peak _ m) (h.peak s _ m).symm with h|h
  · exact h
  apply Eq.subset
  symm
  apply eq_of_subset_of_card_le h
  rw [(mem_powersetCard.mp m).2]
  exact a.2

private theorem sup (h : Half t S true) (s : S) (a : t.half true A) :
    h.owner s A ⊆ A := by
  have m := h.mem s A a
  rcases h.nested s A _ a (t.half_peak _ m) (h.peak s _ m).symm with h|h
  · apply Eq.subset
    symm
    apply eq_of_subset_of_card_le h
    rw [(mem_powersetCard.mp m).2]
    exact a.2
  exact h

variable (p : ∀ u, Half t S u) (s : S)

def pick (A : Finset X) : Finset X :=
  if A.card ≤ t.peak then (p false).owner s A else (p true).owner s A

theorem pick_mem (a : t.contains A) : pick p s A ∈ t.peaks := by
  unfold pick
  split
  next h => exact (p false).mem _ _ ⟨a,h⟩
  next h => exact (p true).mem _ _ ⟨a,le_of_not_ge h⟩

theorem pick_peak (a : A ∈ t.peaks) : pick p s A = A := by
  unfold pick
  split
  · exact (p false).peak _ _ a
  exact (p true).peak _ _ a

theorem nested_pick (a : t.contains A) (b : t.contains B)
    (h : pick p s A = pick p s B) : A ⊆ B ∨ B ⊆ A := by
  unfold pick at h
  split at h
  next ha =>
    have low : t.half false A := ⟨a,ha⟩
    split at h
    next hb => exact (p false).nested s A B low ⟨b,hb⟩ h
    next hb =>
      left
      apply Subset.trans ((p false).sub s low)
      rw [h]
      exact (p true).sup s ⟨b,le_of_not_ge hb⟩
  next ha =>
    have high : t.half true A := ⟨a,le_of_not_ge ha⟩
    split at h
    next hb =>
      right
      apply Subset.trans ((p false).sub s ⟨b,hb⟩)
      rw [← h]
      exact (p true).sup s high
    next hb => exact (p true).nested s A B high ⟨b,le_of_not_ge hb⟩ h

theorem bounds_pick (a : t.contains A) :
    (p false).side s (pick p s A) ⊆ A ∧ A ⊆ (p true).side s (pick p s A) := by
  have m := pick_mem p s a
  have left := (p false).bounds s _ (t.half_peak _ m)
  have right := (p true).bounds s _ (t.half_peak _ m)
  rw [(p false).peak s _ m] at left
  rw [(p true).peak s _ m] at right
  have lower : (p false).side s (pick p s A) ⊆ pick p s A := left
  have upper : pick p s A ⊆ (p true).side s (pick p s A) := right
  by_cases h : A.card ≤ t.peak
  · have low : t.half false A := ⟨a,h⟩
    rw [pick,ite_eq_left h] at upper ⊢
    exact ⟨(p false).bounds s _ low,Subset.trans ((p false).sub s low) upper⟩
  have high : t.half true A := ⟨a,le_of_not_ge h⟩
  rw [pick,ite_eq_right h] at lower ⊢
  exact ⟨Subset.trans lower ((p true).sup s high),(p true).bounds s _ high⟩

variable (halves : ∀ t : Window X, t.valid → ∀ u, Half t S u)

def joint : Table X S where
  owner t s A := if h : t.valid then pick (halves t h) s A else ∅
  side t s u o := if h : t.valid then (halves t h u).side s o else ∅
  mem := by
    intro b hb r C sub card
    rw [dite_eq_left hb]
    exact pick_mem _ _ ⟨sub,card⟩

theorem ordered : (joint halves).Ordered := by
  constructor
  · intro b hb r o ho
    simp only [joint,dite_eq_left hb]
    exact pick_peak _ _ ho
  · intro b hb r A B ha hb' eq
    simp only [joint,dite_eq_left hb] at eq
    exact nested_pick _ _ ha hb' eq
  intro b hb r A ha
  simp only [joint,dite_eq_left hb]
  exact bounds_pick _ _ ha

theorem balanced : (joint halves).Balanced := by
  intro b hb u A ha sz
  simp only [joint,dite_eq_left hb]
  exact (halves b hb u).balance A ha sz

theorem terminal_joint : (joint halves).Terminal := by
  intro b hb r u o ho
  simp only [joint,dite_eq_left hb]
  exact (halves b hb u).terminal r o ho

theorem assemble (h : ∀ b : Window X, b.valid → ∀ u, Nonempty (Half b S u)) :
    ∃ L : Table X S, L.Ordered ∧ L.Balanced ∧ L.Terminal := by
  let f := fun b hb u => Classical.choice (h b hb u)
  exact ⟨joint f,ordered f,balanced f,terminal_joint f⟩

#print axioms pick_mem
#print axioms pick_peak
#print axioms nested_pick
#print axioms bounds_pick
#print axioms ordered
#print axioms balanced
#print axioms terminal_joint
#print axioms assemble
end Half

omit [DecidableEq X] [Fintype S] in
theorem Table.endpoint_of_boundary {L : Table X S} (ord : L.Ordered) (endpt : L.Terminal)
    {t : Window X} (v : t.valid) (s : S) (u : Bool) (A : Finset X)
    (sub : A ⊆ t.sites) (size : A.card = t.level u) :
    L.side t s u (L.owner t s A) = A := by
  have mem : t.contains A := ⟨sub,by rw [size]; exact t.boundary u⟩
  have o := L.mem _ v s A mem.1 mem.2
  have same := (endpt _ v s u _ o).2.trans size.symm
  have h := ord.bounds _ v s A mem
  cases u with
  | false => exact eq_of_subset_of_card_le h.1 same.ge
  | true => exact (eq_of_subset_of_card_le h.2 same.le).symm

#print axioms Table.endpoint_of_boundary
end
end Reversal.Piece
