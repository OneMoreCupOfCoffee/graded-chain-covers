import Boolean
import PieceShape

/-! Convert an indexed one-sided partition into the ordinary-row
interface, using actual peak subsets and actual endpoint fibres. -/
namespace BandSampler
open Finset Reversal.Piece
open scoped Classical
noncomputable section

variable {X Z S : Type} [DecidableEq X] [Preorder Z] [Fintype S]

theorem physical (t : Window X) (u : Bool) (n : ℕ) (r : ℕ → ℕ) (j : Finset X → ℕ)
    (z : Finset X → Z) (ord : ∀ A B, z A ≤ z B → if u then B ⊆ A else A ⊆ B)
    (top : r n = t.peak) (end_sz : r 0 = t.level u)
    (range : ∀ A, t.half u A → j A ≤ n ∧ r (j A) = A.card)
    (peak : ∀ A : Finset X, A.card = t.peak → j A = n)
    (p : Partition S n (L:=fun i => Level t.sites (r i)) (fun _ x => z x.val)) :
    Nonempty (Half t S u) := by
  let H (i : ℕ) := t.sites.powersetCard (r i)
  let own (s : S) (A : Finset X) :=
    if h : A ∈ H (j A) then (p.owner s (j A) ⟨A,h⟩).val else ∅
  let side (s : S) (A : Finset X) :=
    if h : A ∈ H n then (p.side s ⟨A,h⟩).val else ∅
  have hp : H n = t.peaks := by simp [H,top,Window.peaks]
  have belongs (A : Finset X) (h : t.half u A) : A ∈ H (j A) :=
    mem_powersetCard.mpr ⟨h.1.1,(range A h).2.symm⟩
  refine ⟨⟨own,side,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s A h
    rw [← hp,show own s A = _ from dite_eq_left (belongs A h)]
    exact (p.owner s _ _).property
  · intro s A h
    have k := peak A (mem_powersetCard.mp h).2
    rw [← hp] at h
    dsimp only [own]
    rw [k,dite_eq_left h,p.peak]
  · intro s A B ha hb e
    dsimp only [own] at e
    rw [dite_eq_left (belongs A ha),dite_eq_left (belongs B hb)] at e
    rcases le_total (j A) (j B) with ij|ji
    · have chain := p.nested s _ _ ij (range B hb).1 _ _ (Subtype.ext e)
      have c := ord A B chain
      split at c
      · exact Or.inr c
      exact Or.inl c
    have chain := p.nested s _ _ ji (range A ha).1 _ _ (Subtype.ext e.symm)
    have c := ord B A chain
    split at c
    · exact Or.inl c
    exact Or.inr c
  · intro s A h
    have eq : own s A = (p.owner s (j A) ⟨A,belongs A h⟩).val :=
      dite_eq_left (belongs A h)
    rw [eq]
    dsimp only [side]
    rw [dite_eq_left (p.owner s (j A) ⟨A,belongs A h⟩).property]
    exact ord _ _ (p.bounds s (j A) (range A h).1 ⟨A,belongs A h⟩)
  · intro s o ho
    rw [← hp] at ho
    dsimp only [side]
    rw [dite_eq_left ho,← end_sz]
    exact mem_powersetCard.mp (p.side s ⟨o,ho⟩).property
  intro A ha ca
  have atEnd : A ∈ H 0 := mem_powersetCard.mpr ⟨ha,ca.trans end_sz.symm⟩
  let e : Level t.sites (r 0) := ⟨A,atEnd⟩
  have h := (p.balanced e).1
  conv_lhs at h => rw [level_card,level_card,top,← t.peak_card,end_sz,← ca]
  refine h.trans (le_of_eq (sum_congr rfl fun s _ => ?_))
  rw [fibre,← hp,card_filter,← sum_attach (H n)]
  apply sum_congr rfl
  intro x _
  have eq : side s x.val = (p.side s x).val := dite_eq_left x.property
  rw [eq]
  by_cases same : p.side s x = e
  · rw [ite_eq_left same,ite_eq_left (congrArg Subtype.val same)]
  rw [ite_eq_right same,ite_eq_right (fun h => same (Subtype.ext h))]

#print axioms physical
end
end BandSampler
