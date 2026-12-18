import PieceObserve

/-!
Along either half-band, counts weakly increase from the endpoint
toward the chosen maximum. No location of that maximum is assumed.
A half contains the peak itself and all ranks out to one endpoint.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section
variable {X : Type}

namespace Window
private theorem low {n i j : ℕ} (h : i ≤ j) (small : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le small)).trans ih

private theorem high {n i j : ℕ} (h : i ≤ j) (big : n / 2 ≤ i) :
    n.choose j ≤ n.choose i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ ih
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

variable (t : Window X) {i j : ℕ}

/-- This includes the central tie and bands wholly above the middle. -/
theorem up (h : t.base ≤ i) (hij : i ≤ j) (hj : j ≤ t.peak) :
    t.sites.card.choose i ≤ t.sites.card.choose j := by
  rcases le_total j (t.sites.card / 2) with small|big
  · exact low hij small
  have d := t.dominates i ⟨h,hij.trans (hj.trans (mem_Icc.mp t.peak_mem).2)⟩
  rw [t.peak_card] at d
  exact d.trans (high hj big)

theorem down (h : t.peak ≤ i) (hij : i ≤ j) (hj : j ≤ t.base + t.span) :
    t.sites.card.choose j ≤ t.sites.card.choose i := by
  rcases le_total (t.sites.card / 2) i with big|small
  · exact high hij big
  have d := t.dominates j ⟨(mem_Icc.mp t.peak_mem).1.trans (h.trans hij),hj⟩
  rw [t.peak_card] at d
  exact d.trans (low h small)

def half (u : Bool) (A : Finset X) :=
  t.contains A ∧ if u then t.peak ≤ A.card else A.card ≤ t.peak

theorem half_peak (u : Bool) {o : Finset X} (ho : o ∈ t.peaks) : t.half u o := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ho
  refine ⟨⟨sub,?_⟩,?_⟩
  · rw [sz]
    exact mem_Icc.mp t.peak_mem
  rw [sz]
  split <;> exact le_rfl

#print axioms up
#print axioms down
#print axioms half_peak
end Window

structure Half [DecidableEq X] (t : Window X) (S : Type) [Fintype S] (u : Bool) where
  owner : S → Finset X → Finset X
  side : S → Finset X → Finset X
  mem : ∀ s A, t.half u A → owner s A ∈ t.peaks
  peak : ∀ s o, o ∈ t.peaks → owner s o = o
  nested : ∀ s A B, t.half u A → t.half u B → owner s A = owner s B → A ⊆ B ∨ B ⊆ A
  bounds : ∀ s A, t.half u A →
    if u then A ⊆ side s (owner s A) else side s (owner s A) ⊆ A
  terminal : ∀ s o, o ∈ t.peaks → side s o ⊆ t.sites ∧ (side s o).card = t.level u
  balance : ∀ A ⊆ t.sites, A.card = t.level u →
    Fintype.card S * t.peaks.card / (t.sites.card.choose A.card) ≤
      ∑ s, (fibre t.peaks (side s) A).card

end
end Reversal.Piece
