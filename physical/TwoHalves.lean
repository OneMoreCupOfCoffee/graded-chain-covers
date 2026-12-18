import LiftBox
import Contract
import BinomialPeak

/-! Freeze either part of a bad word and pay for a free rectangular
cover only on the other coordinates. The split may respect entire rows. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] {r : ℕ}

variable {Y Z : Type}

def Localized (R : (X → W r P) → Prop) (price : ℝ) : Prop :=
  ∃ (Y Z : Type) (s : X ≃ Y ⊕ Z) (U : Finset (Y → W r P)) (V : Finset (Z → W r P))
    (C : Finset (Rectangle Y P r)) (D : Finset (Rectangle Z P r)),
    (∀ y, ∃ A ∈ C, A.inside y) ∧ (∀ z, ∃ A ∈ D, A.inside z) ∧
    (∀ z, R z → (fun i => z (s.symm (.inl i))) ∈ U ∨ (fun i => z (s.symm (.inr i))) ∈ V) ∧
    ((U.card * (∑ A ∈ D, A.fee) + V.card * (∑ A ∈ C, A.fee) : ℕ):ℝ) ≤ price

theorem localize {R : (X → W r P) → Prop} {price : ℝ} (h : Localized R price) :
    ∃ E : Finset (Rectangle X P r), (∀ z, R z → ∃ A ∈ E, A.inside z) ∧
      ((∑ A ∈ E, A.fee : ℕ):ℝ) ≤ price := by
  obtain ⟨Y,Z,s,U,V,C,D,fullY,fullZ,bad,pay⟩ := h
  obtain ⟨F,frozen,fy⟩ := Rectangle.lift_family s U D fullZ
  obtain ⟨G,right,gz⟩ := Rectangle.lift_family (s.trans (Equiv.sumComm Y Z)) V C fullY
  refine ⟨F ∪ G,?_,le_trans (Nat.cast_le.mpr ?_) pay⟩
  · intro z hz
    rcases bad z hz with first|second
    · obtain ⟨A,mem,ok⟩ := frozen z first
      exact ⟨A,mem_union_left _ mem,ok⟩
    obtain ⟨A,mem,ok⟩ := right z second
    exact ⟨A,mem_union_right _ mem,ok⟩
  have eq : (∑ A ∈ F ∪ G, A.fee) + (∑ A ∈ F ∩ G, A.fee) =
      (∑ A ∈ F, A.fee) + ∑ A ∈ G, A.fee := sum_union_inter
  exact (Nat.le_add_right _ _).trans (eq.le.trans (Nat.add_le_add fy gz))

#print axioms localize
end
end Tickets.Deck.Space
