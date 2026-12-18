import RowsTail
import ExtraTail
import HalfJoin

/-! Two fixed sets of excluded half-words cover the failure of
the global tests. They are independent of all decoder permutations. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal BlockMean
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Nonempty P] [Fintype X]
  [Fintype β] [Fintype S] [Fintype H] [Nonempty β] [Nonempty S] [AddCommGroup H]
  {rank : P → ℕ} {r K b m w : ℕ} {A : Deck rank r} {ℓ : Fin r → ℤ}
  {B : Space A X β S H K} {T L ξ δ a : ℝ}

private theorem rare_prob (p : (X → W r P) → Prop)
    [d : DecidablePred p] (hp : prob p ≤ a) : rare (univ.filter p) a := by
  have eq : @Finset.filter _ p d univ = @Finset.filter _ p (fun i => Classical.propDecidable (p i)) univ := by
    ext z
    simp only [mem_filter]
  rw [eq]
  exact rare_of_prob p hp

private theorem thirds {n i j : ℕ} (hn : 12 ≤ n) (hi : i = n/2) (hj : j = n-i) :
    0 < i ∧ 0 < j ∧ n ≤ 3*i ∧ n ≤ 3*j := by omega

set_option maxHeartbeats 350000 in
theorem Prepared.usual (h : B.Prepared b m w ℓ)
    (many : 12 ≤ Fintype.card β) (cover : 5 * Fintype.card X ≤ 6 * Fintype.card β * b)
    (pos : 0 < Fintype.card X) (hb : 0 < b) (hr : 0 < r) (hm : 0 < m)
    (ht : 0 < T) (hx : 0 < ξ) (hd : 0 < δ)
    (bill : rowsBill rank r (Fintype.card β) T L ξ +
      extraBill (Fintype.card (W r P)) r (Fintype.card H) m L δ ≤ a) :
    ∃ (I : Finset β) (U : Finset (B.RowLeft I → W r P)) (V : Finset (B.RowRight I → W r P)),
      Fintype.card X ≤ 3*Fintype.card (B.RowLeft I) ∧
      Fintype.card X ≤ 3*Fintype.card (B.RowRight I) ∧
      rare U a ∧ rare V a ∧ ∀ z, ¬ B.globalOK T L ξ δ z →
      (fun i => z ((B.rowSplit I).symm (.inl i))) ∈ U ∨
      (fun i => z ((B.rowSplit I).symm (.inr i))) ∈ V := by
  obtain ⟨I,_,half⟩ := exists_subset_card_eq (s:=(univ : Finset β))
    (show Fintype.card β/2 ≤ (univ : Finset β).card by rw [card_univ]; omega)
  have other : (Iᶜ : Finset β).card = Fintype.card β - I.card := card_compl I
  obtain ⟨hi,hj,yi,zj⟩ := thirds many half other
  have rows (i : β) : 0 < (B.row i).card := by rw [h.rows]; exact hb
  have hs : 0 < B.residualSites.card := by
    let j : Fin r × H := (⟨0,hr⟩,0)
    have incl : B.mark j ⊆ B.residualSites := fun _ hx => B.marker_residual hx
    exact lt_of_lt_of_le (by rw [h.marks]; exact hm) (card_le_card incl)
  have ex := B.extra_tail (L:=L) hm hs h.marks hd
  have first := B.rows_tail (L:=L) (B.rowSites I) I pos yi rows ht hx
  have second := B.rows_tail (L:=L) (B.rowSites I)ᶜ Iᶜ pos zj rows ht hx
  have cost := (add_le_add second ex).trans bill
  have nn : 0 ≤ prob (fun y => ¬ B.extraOK L δ y) := by unfold prob; positivity
  have left := rare_prob (fun y => ¬ B.rowsOK (B.rowSites I) I T L ξ y) (first.trans ((le_add_of_nonneg_right (nn.trans ex)).trans bill))
  have right : prob (fun y => ¬ (B.rowsOK (B.rowSites I)ᶜ Iᶜ T L ξ y ∧ B.extraOK L δ y)) ≤ a := by
    refine (prob_mono ?_).trans ((prob_or _ _).trans cost)
    intro y hy
    by_cases ok : B.rowsOK (B.rowSites I)ᶜ Iᶜ T L ξ y
    · exact Or.inr fun pass => hy ⟨ok,pass⟩
    exact Or.inl ok
  obtain ⟨U,V,hu,hv,bad⟩ := B.rare_halves I hi hj left (rare_prob (fun y => ¬ (B.rowsOK (B.rowSites I)ᶜ Iᶜ T L ξ y ∧ B.extraOK L δ y)) right)
  obtain ⟨py,pz⟩ := h.row_sizes I half many cover
  exact ⟨I,U,V,py,pz,hu,hv,bad⟩

#print axioms Prepared.usual
end
end Tickets.Deck.Space
