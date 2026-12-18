import WordTests
import RowRare

/-! Combining the two local tests. The Gram average is weighted by the
number of ordinary rows on each side, even when these counts differ.
The second side measures every marker and every unallocated site. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section

private theorem weighted_halves {u v x y c ξ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : |x/u - c| ≤ ξ) (hy : |y/v - c| ≤ ξ) :
    |(x+y)/(u+v) - c| ≤ ξ := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hu,div_le_iff₀ hu] at hx
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hv,div_le_iff₀ hv] at hy
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (add_pos hu hv),
    div_le_iff₀ (add_pos hu hv),mul_add,mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K) (I : Finset β)
  {T L ξ δ a : ℝ} {y z : X → W r P}

private theorem local_score {s : Finset X} (agree : ∀ x ∈ s, y x = z x) (u : W r P) :
    BlockMean.score s u y = BlockMean.score s u z := by
  unfold BlockMean.score
  exact congrArg (· / Real.sqrt (s.card:ℝ)) (sum_congr rfl fun i hi => by rw [agree i hi])

variable [Fintype X]

theorem rows_local {s : Finset X} (inc : ∀ i ∈ I, B.row i ⊆ s)
    (agree : ∀ x ∈ s, y x = z x) (pass : B.rowsOK s I T L ξ y) :
    B.rowsOK s I T L ξ z := by
  have eq (i : β) (hi : i ∈ I) (u : W r P) :
      BlockMean.score (B.row i) u z = BlockMean.score (B.row i) u y :=
    (local_score (fun x hx => agree x (inc i hi hx)) u).symm
  refine ⟨?_,?_,?_⟩
  · intro j
    have e : rankError rank s z j = rankError rank s y j :=
      sum_congr rfl fun i hi => by rw [agree i hi]
    rw [e]
    exact pass.1 j
  · intro i hi u
    rw [eq i hi u]
    exact pass.2.1 i hi u
  · intro u v
    have e : B.gramError I z u v = B.gramError I y u v := by
      unfold gramError
      congr 2
      exact sum_congr rfl fun i hi => by rw [eq i hi u,eq i hi v]
    rw [e]
    exact pass.2.2 u v

variable [Fintype β]

theorem extras_local (agree : ∀ x, x ∉ B.rowSites I → y x = z x)
    (pass : B.extraOK L δ y) : B.extraOK L δ z := by
  constructor
  · intro u
    have eq : BlockMean.score B.residualSites u y = BlockMean.score B.residualSites u z :=
      local_score (fun x hx => agree x (B.residual_right I hx)) u
    rw [← eq]
    exact pass.1 u
  · intro j u
    have eq : (∑ i ∈ B.mark j, BlockMean.delta u (z i)) =
        ∑ i ∈ B.mark j, BlockMean.delta u (y i) :=
      sum_congr rfl fun i hi => by rw [agree i (B.marker_right I hi)]
    rw [eq]
    exact pass.2 j u

theorem good_halves (hi : 0 < I.card) (hj : 0 < (Iᶜ : Finset β).card)
    (left : B.rowsOK (B.rowSites I) I T L ξ y)
    (right : B.rowsOK (B.rowSites I)ᶜ Iᶜ T L ξ y ∧ B.extraOK L δ y) :
    B.globalOK T L ξ δ y := by
  refine ⟨?_,?_,?_,right.2⟩
  · intro j
    rw [rankError,← sum_add_sum_compl (B.rowSites I)]
    refine (abs_add_le _ _).trans ((add_le_add (left.1 j) (right.1.1 j)).trans ?_)
    exact le_of_eq (by ring)
  · intro i
    by_cases h : i ∈ I
    · exact left.2.1 i h
    exact right.1.2.1 i (mem_compl.mpr h)
  · intro u v
    rw [gramError,← sum_add_sum_compl I,card_univ,← card_add_card_compl I,Nat.cast_add]
    exact weighted_halves (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hj)
      (left.2.2 u v) (right.1.2.2 u v)

omit [Fintype β] in
private theorem rare_transfer {U V : Finset (X → W r P)}
    (h : rare U a) (e : ∀ x, x ∈ U ↔ x ∈ V) : rare V a := by
  rwa [← Finset.ext e]

theorem rare_halves [Nonempty P] (hi : 0 < I.card) (hj : 0 < (Iᶜ : Finset β).card)
    (l : rare (univ.filter fun y => ¬ B.rowsOK (B.rowSites I) I T L ξ y) a)
    (rgt : rare (univ.filter fun y =>
      ¬ (B.rowsOK (B.rowSites I)ᶜ Iᶜ T L ξ y ∧ B.extraOK L δ y)) a) :
    ∃ (U : Finset (B.RowLeft I → W r P)) (V : Finset (B.RowRight I → W r P)),
      rare U a ∧ rare V a ∧ ∀ z, ¬ B.globalOK T L ξ δ z →
      (fun i => z ((B.rowSplit I).symm (.inl i))) ∈ U ∨
      (fun i => z ((B.rowSplit I).symm (.inr i))) ∈ V := by
  refine B.split_rare (a := a) I (fun y => ¬ B.rowsOK (B.rowSites I) I T L ξ y)
    (fun y => ¬ (B.rowsOK (B.rowSites I)ᶜ Iᶜ T L ξ y ∧ B.extraOK L δ y))
    ?_ ?_ ?_ ?_ (fun y => ¬ B.globalOK T L ξ δ y) ?_
  · intro y z agree bad pass
    exact bad (B.rows_local I (fun _ h _ hx => (B.row_position I hx).mpr h)
      (fun x hx => (agree x hx).symm) pass)
  · intro y z agree bad pass
    refine bad ⟨B.rows_local Iᶜ ?_ (fun x hx => (agree x (mem_compl.mp hx)).symm) pass.1,
      B.extras_local I (fun x hx => (agree x hx).symm) pass.2⟩
    exact fun _ h _ hx => mem_compl.mpr (mt (B.row_position I hx).mp (mem_compl.mp h))
  · apply rare_transfer l
    intro x
    simp
  · apply rare_transfer rgt
    intro x
    simp
  intro z fail
  by_cases left : B.rowsOK (B.rowSites I) I T L ξ z
  · exact Or.inr fun right => fail (B.good_halves I hi hj left right)
  exact Or.inl left

#print axioms rows_local
#print axioms extras_local
#print axioms good_halves
#print axioms rare_halves
end
end Tickets.Deck.Space
