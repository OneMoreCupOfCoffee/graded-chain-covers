import WordTests
import RowSaltPlan

/-! Passing the unconditional rank test puts every cut inside the
decoder box. The extra marker step supplies strict upper endpoints. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Filter
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K)

theorem eventually_word_span (C : ℝ) {T : ℕ} (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, 2*C ≤ (T:ℝ) * Real.sqrt (n:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*C)^2)
  refine (eventually_ge_atTop N).mono fun n hn => ?_
  have low : (2*C)^2 ≤ (n:ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
  have root : 2*C ≤ Real.sqrt n :=
    le_of_sq_le_sq (low.trans_eq (Real.sq_sqrt (Nat.cast_nonneg n)).symm) (Real.sqrt_nonneg _)
  have large : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T from hT)
  exact root.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) large)

theorem relabel_globalOK [Fintype β] (π : Fin r → Equiv.Perm β)
    (T L ξ δ : ℝ) (z : X → W r P) :
    (B.relabel π).globalOK T L ξ δ z ↔ B.globalOK T L ξ δ z := Iff.rfl

variable [Nonempty β] [Nonempty S] [AddCommGroup H]

theorem difference_real (z : X → W r P) (j : Fin r) :
    (B.difference z j:ℝ) = rankError rank univ z j -
      ((B.level j:ℝ) - Fintype.card X * mean (observable rank j)) := by
  change ((((∑ x, B.score x (z x)) j).1 - B.level j : ℤ):ℝ) = _
  simp only [Finset.sum_apply,Prod.fst_sum,score,Int.cast_sub,Int.cast_sum,Int.cast_natCast,
    rankError,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,observable]
  ring

theorem global_inBox [Fintype β] {z : X → W r P} {T L ξ δ C : ℝ}
    (good : B.globalOK T L ξ δ z)
    (center : ∀ j, |(B.level j:ℝ) - Fintype.card X * mean (observable rank j)| ≤ C)
    (small : 2*C ≤ T*Real.sqrt (Fintype.card X:ℝ))
    (width : T*Real.sqrt (Fintype.card X:ℝ) ≤ (K:ℝ) * B.span) : B.inBox z := by
  intro j
  have close : |(B.difference z j:ℝ)| ≤ (K:ℝ)*B.span := by
    rw [B.difference_real]
    refine (abs_sub _ _).trans ((add_le_add (good.1 j) (center j)).trans ?_)
    linarith only [small,width]
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr B.pos
  obtain ⟨lo,hi⟩ := abs_le.mp close
  constructor
  · have bound : -(K:ℝ)*((B.span:ℝ)+1) ≤ B.difference z j := by linarith only [hk,lo]
    exact_mod_cast bound
  have bound : (B.difference z j:ℝ) < (K:ℝ)*((B.span:ℝ)+1) := by linarith only [hk,hi]
  exact_mod_cast bound

#print axioms eventually_word_span
#print axioms relabel_globalOK
#print axioms difference_real
#print axioms global_inBox
end
end Tickets.Deck.Space
