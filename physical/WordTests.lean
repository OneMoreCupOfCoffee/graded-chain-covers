import RowSplit
import BlockMean
import RevGram

/-! Tests on independent uniform words, before decoding any row.
Each half checks sums relative to its own expectation. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K)

def observable (rank : P → ℕ) (j : Fin r) (x : W r P) : ℝ := rank (x.val j)

def rankError (rank : P → ℕ) (s : Finset X) (y : X → W r P) (j : Fin r) :=
  ∑ i ∈ s, (observable rank j (y i) - mean (observable rank j))

def gramError (I : Finset β) (y : X → W r P) (a b : W r P) :=
  (∑ i ∈ I, BlockMean.score (B.row i) a y * BlockMean.score (B.row i) b y) / (I.card:ℝ) -
    gammaEntry (1/(Fintype.card (W r P):ℝ)) a b

def rowsOK (s : Finset X) (I : Finset β) (T L ξ : ℝ) (y : X → W r P) :=
  (∀ j, |rankError rank s y j| ≤ T * Real.sqrt (Fintype.card X:ℝ)/4) ∧
  (∀ i ∈ I, ∀ a, |BlockMean.score (B.row i) a y| ≤ L) ∧
  (∀ a b, |B.gramError I y a b| ≤ ξ)

variable [Fintype β]

def extraOK (L δ : ℝ) (y : X → W r P) :=
  (∀ a, |BlockMean.score B.residualSites a y| ≤ L) ∧
  (∀ j, ∀ a : W r P, |∑ i ∈ B.mark j, BlockMean.delta a (y i)| ≤
    δ * ((B.mark j).card:ℝ)/Fintype.card (W r P))

def globalOK (T L ξ δ : ℝ) (y : X → W r P) :=
  (∀ j, |rankError rank univ y j| ≤ T * Real.sqrt (Fintype.card X:ℝ)/2) ∧
  (∀ i a, |BlockMean.score (B.row i) a y| ≤ L) ∧
  (∀ a b, |B.gramError univ y a b| ≤ ξ) ∧ B.extraOK L δ y

omit [Fintype X] in
theorem score_counts (s : Finset X) (a : W r P) (y : X → W r P) :
    BlockMean.score s a y =
    (((s.filter fun i => y i = a).card:ℝ) - s.card/(Fintype.card (W r P):ℝ)) /
      Real.sqrt (s.card:ℝ) := by
  unfold BlockMean.score BlockMean.delta
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one_div]
  congr 2
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : y i = a <;> simp [h]

#print axioms score_counts
end
end Tickets.Deck.Space
