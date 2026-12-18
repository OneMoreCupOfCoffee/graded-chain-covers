import UnionTail
import WordTests
import BlockCov
import BlockTail
import RankTail

/-! A simultaneous bound on rank errors, ordinary counts and their
empirical covariance matrix. Each test is applied to uniform words
on the whole alphabet. The choice of sites and rows is deterministic. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}

def rankBill (rank : P → ℕ) (r : ℕ) : ℝ :=
  ∑ j : Fin r, 16 * (∑ x : W r P, (observable rank j x - mean (observable rank j))^2)

def rowsBill (rank : P → ℕ) (r B : ℕ) (T L ξ : ℝ) : ℝ :=
  let q := (Fintype.card (W r P):ℝ)
  rankBill rank r/T^2 + (B:ℝ)*q*(2*Real.exp 1 / Real.exp L) +
    q^2*(3*(48 * Real.exp 1)/((B:ℝ)*ξ^2))

variable [Nonempty P] [Fintype β] [Nonempty β]

theorem rows_tail (B : Space A X β S H K) (s : Finset X) (I : Finset β)
    (pos : 0 < Fintype.card X) (hi : Fintype.card β ≤ 3*I.card)
    (rows : ∀ i, 0 < (B.row i).card) {T L ξ : ℝ} (ht : 0 < T) (hx : 0 < ξ) :
    BlockMean.prob (fun y => ¬ B.rowsOK s I T L ξ y) ≤
      rowsBill rank r (Fintype.card β) T L ξ := by
  let _ : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  let q := (Fintype.card (W r P):ℝ)
  let R (j : Fin r) (y : X → W r P) :=
    T * Real.sqrt (Fintype.card X:ℝ)/4 < |rankError rank s y j|
  let C (i : β) (a : W r P) (y : X → W r P) := L < |BlockMean.score (B.row i) a y|
  let G (a b : W r P) (y : X → W r P) := ξ < |B.gramError I y a b|
  have u : BlockMean.prob (fun y => ∃ j, R j y) ≤ rankBill rank r/T^2 := by
    apply (BlockMean.prob_exists R).trans
    rw [rankBill,sum_div]
    exact sum_le_sum fun j _ => BlockMean.rank_tail s (observable rank j) pos ht
  have v : BlockMean.prob (fun y => ∃ i ∈ I, ∃ a, C i a y) ≤
      (Fintype.card β:ℝ)*q*(2*Real.exp 1 / Real.exp L) := by
    apply (BlockMean.prob_any I (fun i y => ∃ a, C i a y)).trans
    calc
      _ ≤ ∑ _ ∈ I, ∑ _ : W r P, (2*Real.exp 1 / Real.exp L) := by
        refine sum_le_sum fun i _ => (BlockMean.prob_exists (C i)).trans ?_
        exact sum_le_sum fun a _ => BlockMean.cap_tail (B.row i) (rows i) a L
      _ = (I.card:ℝ)*q*(2*Real.exp 1 / Real.exp L) := by
        rw [mul_assoc]
        simp only [sum_const,card_univ,nsmul_eq_mul,q]
      _ ≤ _ := by
        have nonneg : 0 ≤ q := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ I)) nonneg) (by positivity)
  have hb : 0 < Fintype.card β := Fintype.card_pos
  have ip : 0 < I.card := by omega
  have w : BlockMean.prob (fun y => ∃ a b, G a b y) ≤
      q^2 * (3*(48*Real.exp 1)/((Fintype.card β:ℝ)*ξ^2)) := by
    apply (BlockMean.prob_exists (fun a y => ∃ b, G a b y)).trans
    calc
      _ ≤ ∑ _ : W r P, ∑ _ : W r P, (3*(48*Real.exp 1)/((Fintype.card β:ℝ)*ξ^2)) := by
        refine sum_le_sum fun a _ => (BlockMean.prob_exists (G a)).trans ?_
        refine sum_le_sum fun b _ => ?_
        refine (BlockMean.covariance_tail I ip B.row (fun i _ => rows i)
          (fun i _ j _ ne => B.apart i j ne) BlockMean.fourth a b hx).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hr : (Fintype.card β:ℝ) ≤ 3*(I.card:ℝ) := by exact_mod_cast hi
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hr (sq_nonneg ξ))
          (by positivity : 0 ≤ 48 * Real.exp 1)).trans_eq (by ring)
      _ = _ := by
        simp only [sum_const,card_univ,nsmul_eq_mul,q,sq,mul_assoc]
  let U (y : X → W r P) := ∃ j, R j y
  let V (y : X → W r P) := ∃ i ∈ I, ∃ a, C i a y
  let D (y : X → W r P) := ∃ a b, G a b y
  refine (BlockMean.prob_mono (q := fun y => (U y ∨ V y) ∨ D y) ?_).trans ?_
  · intro y h
    by_contra no
    apply h
    refine ⟨fun j => le_of_not_gt (fun hj => no (.inl (.inl ⟨j,hj⟩))), ?_, ?_⟩
    · exact fun i hi' a => le_of_not_gt (fun ha => no (.inl (.inr ⟨i,hi',a,ha⟩)))
    exact fun a b => le_of_not_gt (fun h' => no (.inr ⟨a,b,h'⟩))
  exact (BlockMean.prob_or (fun y => U y ∨ V y) D).trans
    (add_le_add ((BlockMean.prob_or U V).trans (add_le_add u v)) w)

#print axioms rows_tail
end
end Tickets.Deck.Space
