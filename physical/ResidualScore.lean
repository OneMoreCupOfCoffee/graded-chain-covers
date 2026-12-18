import WordSpan
import Qualify

/-! Centered rank error admits two exact descriptions. The letter
projection works on any set of sites, including the empty residual.
On the full word the signed crossing count absorbs the entire width
of every fully crossed slot. Only the current slot and the marker
steps remain in the deterministic bound. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}

theorem rank_project (rank : P → ℕ) (s : Finset X) (z : X → W r P) (a : Fin r) :
    Real.sqrt (s.card:ℝ) * proj (rankF rank a) (fun x => BlockMean.score s x z) =
      rankError rank s z a := by
  by_cases e : s = ∅
  · simp [e,rankError]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have hn : Real.sqrt (s.card:ℝ) ≠ 0 := by positivity
  have one (i : X) :
      (∑ x, rankF rank a x * BlockMean.delta x (z i)) =
        observable rank a (z i) - mean (observable rank a) := by
    simp only [BlockMean.delta,mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true,← sum_div,mul_one_div]
    rfl
  unfold proj BlockMean.score
  simp only [← mul_div_assoc,← sum_div,mul_div_cancel₀ _ hn,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => one i

theorem projection_cap {cap : ℝ} (f : W r P → ℝ)
    (v : W r P → ℝ) (h : ∀ x, |v x| ≤ cap) :
    |proj f v| ≤ cap * (∑ x, |f x|) := by
  rw [mul_comm,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

variable [Fintype X] [Nonempty β] [Nonempty S] [AddCommGroup H]
  (B : Space A X β S H K) {z : X → W r P} {C : ℝ}

theorem rank_crossing (box : B.inBox z) (inj : B.distinctRows z)
    (close : ∀ j, |(B.level j:ℝ) - Fintype.card X * mean (observable rank j)| ≤ C)
    (a : Fin r) :
    |rankError rank univ z a - (B.span:ℝ) * crossings (B.request z box inj) a| ≤
      C + K + B.span := by
  have addr : |(B.coordinate z a:ℝ)| ≤ (K:ℝ) := by
    have hc := (B.inBox_iff z).mp box a
    rw [Reversal.Walk.bands,mem_Ico] at hc
    rw [abs_le]
    exact_mod_cast And.intro hc.1 hc.2.le
  have split : (B.difference z a:ℝ) =
      ((B.span:ℝ)+1) * (B.coordinate z a:ℝ) + B.offset z a := by
    rw [difference,B.split_rank]
    push_cast
    ring
  have rem : |(B.offset z a:ℝ) + B.span *
      ((B.coordinate z a:ℝ) - crossings (B.request z box inj) a)| ≤ B.span := by
    have ho : (B.offset z a:ℝ) ≤ B.span := Nat.cast_le.mpr (B.offset_le z a)
    rw [crossing_exact]
    change |(B.offset z a:ℝ) + B.span * ((B.coordinate z a:ℝ) -
      (if 0 ≤ B.coordinate z a then (B.coordinate z a:ℝ)
       else (B.coordinate z a:ℝ)+1))| ≤ B.span
    have hp := Nat.cast_nonneg (α:=ℝ) (B.offset z a)
    split <;> rw [abs_le] <;> constructor <;> linarith only [ho,hp]
  rw [B.difference_real] at split
  rw [show rankError rank univ z a - (B.span:ℝ) * crossings (B.request z box inj) a =
      ((B.level a:ℝ) - Fintype.card X * mean (observable rank a) + (B.coordinate z a:ℝ)) +
        ((B.offset z a:ℝ) + B.span *
          ((B.coordinate z a:ℝ) - crossings (B.request z box inj) a)) by
      linarith only [split]]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (close a) addr)) rem)

#print axioms rank_project
#print axioms projection_cap
#print axioms rank_crossing
end
end Tickets.Deck.Space
