import HitLaw
import CentralPrice
import RevEnd

/-!
The traversed slots may go in either direction. The endpoint counts
determine all likelihood ratios. There is no likelihood lower bound
among the hypotheses.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X W M J D S β : Type} [DecidableEq X] [Fintype M] [Fintype J]
  [Fintype W] [Fintype D] [Fintype β] {p q : ℕ}

/-- A moves down to A-w or B moves up to B+w. -/
def shiftedCounts (t : Endpoint D S) (d : D) (A B w : ℕ) : Prop :=
  t.size d = A+B ∧ ((t.seen d = A ∧ t.start d = A-w) ∨
    (t.seen d = B ∧ t.start d = B+w))

omit [Fintype D] in
theorem counts_ratio (t : Endpoint D S) (d : D) {A B w : ℕ} (stock : w ≤ A)
    (counts : shiftedCounts t d A B w) : t.ratio d = binRatio A B w := by
  obtain ⟨size,cs⟩ := counts
  rcases cs with ⟨a,b⟩|⟨a,b⟩
  · rw [Endpoint.ratio,size,a,b,bin_symmetric A B w stock]
  rw [Endpoint.ratio,size,a,b,binRatio]

theorem exact_likelihood (g : J ↪ β) (e : Ends p q β D S)
    (R : ReverseData W β J D p) (rows : R.S = available g) :
    R.likelihood (fun j t i => (e.moved j i).ratio t) = injPrice g e := by
  unfold ReverseData.likelihood injPrice
  rw [rows]
  simp only [mean,Ends.product,Ends.z,add_sub_cancel,Simultaneous.avg,card_univ]

variable {w : ℕ} {ρ : ℝ}
theorem real_price [Nonempty D] (g : J ↪ β) (e : Ends p q β D S)
    (R : ReverseData W β J D p) (rows : R.S = available g)
    (law : R.ShiftLaw w ρ)
    (counts : ∀ j t, ∀ i ∈ R.S, shiftedCounts (e.moved j i) t
      (law.count i (R.src j t)) (law.count i (R.dst j t)) w) :
    Real.exp (R.exponent (R.remainder w ρ)) ≤ injPrice g e := by
  rw [← exact_likelihood g e R rows]
  exact R.lower_binomial law _ (fun j t i hi =>
    counts_ratio _ _ (law.stock j t i hi) (counts j t i hi))

structure Sizes (r : Box M J X p q) (w K : ℕ) (δ η : ℝ) where
  scale : M → ℝ
  pos : ∀ m, 0 < scale m
  highs : ∀ m, |((r.sites (.inl m)).card:ℝ) - scale m| ≤ δ * scale m
  lows : ∀ m, |((r.other m).card:ℝ) - scale m| ≤ δ * scale m
  moves : ∀ m, (r.steps m:ℝ) ≤ δ * scale m
  budget : ∑ m, r.steps m ≤ K
  peak : J → ℕ
  init : ∀ j, r.initial j ≤ (r.sites (.inr (.inl j))).card
  high : ∀ j, peak j ≤ (r.sites (.inr (.inl j))).card
  count : ∀ j, r.pieces j = (r.sites (.inr (.inl j))).card.choose (peak j)
  near : ∀ j, r.initial j ≤ peak j + w ∧ peak j ≤ r.initial j+w
  middle : ∀ j, |2 * (r.initial j : ℝ) - (r.sites (.inr (.inl j))).card| ≤
      η * (r.sites (.inr (.inl j))).card

theorem volume_lower {δ η : ℝ} {K : ℕ} (hd : 0 ≤ δ) (sd : δ ≤ 1/4)
    (he : 0 ≤ η) (se : η ≤ 1/2) {r : Box M J X p q} (s : Sizes r w K δ η) :
    (1-4*δ)^K * (1-2*η)^(w*Fintype.card J) ≤ r.mark * r.central := by
  have bm := (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-4*δ)
    (by linarith) s.budget).trans
      (r.mark_regular s.scale s.pos hd sd s.highs s.lows s.moves)
  have bc := r.central_regular s.peak w he se s.init s.high s.count s.near s.middle
  exact mul_le_mul bm bc (pow_nonneg (by linarith) _) ((pow_nonneg (by linarith) _).trans bm)

#print axioms counts_ratio
#print axioms exact_likelihood
#print axioms real_price
#print axioms volume_lower
end
end Reversal
