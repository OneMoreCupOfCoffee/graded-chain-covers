import Injection

/-!
A single second moment of the total signal in a row controls all the pair prices.
The resulting condition for a lower bound on the injection average involves
only the row total and the existing entry and column-mean caps.
-/
namespace Simultaneous
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {p : ℕ} {f δ H a η : ℝ}

theorem pair_triangle (c : Fin p → Fin p → ℝ) (symm : ∀ j k, c j k = c k j) :
    2 * (∑ j, ∑ k, if j < k then c j k else 0) + ∑ j, c j j = ∑ j, ∑ k, c j k := by
  have hdiag : (∑ j, c j j) = ∑ j, ∑ k, if j = k then c j k else 0 := by simp
  have hflip : (∑ j, ∑ k, if j < k then c j k else 0) =
      ∑ j, ∑ k, if k < j then c j k else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [symm k j]
  rw [two_mul,hdiag]
  conv_lhs => lhs; rhs; rw [hflip]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h]
  · simp [h,h.ne',not_lt.mpr h.le]

theorem pair_total (S : Finset I) (z : Fin p → I → ℝ) (f δ H : ℝ) :
    (∑ j, ∑ k, pairCost S (z j) (z k) f δ H) =
      (avg S (fun i => (∑ j, z j i)^2) + (p:ℝ)^2 * loss f δ H) / S.card := by
  have h : (∑ j, ∑ k, avg S (fun i => z j i * z k i)) =
      avg S (fun i => (∑ j, z j i)^2) := by
    simp only [avg, ← sum_div]
    congr 1
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm (s := S) (t := univ)]
    exact sum_congr rfl fun j _ => sum_comm
  simp only [pairCost,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,h]
  ring

theorem score_identity (S : Finset I) (z : Fin p → I → ℝ) (f δ H : ℝ) :
    score S S z f δ H =
      (∑ j, avg S (z j)) - avg S (fun i => (∑ j, z j i)^2) / (2*(S.card:ℝ))
        - 2*p*H^2 - (p:ℝ)^2 * loss f δ H / (2*(S.card:ℝ))
        + (∑ j, pairCost S (z j) (z j) f δ H) / 2 := by
  have symm : ∀ j k, pairCost S (z j) (z k) f δ H = pairCost S (z k) (z j) f δ H := by
    intro j k
    simp only [pairCost, mul_comm (z j _)]
  have tri := pair_triangle _ symm
  rw [pair_total,add_div] at tri
  rw [score,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  simp only [div_mul_eq_div_div, mul_comm 2 (S.card:ℝ)]
  linarith only [tri]

theorem score_lower (S : Finset I) (z : Fin p → I → ℝ) (H : ℝ) (hf : 0 ≤ f) (hd : 0 ≤ δ) :
    (∑ j, avg S (z j)) - avg S (fun i => (∑ j, z j i)^2) / (2*(S.card:ℝ))
      - 2*p*H^2 - (p:ℝ)^2 * loss f δ H / (2*(S.card:ℝ)) ≤ score S S z f δ H := by
  rw [score_identity]
  refine le_add_of_nonneg_right (div_nonneg (sum_nonneg fun j _ => ?_) (by norm_num))
  simp only [pairCost,avg,← pow_two,loss]
  positivity

theorem injection_aggregate (S : Finset I) (z : Fin p → I → ℝ)
    (hS : 0 < S.card) (hp : 2*p ≤ S.card) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (hz : ∀ j, ∀ i ∈ S, |z j i| ≤ δ) (hm : ∀ j, |avg S (z j)| ≤ a)
    (balance : avg S (fun i => (∑ j, z j i)^2) / (2*(S.card:ℝ)) - η ≤ ∑ j, avg S (z j)) :
    let f := (p:ℝ) / S.card
    let H := a+4*f*δ
    Real.exp (-η - 2*p*H^2 - (p:ℝ)^2 * loss f δ H / (2*(S.card:ℝ))) ≤
      (∑ e : Fin p ↪ ↥S, ∏ j, (1+z j (e j).val)) / Fintype.card (Fin p ↪ ↥S) := by
  dsimp only
  refine le_trans (Real.exp_le_exp.mpr ?_) (injection_lower S z hS hp hd small hz hm)
  refine le_trans ?_ (score_lower S z _ (by positivity) hd)
  linarith only [balance]

#print axioms pair_triangle
#print axioms pair_total
#print axioms score_identity
#print axioms score_lower
#print axioms injection_aggregate
end
end Simultaneous
