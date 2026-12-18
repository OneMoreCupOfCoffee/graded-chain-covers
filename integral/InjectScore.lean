import InjectDrift
import Mathlib.Algebra.BigOperators.Fin

/-! A remaining-injection potential with one price per pair of columns. -/
namespace Simultaneous
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {p : ℕ} {S U : Finset I} {f δ H : ℝ}

def pairCost (S : Finset I) (z y : I → ℝ) (f δ H : ℝ) : ℝ :=
  (avg S (fun i => z i*y i) + loss f δ H)/S.card

def score (S U : Finset I) (z : Fin p → I → ℝ) (f δ H : ℝ) : ℝ :=
  (∑ j, (avg U (z j) - 2*H^2)) -
    ∑ j : Fin p, ∑ k : Fin p, if j < k then pairCost S (z j) (z k) f δ H else 0

theorem score_succ (S U : Finset I) (z : Fin (p+1) → I → ℝ) (f δ H : ℝ) (i : I) :
    score S (U.erase i) (fun j : Fin p => z j.succ) f δ H - score S U z f δ H + 1 =
      (1-avg U (z 0)+2*H^2) +
      ∑ j : Fin p, (avg (U.erase i) (z j.succ) - avg U (z j.succ) +
        pairCost S (z 0) (z j.succ) f δ H) := by
  simp only [score,Fin.sum_univ_succ,ite_false,Fin.succ_pos,ite_true,
    Fin.not_lt_zero,Fin.succ_lt_succ_iff,zero_add,sum_add_distrib,sum_sub_distrib]
  ring

private theorem first_cost {m : ℝ} (small : |m| ≤ 1/4) (h : |m| ≤ H) :
    1 ≤ (1+m)*(1-m+2*H^2) := by
  have pos : (1:ℝ)/2 ≤ 1 + m := by linarith only [(abs_le.mp small).1]
  have sq : m^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [sq,mul_le_mul_of_nonneg_right pos (sq_nonneg H)]

theorem score_payment (z : Fin (p+1) → I → ℝ) (sub : U ⊆ S) (h : 1 < U.card)
    (enough : (S.card:ℝ)/2 ≤ U.card-1)
    (few : (S.card:ℝ) - (U.card-1) ≤ S.card * f)
    (hf : 0 ≤ f) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (hz : ∀ j, ∀ i ∈ S, |z j i| ≤ δ) (hm : ∀ j, |avg U (z j)| ≤ H) :
    (U.card:ℝ) ≤ ∑ i ∈ U, (1+z 0 i) *
      (score S (U.erase i) (fun j : Fin p => z j.succ) f δ H - score S U z f δ H + 1) := by
  have hu : 0 < U.card := by omega
  have first : (U.card:ℝ) ≤
      ∑ i ∈ U, (1+z 0 i)*(1-avg U (z 0)+2*H^2) := by
    have bound := (avg_abs hu fun i hi => hz 0 i (sub hi)).trans small
    have paid := mul_le_mul_of_nonneg_left (first_cost bound (hm 0))
      (show 0 ≤ (U.card:ℝ) by positivity)
    rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← avg_times hu]
    linarith only [paid]
  simp only [score_succ, mul_add _ (1-avg U (z 0)+2*H^2), mul_sum]
  rw [sum_add_distrib]
  rw [sum_comm (t:=univ) (s:=U)]
  refine le_add_of_le_of_nonneg first (sum_nonneg fun j _ => ?_)
  exact drift sub h enough few hf hd small (hz 0) (hz j.succ) (hm 0) (hm j.succ)

#print axioms score_succ
#print axioms first_cost
#print axioms score_payment
end
end Simultaneous
