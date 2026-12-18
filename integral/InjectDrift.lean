import InjectPrice

/-! The weighted change after one deletion has a cross-moment formula. -/
namespace Simultaneous
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {U S : Finset I} {z y : I → ℝ}

private theorem erase_mean (h : 1 < U.card) (y : I → ℝ) {i : I} (hi : i ∈ U) :
    ((U.card:ℝ)-1) * (avg (U.erase i) y - avg U y) = avg U y - y i := by
  have card := card_erase_of_mem hi
  have h' : 0 < U.card := by omega
  have sum := avg_times (show 0 < (U.erase i).card by omega) y
  rw [card,Nat.cast_sub h',Nat.cast_one] at sum
  rw [mul_sub,sum,sub_mul,avg_times h']
  linarith only [sum_erase_add _ y hi]

theorem erase_payment (h : 1 < U.card) {P : ℝ}
    (cost : avg U (fun i => z i*y i)-avg U z*avg U y ≤
      ((U.card:ℝ)-1)*(1+avg U z)*P) :
    0 ≤ ∑ i ∈ U, (1+z i) * (avg (U.erase i) y - avg U y + P) := by
  let v := (U.card:ℝ)-1
  have hu : 0 < U.card := by omega
  have hv : 0 < v := sub_pos.mpr (by exact_mod_cast h)
  have eq (i : I) (hi : i ∈ U) :
      v*((1+z i) * (avg (U.erase i) y - avg U y + P)) =
      (avg U y + v*P) + z i*(avg U y + v*P) - y i - z i*y i := by
    rw [mul_left_comm,mul_add,show v*(avg (U.erase i) y - avg U y) = avg U y - y i
      from erase_mean h y hi]
    ring
  apply le_of_mul_le_mul_left _ hv
  rw [mul_zero,mul_sum,sum_congr rfl eq,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,sum_const,nsmul_eq_mul,← avg_times hu z, ← avg_times hu y,
    ← avg_times hu (fun i => z i*y i)]
  unfold v
  linarith only [mul_le_mul_of_nonneg_left cost (show 0 ≤ (U.card:ℝ) by positivity)]

theorem drift {δ f H : ℝ} (sub : U ⊆ S) (h : 1 < U.card)
    (enough : (S.card:ℝ)/2 ≤ U.card-1)
    (few : (S.card:ℝ) - (U.card-1) ≤ S.card * f)
    (hf : 0 ≤ f) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (hz : ∀ i ∈ S, |z i| ≤ δ) (hy : ∀ i ∈ S, |y i| ≤ δ)
    (hm : |avg U z| ≤ H) (hk : |avg U y| ≤ H) :
    0 ≤ ∑ i ∈ U, (1+z i) * (avg (U.erase i) y - avg U y +
      (avg S (fun j => z j*y j)+loss f δ H)/S.card) := by
  have hU : 0 < U.card := by omega
  have hcard : (U.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  have hS := hU.trans_le (card_le_card sub)
  have bound (i : I) (hi : i ∈ S) : |z i*y i| ≤ δ^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hz i hi) (hy i hi) (abs_nonneg _) hd
  have low : (S.card:ℝ) - U.card ≤ S.card * f := by linarith
  apply erase_payment h
  exact price_bound (by positivity) enough (by linarith) hf hd small few
    (avg_abs hU fun i hi => hz i (sub hi)) hm hk (avg_abs hS bound)
    (avg_erase_bound sub hU hf (sq_nonneg δ) low bound)

#print axioms erase_mean
#print axioms erase_payment
#print axioms drift
end
end Simultaneous
