import Growth
import BoundTarget

/-! Removing a fixed number of ordinary rows costs at most a factor
two in the reciprocal row count. The covariance drift remains on the
scale of its original tolerance. -/
namespace Tickets.Deck.Space
open PowerRate Filter
noncomputable section

private theorem enough (r : ℕ) :
    ∀ᶠ i : Idx in PowerRate.large, r < i.1^160 ∧
      2*(r*i.1^128) ≤ i.1^160-r ∧ 2*r ≤ i.1^160 := by
  rw [PowerRate.large,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (3*r+1)] with s hs
  have p : 0 < s^128 := Nat.pow_pos (by omega)
  have a := Nat.mul_le_mul_right (s^128) (hs.trans (Nat.le_self_pow (by decide : 32 ≠ 0) s))
  rw [← pow_add,show 32+128 = 160 by rfl,add_mul,one_mul,mul_assoc] at a
  have b := Nat.le_mul_of_pos_right r p
  exact Eventually.of_forall fun _ => show r < s^160 ∧ 2*(r*s^128) ≤ s^160-r ∧ 2*r ≤ s^160 by omega

theorem available_large (r : ℕ) :
    ∀ᶠ i : Idx in PowerRate.large, r < i.1^160 ∧ 2*(r*i.1^128) ≤ i.1^160-r :=
  (enough r).mono fun _ h => ⟨h.1,h.2.1⟩

theorem available_rate (r : ℕ) :
    Growth (fun i : Idx => (((i.1^160-r:ℕ):ℝ))⁻¹) (-160) 0 := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [enough r,PowerRate.positive] with i h p
  have d : (0:ℝ) < ((i.1^160-r:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h.1)
  have s : (0:ℝ) < i.1 := p.1
  rw [abs_of_pos (inv_pos.mpr d),weight,zpow_zero,mul_one,zpow_neg,
    show (160:ℤ) = ((160:ℕ):ℤ) by rfl,zpow_natCast,← one_div,← div_eq_mul_inv,
    div_le_div_iff₀ d (by positivity),one_mul,← Nat.cast_pow]
  exact_mod_cast (show i.1^160 ≤ 2*(i.1^160-r) by omega)

private theorem cap_bound {n q a b : ℝ} (hn : 0 < n) (hq : 0 ≤ q) (ha : 0 < a)
    (size : 2*q ≤ n) (low : a ≤ n) (high : b*a ≤ n) :
    (n*(1/a)+q*(1+b))/(n-q) ≤ (2+4*q)/a := by
  rw [div_le_div_iff₀ (by linarith only [hn,size]) ha,add_mul,mul_assoc n,one_div,
    inv_mul_cancel₀ ha.ne',mul_one]
  have h : (1+b)*a ≤ 2*n := by linarith only [low,high]
  have u := mul_le_mul_of_nonneg_left h hq
  have v := mul_le_mul_of_nonneg_left size (show 0 ≤ 1+2*q by positivity)
  linarith only [u,v]

theorem sample_rate (r : ℕ) : Growth (fun i : Idx => sampleCap r i.1) (-48) 0 := by
  refine ⟨2+4*r,by positivity,?_⟩
  filter_upwards [enough r,PowerRate.positive] with i h p
  have hs : (0:ℝ) < i.1 := p.1
  have large : (1:ℝ) ≤ i.1 := by exact_mod_cast (Nat.cast_pos.mp hs : 1 ≤ i.1)
  rw [abs_of_nonneg (sampleCap_nn h.1),weight,zpow_zero,mul_one,zpow_neg,
    show (48:ℤ) = ((48:ℕ):ℤ) by rfl,zpow_natCast,← div_eq_mul_inv,sampleCap,Nat.cast_pow]
  refine cap_bound (by positivity) (Nat.cast_nonneg _) (by positivity) ?_ ?_ ?_
  · exact_mod_cast h.2.2
  · exact pow_le_pow_right₀ large (by decide)
  rw [← pow_add]
  exact pow_le_pow_right₀ large (by decide)

#print axioms available_large
#print axioms available_rate
#print axioms sample_rate
end
end Tickets.Deck.Space
