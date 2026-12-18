import Growth
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A spare factor of d in the denominator allows any fixed
power of s. This uses the order of choices in the statement. -/
namespace PowerRate
open Filter
noncomputable section

theorem monomial (a b : ℤ) : Growth (weight a b) a b := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [positive] with i hi
  unfold weight
  rw [one_mul,abs_of_nonneg (mul_nonneg (zpow_nonneg hi.1.le a) (zpow_nonneg hi.2.le b))]

theorem first : Growth (fun i => (i.1:ℝ)) 1 0 := by
  rw [show (fun i : Idx => (i.1:ℝ)) = weight 1 0 by funext i; simp [weight]]
  exact monomial 1 0

theorem second : Growth (fun i => (i.2:ℝ)) 0 1 := by
  rw [show (fun i : Idx => (i.2:ℝ)) = weight 0 1 by funext i; simp [weight]]
  exact monomial 0 1

theorem slots : Growth (fun i => ((i.1^128:ℕ):ℝ)) 128 0 := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,one_mul,zero_mul] using first.pow 128

theorem inv_row : Growth (fun i => ((i.1^48*i.2:ℕ):ℝ)⁻¹) (-48) (-1) := by
  rw [show (fun i : Idx => ((i.1^48*i.2:ℕ):ℝ)⁻¹) = weight (-48) (-1) by
    funext i; simp [weight,zpow_neg,mul_comm]]
  exact monomial (-48) (-1)

theorem width (T : ℕ) : Growth (fun i => ((2*T*i.2:ℕ):ℝ)) 0 1 := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat,zero_add] using (Growth.const ((2:ℝ)*T)).mul second

namespace Growth
variable {f : Idx → ℝ} {a : ℤ}

theorem collapse (h : Growth f a (-1)) (c : ℤ) : Growth f c 0 := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨1,zero_lt_one,?_⟩
  rw [large,eventually_curry_iff] at h ⊢
  filter_upwards [h,eventually_gt_atTop 0] with s hs hp
  have p : 0 < (s:ℝ) := by exact_mod_cast hp
  have z := zpow_pos p c
  obtain ⟨D,hd⟩ := exists_nat_gt (C*(s:ℝ)^a/(s:ℝ)^c)
  filter_upwards [hs,eventually_ge_atTop D,eventually_gt_atTop 0] with d hdf hD dp
  refine hdf.trans ?_
  simp only [weight,zpow_zero,mul_one,one_mul,zpow_neg,zpow_one]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [mul_comm ((s:ℝ)^c)]
  exact (div_le_iff₀ z).mp (hd.le.trans (Nat.cast_le.mpr hD))

theorem small (h : Growth f a 0) (ha : a < 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in large, f i ≤ ε := by
  obtain ⟨C,_,hC⟩ := h.raiseTo (-1) (by omega)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  rw [large,eventually_curry_iff] at hC ⊢
  filter_upwards [hC,eventually_ge_atTop N,eventually_gt_atTop 0] with s hs hN' hp
  filter_upwards [hs] with d hd
  refine (le_abs_self _).trans (hd.trans ?_)
  simp only [weight,zpow_zero,mul_one,zpow_neg,zpow_one]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ he).mp (hN.le.trans (Nat.cast_le.mpr hN'))

#print axioms collapse
#print axioms small
end Growth
#print axioms monomial
#print axioms first
#print axioms second
#print axioms slots
#print axioms inv_row
#print axioms width
end
end PowerRate
