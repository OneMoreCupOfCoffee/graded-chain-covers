import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The discrete gradient of log(n!) is log n. Control it at the
destination count. There is no asymptotic approximation in this file. -/
namespace Types
open Real Finset

noncomputable def lf (n : ℕ) := log (n.factorial : ℝ)

theorem lf_step (n : ℕ) : lf (n+1) = lf n + log (n+1 : ℝ) := by
  unfold lf
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one, log_mul (by positivity)
    (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]

theorem lf_up {c d : ℕ} (h : c ≤ d) :
    lf d - lf c ≤ ((d : ℝ)-c)*log d := by
  induction d, h using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [lf_step,Nat.cast_add,Nat.cast_one]
    by_cases z : i = 0
    · have := Nat.eq_zero_of_le_zero (z ▸ hi)
      simp [this,z]
    have inc : log (i : ℝ) ≤ log (i+1 : ℝ) :=
      log_le_log (by positivity) (by linarith)
    linarith only [ih,mul_le_mul_of_nonneg_left inc (sub_nonneg.mpr
      (show (c : ℝ) ≤ i by exact_mod_cast hi))]

theorem lf_down {d c : ℕ} (hd : 0 < d) (h : d ≤ c) :
    lf d - lf c ≤ ((d : ℝ)-c)*log d := by
  induction c, h using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [lf_step,Nat.cast_add,Nat.cast_one]
    have inc : log (d : ℝ) ≤ log (i+1 : ℝ) := log_le_log (by positivity)
      (by have h : (d : ℝ) ≤ i := by exact_mod_cast hi
          linarith)
    linarith only [ih,inc]

theorem log_sandwich (x m : ℝ) (hm : 0 < m) (hx : m/2 ≤ x) :
    log x ≤ log m + (x-m)/m ∧
    log m + (x-m)/m - 2*(x-m)^2/m^2 ≤ log x := by
  have xp : 0 < x := by linarith
  have p : 0 < x/m := by positivity
  have up := log_le_sub_one_of_pos p
  have low := one_sub_inv_le_log_of_pos p
  rw [log_div xp.ne' hm.ne'] at up low
  constructor
  · rw [sub_div,div_self hm.ne']
    linarith
  · have e : (x-m)/m - 2*(x-m)^2/m^2 ≤ 1 - (x/m)⁻¹ := by
      rw [inv_div]
      field_simp
      linarith only [mul_nonneg (show 0 ≤ 2*x-m by linarith) (sq_nonneg (x-m))]
    linarith only [e,low]

theorem lf_tangent (c d : ℕ) (m : ℝ) (hm : 0 < m) (hd : m/2 ≤ d) :
    lf d - lf c ≤ ((d : ℝ)-c) * (log m + ((c : ℝ)-m)/m) +
      ((d : ℝ)-c)^2/m + 2*|(d : ℝ)-c| * ((d : ℝ)-m)^2/m^2 := by
  have dp : 0 < (d : ℝ) := by linarith
  have ub : lf d - lf c ≤ ((d : ℝ)-c)*log d := by
    rcases le_total c d with e | e
    · exact lf_up e
    · exact lf_down (by exact_mod_cast dp) e
  apply ub.trans
  obtain ⟨up,low⟩ := log_sandwich d m hm hd
  rcases le_total (c : ℝ) d with e | e
  · have le := mul_le_mul_of_nonneg_left up (sub_nonneg.mpr e)
    have z : 0 ≤ 2*|(d : ℝ)-c| * ((d : ℝ)-m)^2/m^2 := by positivity
    refine le.trans ?_
    apply le_add_of_le_of_nonneg _ z
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    exact (mul_le_mul_of_nonpos_left low (sub_nonpos.mpr e)).trans (le_of_eq (by ring))

#print axioms lf_step
#print axioms lf_up
#print axioms lf_down
#print axioms log_sandwich
#print axioms lf_tangent
end Types
