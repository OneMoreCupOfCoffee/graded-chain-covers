import InjectMean

/-! Pay for the drift using the full cross moment and one absolute error. -/
namespace Simultaneous
noncomputable section

def loss (f δ H : ℝ) := 20*((f+δ)*δ^2+H^2)

theorem price_bound {N v f δ H m y Q R : ℝ}
    (hN : 0 < N) (hv : N/2 ≤ v) (hv' : v ≤ N) (hf : 0 ≤ f)
    (hd : 0 ≤ δ) (small : δ ≤ 1/4) (missing : N-v ≤ N*f)
    (hm : |m| ≤ δ) (mh : |m| ≤ H) (yh : |y| ≤ H)
    (hq : |Q| ≤ δ^2) (hr : |R-Q| ≤ 4*f*δ^2) :
    R-m*y ≤ v*(1+m)*((Q+loss f δ H)/N) := by
  let T := v*(1+m)
  have vp : 0 ≤ v := by linarith
  have hT : N ≤ 4*T := by
    have h := (abs_le.mp hm).1
    have step := mul_le_mul hv (show (1:ℝ)/2 ≤ 1+m by linarith) (by norm_num) vp
    unfold T
    linarith only [step]
  have hdiff : |N-T| ≤ N*(f+δ) := by
    rw [show N-T=N-v-v*m by unfold T; ring,mul_add]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr hv')]
      exact missing
    rw [abs_mul,abs_of_nonneg vp]
    exact mul_le_mul hv' hm (abs_nonneg _) hN.le
  have one := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hr) hN.le
  have two : N * (-(m*y)) ≤ N*H^2 := by
    apply mul_le_mul_of_nonneg_left _ hN.le
    refine le_trans (neg_le_abs _) ?_
    rw [abs_mul,pow_two]
    exact mul_le_mul mh yh (abs_nonneg _) ((abs_nonneg _).trans mh)
  have three : (N-T)*Q ≤ N*(f+δ)*δ^2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hdiff hq (abs_nonneg _) (by positivity)
  have cap : N*(4*f*δ^2 + H^2 + (f+δ)*δ^2) ≤ T*loss f δ H := by
    have e : 4*f*δ^2 + H^2 + (f+δ)*δ^2 ≤ 5*((f+δ)*δ^2+H^2) := by
      linarith only [show 0 ≤ δ^3 by positivity, sq_nonneg H]
    exact (mul_le_mul_of_nonneg_left e hN.le).trans
      ((mul_le_mul_of_nonneg_right hT (by positivity)).trans_eq (by unfold loss; ring))
  change R-m*y ≤ T * ((Q+loss f δ H)/N)
  rw [← mul_div_assoc,le_div_iff₀ hN]
  linarith only [one,two,three,cap]

#print axioms price_bound
end
end Simultaneous
