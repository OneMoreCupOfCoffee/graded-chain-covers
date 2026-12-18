import RevLog

/-! An explicit quadratic approximation to each ticket's reverse ratio. -/
namespace Reversal
noncomputable section

def expError (d g G : ℝ) := (d+g+G)^3 + G + (g+G)*(2*d+g+G)/2

theorem exp_cubic {y B : ℝ} (hy : |y| ≤ B) (small : B ≤ 1) :
    |Real.exp y - (1+y+y^2/2)| ≤ B^3 := by
  have h := Real.exp_bound (hy.trans small) (n:=3) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
  linarith only [h,h3,pow_nonneg (abs_nonneg y) 3]

theorem exp_second {y t d g G : ℝ}
    (ht : |t| ≤ d) (hg : 0 ≤ g) (near : |y-(t-g)| ≤ G)
    (small : d+g+G ≤ 1) :
    |Real.exp y - (1+t+t^2/2-g)| ≤ expError d g G := by
  have h1 : |y-t| ≤ g+G := by
    rw [show y-t = -g+(y-(t-g)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg,abs_of_nonneg hg]) near)
  have h2 : |y| ≤ d+g+G := by
    rw [show y=t+(y-t) by ring,add_assoc d g G]
    exact (abs_add_le _ _).trans (add_le_add ht h1)
  have h3 : |y+t| ≤ 2*d+g+G :=
    (abs_add_le _ _).trans ((add_le_add h2 ht).trans_eq (by ring))
  have h4 : |(y^2-t^2)/2| ≤ (g+G)*(2*d+g+G)/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),sq_sub_sq,abs_mul,mul_comm (g+G)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul h3 h1 (abs_nonneg _) ((abs_nonneg _).trans h3)) (by norm_num)
  rw [show Real.exp y - (1+t+t^2/2-g) =
    (Real.exp y-(1+y+y^2/2)) + (y-(t-g)) + (y^2-t^2)/2 by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (exp_cubic h2 small) near)) h4)

theorem shift_approx {w : ℕ} {ρ γ u v L θ : ℝ}
    (hr : 0 ≤ ρ) (hg : 0 ≤ γ) (hu : |u| ≤ L) (hv : |v| ≤ L)
    (scale : θ = w*ρ) (small : stockError w ρ γ L ≤ 1/2)
    (small' : 2*θ*L + θ^2*γ + logError w ρ γ L ≤ 1) :
    |shift w ρ γ u v - model γ θ (v-u)| ≤
      expError (2*θ*L) (θ^2*γ) (logError w ρ γ L) := by
  obtain ⟨y,eq,near⟩ := log_shift hr hg hu hv small
  rw [← scale] at near
  have ht : |-θ*(v-u)| ≤ 2*θ*L := by
    have pos : 0 ≤ θ := by rw [scale]; positivity
    rw [abs_mul,abs_neg,abs_of_nonneg pos]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add hv hu)) pos).trans_eq (by ring)
  rw [eq,show model γ θ (v-u)=1+(-θ*(v-u))+(-θ*(v-u))^2/2-θ^2*γ by unfold model; ring]
  exact exp_second ht (by positivity) near small'

#print axioms exp_cubic
#print axioms exp_second
#print axioms shift_approx
end
end Reversal
