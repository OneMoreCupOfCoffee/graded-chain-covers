import Types
import ShiftBudget

/-!
A translation of counts can be expensive in one direction. Choose
the direction for which the first variation of log mass is nonnegative.
Affineness will let one choice work for the entire layer.
-/
namespace Types
open Finset Real
variable {X : Type} [Fintype X]

theorem logmass (c : X → ℕ) :
    log (mass c : ℝ) + ∑ x, lf (c x) = lf (∑ x, c x) := by
  have h : (mass c : ℝ) * ∏ x, ((c x).factorial : ℝ) = ((∑ x, c x).factorial : ℝ) := by
    exact_mod_cast mass_spec c
  have nz (x : X) : ((c x).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have p : (mass c : ℝ) ≠ 0 := by exact_mod_cast (mass_pos _).ne'
  unfold lf
  rw [← h,log_mul p (prod_ne_zero_iff.mpr fun x _ => nz x), log_prod (fun x _ => nz x)]

theorem variation (c d : X → ℕ) (m : ℝ) (hs : ∑ x, d x = ∑ x, c x)
    (he : (∑ x, ((d x : ℝ)-c x) * c x) ≤ 0) (hm : 0 < m) :
    (∑ x, ((d x : ℝ)-c x)*(log m + ((c x : ℝ)-m)/m)) ≤ 0 := by
  have eq : ∑ x, ((d x : ℝ)-c x) = 0 := by
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hs,sub_self]
  calc
    _ = (∑ x, ((d x : ℝ)-c x)) * (log m - 1) +
        (∑ x, ((d x : ℝ)-c x) * c x)/m := by
      rw [sum_mul, div_eq_mul_inv,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      field_simp
      ring
    _ ≤ 0 := by
      rw [eq,zero_mul,zero_add]
      exact div_nonpos_of_nonpos_of_nonneg he hm.le

theorem mass_bound (c d : X → ℕ) {Z K t m : ℝ}
    (b : Budget (Fintype.card X) Z K t m) (hs : ∑ x, d x = ∑ x, c x)
    (he : (∑ x, ((d x : ℝ)-c x) * c x) ≤ 0)
    (jump : ∀ x, |(d x : ℝ)-c x| ≤ Z*t)
    (near : ∀ x, |(d x : ℝ)-m| ≤ 13*K^3*t) :
    (1-charge (Fintype.card X) Z K)*(mass c : ℝ) ≤ mass d := by
  let q := (Fintype.card X : ℝ)
  have aux (x) :
      lf (d x) - lf (c x) ≤
        ((d x : ℝ)-c x)*(log m+((c x : ℝ)-m)/m)+2*q*Z^2/K^4 := by
    have hd : m/2 ≤ (d x : ℝ) := by linarith only [b.room,(abs_le.mp (near x)).1]
    have h := lf_tangent (c x) (d x) m b.pos hd
    rw [add_assoc] at h
    exact h.trans (add_le_add le_rfl (b.error (jump x) (near x)))
  have sum := sum_le_sum (s:=univ) (fun x _ => aux x)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at sum
  have e : (Fintype.card X : ℝ) * (2*q*Z^2/K^4) = charge (Fintype.card X) Z K := by
    unfold q charge
    ring
  rw [e] at sum
  have pc : 0 < (mass c : ℝ) := by exact_mod_cast mass_pos c
  have pd : 0 < (mass d : ℝ) := by exact_mod_cast mass_pos d
  have low := log_le_sub_one_of_pos (div_pos pd pc)
  rw [log_div pd.ne' pc.ne'] at low
  have ld := logmass d
  rw [hs] at ld
  apply (le_div_iff₀ pc).mp
  linarith only [sum,variation c d m hs he b.pos,ld,logmass c,low]

theorem gain {q Z K t m x y M N : ℝ} (b : Budget q Z K t m)
    (hM : 0 ≤ M) (hN : (1-charge q Z K)*M ≤ N)
    (hy : |y| ≤ 1) (hg : price q K ≤ x-y) :
    (2+price q K-2*charge q Z K)*M ≤ M*(1+x)+N*(1-y) := by
  have e := b.prices.2.2.1
  have yh := abs_le.mp hy
  have loss := mul_nonneg (mul_nonneg e hM) (show 0 ≤ 1+y by linarith only [yh.1])
  linarith only [loss,mul_le_mul_of_nonneg_right hg hM,
    mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr yh.2)]

#print axioms logmass
#print axioms variation
#print axioms mass_bound
#print axioms gain
end Types
