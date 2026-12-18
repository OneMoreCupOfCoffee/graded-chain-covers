import FactorialShift

/-!
All constants for a deterministic translation of counts. The width
of the central region is 12 K³ t, translation at most Z t per symbol,
and the average count is m ≥ K⁴ t²/q. No probabilistic hypotheses.
-/
namespace Types
noncomputable section
def charge (q Z K : ℝ) := 2*q^2*Z^2/K^4
def price (q K : ℝ) := 1/(13*q*K^3)

structure Budget (q Z K t m : ℝ) : Prop where
  q1 : 1 ≤ q
  z1 : 1 ≤ Z
  k1 : 1 ≤ K
  t1 : 1 ≤ t
  wide : 256*q^3*Z^2 ≤ K
  big : 338*q*K^2 ≤ t
  many : K^4*t^2 ≤ q*m

namespace Budget
variable {q Z K t m : ℝ} (b : Budget q Z K t m)
include b

theorem pos : 0 < m := by
  have qm : 0 < q*m := lt_of_lt_of_le (by have := b.k1; have := b.t1; positivity) b.many
  exact pos_of_mul_pos_right qm (by linarith only [b.q1])

theorem zle : Z ≤ K^3 := by
  have h₁ : 1 ≤ q^3 := one_le_pow₀ b.q1
  have h₂ : Z ≤ Z^2 := by nlinarith only [b.z1]
  have h₃ : Z^2 ≤ q^3*Z^2 := le_mul_of_one_le_left (sq_nonneg _) h₁
  have h₄ : K ≤ K^3 := le_self_pow₀ b.k1 (by decide)
  linarith only [b.wide,b.z1,h₂,h₃,h₄]

theorem room : 13*K^3*t ≤ m/2 := by
  have hq := b.q1
  have hk := b.k1
  have ht := b.t1
  have h : 26*q ≤ K*t := by
    have lhs := le_mul_of_one_le_right (show 0 ≤ q by linarith) (one_le_pow₀ (n := 2) hk)
    have rhs := le_mul_of_one_le_left (show 0 ≤ t by linarith) hk
    linarith only [b.big, hq, lhs,rhs]
  apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
  linarith only [b.many,mul_le_mul_of_nonneg_right h (show 0 ≤ K^3*t by positivity)]

theorem error {x y : ℝ} (hx : |x| ≤ Z*t) (hy : |y| ≤ 13*K^3*t) :
    x^2/m + 2*|x| * y^2/m^2 ≤ 2*q*Z^2/K^4 := by
  have hq := b.q1
  have hz := b.z1
  have hk := b.k1
  have ht := b.t1
  have hm := b.pos
  have h₁ : x^2/m ≤ q*Z^2/K^4 := by
    rw [div_le_div_iff₀ hm (by positivity)]
    calc
      _ ≤ (Z*t)^2*K^4 := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2) (by positivity)
      _ = Z^2*(K^4*t^2) := by ring
      _ ≤ Z^2*(q*m) := mul_le_mul_of_nonneg_left b.many (sq_nonneg _)
      _ = _ := by ring
  have h₂ : 2*|x| * y^2/m^2 ≤ q*Z^2/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have room₁ : 338*K^6*t^3 ≤ Z*m*t^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
      calc
        _ = 338*q*K^2*(K^4*t^3) := by ring
        _ ≤ t*(K^4*t^3) := mul_le_mul_of_nonneg_right b.big (by positivity)
        _ = (K^4*t^2)*t^2 := by ring
        _ ≤ q*m*t^2 := mul_le_mul_of_nonneg_right b.many (sq_nonneg _)
        _ ≤ Z*(q*m*t^2) := le_mul_of_one_le_left (by positivity) hz
        _ = _ := by ring
    calc
      _ ≤ 2*(Z*t)*(13*K^3*t)^2*K^4 := by
        have ly : y^2 ≤ (13*K^3*t)^2 := by
          simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
        gcongr
      _ = (Z*K^4)*(338*K^6*t^3) := by ring
      _ ≤ (Z*K^4)*(Z*m*t^2) := mul_le_mul_of_nonneg_left room₁ (by positivity)
      _ = (Z^2*m)*(K^4*t^2) := by ring
      _ ≤ (Z^2*m)*(q*m) := mul_le_mul_of_nonneg_left b.many (by positivity)
      _ = _ := by ring
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  ring

theorem prices : 0 < price q K ∧ price q K ≤ 1 ∧
    0 ≤ charge q Z K ∧ q^2/K^4 ≤ charge q Z K ∧ charge q Z K ≤ price q K / 8 := by
  have hq := b.q1
  have hz := b.z1
  have hk := b.k1
  unfold price charge
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  · apply div_le_one_of_le₀ _ (by positivity)
    have h : 1 ≤ q*K^3 := one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ hk)
    linarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [sq_nonneg q,le_mul_of_one_le_right (sq_nonneg q) (one_le_pow₀ (n := 2) hz)]
  · field_simp
    linarith only [b.wide,hk]

theorem combine {W M G : ℝ} (hm : 0 ≤ M) (hg : (1-charge q Z K)*M ≤ G)
    (h : (2+price q K-2*charge q Z K)*G ≤ 2*W) :
    (1+price q K/8)*M ≤ W := by
  obtain ⟨p,p1,e,_,pe⟩ := b.prices
  have c := (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2+price q K-2*charge q Z K by linarith)).trans h
  linarith only [c,mul_le_mul_of_nonneg_right pe hm,
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right e p1) hm,
    mul_nonneg (sq_nonneg (charge q Z K)) hm,mul_nonneg p.le hm]
end Budget

#print axioms Budget.pos
#print axioms Budget.zle
#print axioms Budget.room
#print axioms Budget.error
#print axioms Budget.prices
#print axioms Budget.combine
end
end Types
