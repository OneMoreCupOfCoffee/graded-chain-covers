import RevGram

/-! Convert entrywise errors into a bound on the second moment
of the total signal. Only one quadratic form in the rows is needed. -/
namespace Reversal
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X] {p : ℕ} {α δ : ℝ}

theorem square_step {A B r d : ℝ} (cap : |A| ≤ d) (near : |A+B| ≤ r) :
    A^2 ≤ B^2 + r * (2*d+r) := by
  have r0 := (abs_nonneg _).trans near
  have diff : |A-B| ≤ 2*d+r := by
    rw [show A-B=2*A-(A+B) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ near)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left cap (by norm_num)
  rw [← sub_le_iff_le_add',sq_sub_sq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul near diff (abs_nonneg _) r0

theorem row_square (U : X → ℝ) (v : Fin p → X → ℝ) (V : X → ℝ) (w : Fin p → ℝ)
    (total : ∀ x, V x = ∑ j, v j x)
    (cap : ∀ j, |w j| ≤ δ) (entry : ∀ j, |w j + proj (v j) U| ≤ α) :
    (∑ j, w j)^2 ≤ (proj V U)^2 + (p:ℝ)^2 * α * (2*δ+α) := by
  have hcap : |∑ j, w j| ≤ p * δ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      sum_le_sum (s:=univ) (fun j _ => cap j)
  have hnear : |(∑ j, w j) + proj V U| ≤ p * α := by
    rw [← sum_proj v V U total,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      sum_le_sum (s:=univ) (fun j _ => entry j)
  exact (square_step hcap hnear).trans_eq (by ring)

theorem square_upper (S : Finset I) (U : I → X → ℝ) (v : Fin p → X → ℝ)
    (V : X → ℝ) (z : Fin p → I → ℝ) (γ ε : ℝ) (hS : 0 < S.card)
    (total : ∀ x, V x = ∑ j, v j x)
    (cap : ∀ j, ∀ i ∈ S, |z j i| ≤ δ)
    (entry : ∀ j, ∀ i ∈ S, |z j i + proj (v j) (U i)| ≤ α)
    (empirical : ∀ x y, |avg S (fun i => U i x * U i y) - gammaEntry γ x y| ≤ ε) :
    avg S (fun i => (∑ j, z j i)^2) ≤
      γ * energy V + ε * (sizeOne V)^2 + (p:ℝ)^2 * α * (2*δ+α) := by
  refine le_trans ?_ (add_le_add (gram_bound S U V γ ε empirical) (le_refl ((p:ℝ)^2 * α * (2*δ+α))))
  apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ) by positivity)
  rw [mul_add,avg_times hS,avg_times hS]
  have h := sum_le_sum (s:=S) (fun i hi => row_square (U i) v V (fun j => z j i)
      total (fun j => cap j i hi) (fun j => entry j i hi))
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using h

#print axioms square_step
#print axioms row_square
#print axioms square_upper
end
end Reversal
