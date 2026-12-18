import RevMean

/-! An entrywise empirical covariance check implies a quadratic bound
in the actual direction of the aggregate reverse displacement. -/
namespace Reversal
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X]

def gammaEntry (γ : ℝ) (x y : X) : ℝ := (if x = y then γ else 0) - γ^2

theorem gram_exact (V : X → ℝ) (γ : ℝ) :
    (∑ x, ∑ y, V x * V y * gammaEntry γ x y) =
      γ * energy V - γ^2 * (∑ x, V x)^2 := by
  simp only [gammaEntry,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,
    mem_univ,ite_true]
  congr 1
  · rw [energy,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · rw [pow_two (∑ x, V x),sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem gram_sum (S : Finset I) (U : I → X → ℝ) (V : X → ℝ) :
    avg S (fun i => (proj V (U i))^2) =
      ∑ x, ∑ y, V x * V y * avg S (fun i => U i x * U i y) := by
  simp only [proj,pow_two,avg,← mul_div_assoc,← sum_div,mul_sum,sum_mul]
  congr 1
  rw [sum_comm (s:=S) (t:=univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=S) (t:=univ)]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

theorem gram_bound (S : Finset I) (U : I → X → ℝ) (V : X → ℝ) (γ ε : ℝ)
    (empirical : ∀ x y, |avg S (fun i => U i x * U i y) - gammaEntry γ x y| ≤ ε) :
    avg S (fun i => (proj V (U i))^2) ≤ γ * energy V + ε * (sizeOne V)^2 := by
  let Q := fun x y => avg S (fun i => U i x * U i y)
  have step (x y : X) : V x * V y * Q x y ≤
      V x * V y * gammaEntry γ x y + ε * (|V x| * |V y|) := by
    rw [← sub_le_iff_le_add',← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (empirical x y) (by positivity)
  have tot := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  simp only [sum_add_distrib] at tot
  rw [gram_exact] at tot
  rw [gram_sum]
  refine tot.trans (add_le_add (sub_le_self _ (by positivity)) ?_)
  rw [sizeOne,pow_two,sum_mul_sum]
  simp only [mul_sum, le_refl]

#print axioms gram_exact
#print axioms gram_sum
#print axioms gram_bound
end
end Reversal
