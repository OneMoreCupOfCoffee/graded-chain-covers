import Aggregate

/-!
Scale each reverse movement by q times its step length divided by the
square root of the row size. This makes the residual a sum of normalized
row deviations plus a multiple of the total movement.
-/
namespace Reversal
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I J : Type} [Fintype X] [Fintype J] {p : ℕ}

def proj (a y : X → ℝ) : ℝ := ∑ x, a x * y x
def energy (a : X → ℝ) : ℝ := ∑ x, a x ^ 2
def sizeOne (a : X → ℝ) : ℝ := ∑ x, |a x|
def residual (S : Finset I) (U : I → X → ℝ) (V : X → ℝ) (γ : ℝ) : X → ℝ :=
  fun x => (∑ i ∈ S, U i x) + γ * V x

theorem sum_proj (v : Fin p → X → ℝ) (V y : X → ℝ)
    (total : ∀ x, V x = ∑ j, v j x) :
    (∑ j, proj (v j) y) = proj V y := by
  simp only [proj,total,sum_mul]
  exact sum_comm

theorem rank_deficit (V E : X → ℝ) (R : J → X → ℝ) (β τ : J → ℝ) (c : ℝ)
    (affine : ∀ x, V x = c + ∑ a, β a * R a x)
    (zero : ∑ x, E x = 0) (bound : ∀ a, |proj (R a) E| ≤ τ a) :
    proj V E ≤ ∑ a, |β a| * τ a := by
  have expand : proj V E = ∑ a, β a * proj (R a) E := by
    simp only [proj,affine,add_mul,sum_add_distrib]
    rw [← mul_sum,zero,mul_zero,zero_add]
    simp only [sum_mul,mul_assoc,mul_sum]
    exact sum_comm
  rw [expand]
  refine sum_le_sum fun a _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound a) (abs_nonneg _)

theorem proj_residual (S : Finset I) (U : I → X → ℝ) (V : X → ℝ) (γ : ℝ) :
    proj V (residual S U V γ) = (∑ i ∈ S, proj V (U i)) + γ * energy V := by
  simp only [proj,residual,mul_add,sum_add_distrib,energy,mul_sum]
  congr 1
  · exact sum_comm
  · exact sum_congr rfl fun x _ => by ring

theorem sum_avg_proj (S : Finset I) (U : I → X → ℝ) (v : Fin p → X → ℝ)
    (V : X → ℝ) (total : ∀ x, V x = ∑ j, v j x) :
    (∑ j, avg S (fun i => proj (v j) (U i))) = (∑ i ∈ S, proj V (U i)) / S.card := by
  simp only [avg,← sum_div]
  rw [sum_comm (s:=univ) (t:=S)]
  simp_rw [sum_proj v V _ total]

theorem mean_lower (S : Finset I) (U : I → X → ℝ) (v : Fin p → X → ℝ)
    (V : X → ℝ) (z : Fin p → I → ℝ) (R : J → X → ℝ) (β τ : J → ℝ) (c γ μ : ℝ)
    (total : ∀ x, V x = ∑ j, v j x)
    (affine : ∀ x, V x = c + ∑ a, β a * R a x)
    (zero : ∑ x, residual S U V γ x = 0)
    (bound : ∀ a, |proj (R a) (residual S U V γ)| ≤ τ a)
    (approx : ∀ j, |avg S (z j) + avg S (fun i => proj (v j) (U i))| ≤ μ) :
    (γ * energy V - ∑ a, |β a| * τ a) / S.card - p * μ ≤ ∑ j, avg S (z j) := by
  have ass := rank_deficit V _ R β τ c affine zero bound
  rw [proj_residual] at ass
  have step : (γ * energy V - ∑ a, |β a| * τ a) / S.card ≤
      -(∑ i ∈ S, proj V (U i)) / S.card :=
    div_le_div_of_nonneg_right (by linarith only [ass]) (by positivity)
  have lower := sum_le_sum (s := univ) (fun j _ => (abs_le.mp (approx j)).1)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    sum_avg_proj S U v V total] at lower
  rw [neg_div] at step
  linarith only [lower,step]

#print axioms sum_proj
#print axioms rank_deficit
#print axioms proj_residual
#print axioms sum_avg_proj
#print axioms mean_lower
end
end Reversal
