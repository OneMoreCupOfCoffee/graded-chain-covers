import RevBalance

/-! A movement between two different letters has variance 2γ under Γ.
This is the single-ticket correction required by the movement expansion. -/
namespace Reversal
open Finset Simultaneous
open scoped Classical
noncomputable section
variable {X I T : Type} {γ ε α θ ξ : ℝ} {S : Finset I}

def model (γ θ x : ℝ) := 1 - θ*x + θ^2*(x^2 - 2*γ)/2
def meanError (θ ε ξ : ℝ) := ξ + 2*θ^2 * ε
def entryError (γ θ L ξ : ℝ) := ξ + θ^2*(4*L^2+2*γ)/2
def entryCap (γ θ L ξ : ℝ) := 2*θ*L + entryError γ θ L ξ

theorem avg_sub_const (h : 0 < S.card) (f : I → ℝ) (c : ℝ) :
    avg S (fun i => f i - c) = avg S f - c := by
  apply mul_left_cancel₀ (show (S.card:ℝ) ≠ 0 by positivity)
  rw [avg_times h,mul_sub,avg_times h,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem avg_add (S : Finset I) (f g : I → ℝ) :
    avg S (fun i => f i + g i) = avg S f + avg S g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_factor (S : Finset I) (c : ℝ) (f : I → ℝ) :
    avg S (fun i => c * f i) = c * avg S f := by
  simp only [avg,← mul_sum,mul_div_assoc]

theorem avg_switch (S : Finset I) (D : Finset T) (f : T → I → ℝ) :
    avg S (fun i => avg D (fun t => f t i)) = avg D (fun t => avg S (f t)) := by
  simp only [avg,← sum_div]
  rw [sum_comm,div_right_comm]

theorem edge_variance (U : I → X → ℝ) (x y : X) (neq : x ≠ y)
    (empirical : ∀ a b, |avg S (fun i => U i a * U i b) - gammaEntry γ a b| ≤ ε) :
    |avg S (fun i => (U i x - U i y)^2) - 2*γ| ≤ 4*ε := by
  obtain ⟨xl,xh⟩ := abs_le.mp (empirical x x)
  obtain ⟨yl,yh⟩ := abs_le.mp (empirical y y)
  obtain ⟨zl,zh⟩ := abs_le.mp (empirical x y)
  simp only [gammaEntry,ite_true,neq,ite_false,zero_sub] at xl xh yl yh zl zh
  have h : avg S (fun i => (U i x - U i y)^2) =
      avg S (fun i => U i x * U i x) + avg S (fun i => U i y * U i y) +
      (-2) * avg S (fun i => U i x * U i y) := by
    rw [← avg_factor,← avg_add,← avg_add]
    congr 1
    funext i
    ring
  rw [h]
  exact abs_le.mpr ⟨by linarith only [xl,yl,zh],by linarith only [xh,yh,zl]⟩

theorem ticket_mean (hS : 0 < S.card) (w r : I → ℝ)
    (expansion : ∀ i ∈ S, |r i - model γ θ (w i)| ≤ ξ)
    (variation : |avg S (fun i => (w i)^2) - 2*γ| ≤ 4*ε) :
    |avg S (fun i => r i - 1 + θ*w i)| ≤ meanError θ ε ξ := by
  have e := avg_abs (z:=fun i => r i - model γ θ (w i)) hS expansion
  have split : (fun i => r i - 1 + θ*w i) =
      (fun i => (r i - model γ θ (w i)) + (θ^2/2)*((w i)^2-2*γ)) := by
    funext i
    unfold model
    ring
  rw [split,avg_add,avg_factor,avg_sub_const hS]
  refine (abs_add_le _ _).trans (add_le_add e ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ θ^2/2 by positivity)]
  exact (mul_le_mul_of_nonneg_left variation (show 0 ≤ θ^2/2 by positivity)).trans_eq (by ring)

theorem ticket_entry {L x r : ℝ} (hg : 0 ≤ γ) (hx : |x| ≤ 2*L)
    (expansion : |r - model γ θ x| ≤ ξ) :
    |r - 1 + θ*x| ≤ entryError γ θ L ξ := by
  have h : x^2 ≤ (2*L)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have c : |x^2-2*γ| ≤ 4*L^2+2*γ := by
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [h,hg,sq_nonneg x,sq_nonneg L]
  rw [show r-1+θ*x=(r-model γ θ x)+(θ^2/2)*(x^2-2*γ) by unfold model; ring]
  refine (abs_add_le _ _).trans (add_le_add expansion ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ θ^2/2 by positivity)]
  exact (mul_le_mul_of_nonneg_left c (show 0 ≤ θ^2/2 by positivity)).trans_eq (by ring)

#print axioms avg_sub_const
#print axioms avg_add
#print axioms avg_factor
#print axioms avg_switch
#print axioms edge_variance
#print axioms ticket_mean
#print axioms ticket_entry
end
end Reversal
