import NibbleBase

/-! Elementary finite expectation identities used for one sampling round. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {A E V : Type} [Fintype A] [Fintype E] (μ : A → ℝ)

theorem avg_sum (f : A → E → ℝ) :
    avg μ (fun a => ∑ i, f a i) = ∑ i, avg μ (fun a => f a i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_add (f g : A → ℝ) :
    avg μ (fun a => f a + g a) = avg μ f + avg μ g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_scale (c : ℝ) (f : A → ℝ) :
    avg μ (fun a => c * f a) = c * avg μ f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mono (hn : ∀ a, 0 ≤ μ a) {f g : A → ℝ} (hle : ∀ a, f a ≤ g a) :
    avg μ f ≤ avg μ g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (hn a)

theorem avg_square (f : A → E → ℝ) :
    avg μ (fun a => (∑ i, f a i)^2) =
      ∑ i, ∑ j, avg μ (fun a => f a i * f a j) := by
  simp only [sq,sum_mul,mul_sum,avg_sum]
  exact sum_comm

theorem avg_abs (hn : ∀ a, 0 ≤ μ a) (ht : ∑ a, μ a = 1)
    (f : A → ℝ) {η : ℝ} (he : 0 < η) (hf : avg μ (fun a => f a ^ 2) ≤ η^2) :
    avg μ (fun a => |f a|) ≤ η := by
  have hh : avg μ (fun a => 2*η*|f a|) ≤ avg μ (fun a => f a^2 + η^2) := by
    apply avg_mono μ hn
    intro a
    nlinarith [sq_nonneg (|f a| - η),sq_abs (f a)]
  rw [avg_scale,avg_add,avg_const μ ht] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*η by positivity)
  nlinarith

theorem square_error (f g : A → ℝ) (hf : ∀ a, f a * g a = f a)
    (hg : ∀ a, g a ^ 2 = g a) :
    avg μ (fun a => (f a - g a)^2) =
      avg μ (fun a => (f a)^2) - 2 * avg μ f + avg μ g := by
  unfold avg
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  change μ a * (f a - g a)^2 = μ a * (f a)^2 - 2*(μ a * f a) + μ a * g a
  rw [sub_sq,hg,mul_assoc 2,hf]
  ring

#print axioms avg_sum
#print axioms avg_add
#print axioms avg_scale
#print axioms avg_mono
#print axioms avg_square
#print axioms avg_abs
#print axioms square_error
end Dasef.Nibble
