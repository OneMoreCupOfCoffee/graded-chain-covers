import IntegralDual
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! A single finite ticket count for a family of rational distributions.
Repeated entries have exactly their prescribed multiplicities. -/
namespace Tickets
open Finset LocalFlags
open scoped Classical
noncomputable section

theorem replicate {E : Type} [Fintype E] (m : E → ℕ) {D : ℕ}
    (total : ∑ e, m e = D) :
    ∃ t : Fin D → E, (∀ f : E → ℝ, ∑ i, f (t i) = ∑ e, (m e:ℝ) * f e) ∧
      ∀ e, (univ.filter (fun i => t i = e)).card = m e := by
  let F := Σ e : E, Fin (m e)
  have hF : Fintype.card F = D := by simp [F,Fintype.card_sigma,total]
  let u : Fin D ≃ F := (Fintype.equivFinOfCardEq hF).symm
  let t : Fin D → E := fun i => (u i).1
  have h (f : E → ℝ) : ∑ i, f (t i) = ∑ e, (m e:ℝ) * f e := by
    refine (Equiv.sum_comp u (fun x : F => f x.1)).trans ?_
    simp only [F,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨t,h,fun e => ?_⟩
  have eq := h (fun x => if x = e then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at eq
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at eq
  exact_mod_cast eq

theorem multiplicities {J : Type} [Fintype J] {E : J → Type} [∀ j, Fintype (E j)]
    (q : ∀ j, E j → ℚ) (nn : ∀ j e, 0 ≤ (q j e:ℝ))
    (sum : ∀ j, ∑ e, (q j e:ℝ) = 1) :
    ∃ D : ℕ, 0 < D ∧ ∃ m : ∀ j, E j → ℕ, (∀ j, ∑ e, m j e = D) ∧
      ∀ j e, (m j e:ℝ) = D * (q j e:ℝ) := by
  obtain ⟨D,pos,z,hz⟩ := common_denominator (fun p : Σ j, E j => q p.1 p.2)
  let m (j : J) (e : E j) := (z ⟨j,e⟩).toNat
  have h (j : J) (e : E j) : (m j e:ℝ) = D * (q j e:ℝ) := by
    have aux : (0:ℝ) ≤ z ⟨j,e⟩ := by rw [hz]; exact mul_nonneg (Nat.cast_nonneg _) (nn j e)
    have p : 0 ≤ z ⟨j,e⟩ := by exact_mod_cast aux
    rw [← hz ⟨j,e⟩]
    exact_mod_cast Int.toNat_of_nonneg p
  refine ⟨D,pos,m,fun j => ?_,h⟩
  have eq : (∑ e, (m j e:ℝ)) = D := by
    simp only [h,← mul_sum,sum j,mul_one]
  exact_mod_cast eq

#print axioms replicate
#print axioms multiplicities
end
end Tickets
