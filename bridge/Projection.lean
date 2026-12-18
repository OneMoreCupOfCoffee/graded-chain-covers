import LocalFlags
import Cuts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The constant and the coordinate ranks form a linearly independent
family on weak flags. Its Gram map therefore gives unique affine
representatives of the prescribed moment vectors.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] {r : ℕ}

private noncomputable def combination (ρ : P → ℝ) (c : ℝ × (Fin r → ℝ))
    (x : W r P) : ℝ := c.1 + ∑ k, c.2 k * ρ (x.val k)

variable [Fintype P]

private noncomputable def gram (ρ : P → ℝ) (r : ℕ) :
    (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin r → ℝ)) where
  toFun c := (∑ x, combination ρ c x, fun k => ∑ x, combination ρ c x * ρ (x.val k))
  map_add' c e := by
    have h (x : W r P) : combination ρ (c + e) x = combination ρ c x + combination ρ e x := by
      simp [combination, add_mul, sum_add_distrib, add_add_add_comm]
    apply Prod.ext
    · simp [h, sum_add_distrib]
    · funext k
      simp [h, add_mul, sum_add_distrib]
  map_smul' t c := by
    have h (x : W r P) : combination ρ (t • c) x = t * combination ρ c x := by
      simp [combination, mul_add, mul_sum, mul_assoc]
    apply Prod.ext
    · simp [h, mul_sum]
    · funext k
      simp [h, mul_assoc, mul_sum]

/-- A function with zero moment against every feature is orthogonal to
itself whenever it is a linear combination of those features. -/
private theorem gram_zero (ρ : P → ℝ) (c : ℝ × (Fin r → ℝ)) (h : gram ρ r c = 0) :
    ∀ x, combination ρ c x = 0 := by
  have h₀ : (∑ x, combination ρ c x) = 0 := congrArg Prod.fst h
  have h₁ (k : Fin r) : (∑ x, combination ρ c x * ρ (x.val k)) = 0 :=
    congrFun (congrArg Prod.snd h) k
  have h₂ : (∑ x, combination ρ c x ^ 2) = 0 := by
    calc
      _ = c.1 * (∑ x, combination ρ c x) +
          ∑ k, c.2 k * (∑ x, combination ρ c x * ρ (x.val k)) := by
        simp only [mul_sum]
        rw [sum_comm, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [sq, show combination ρ c x * combination ρ c x =
            (c.1 + ∑ k, c.2 k * ρ (x.val k)) * combination ρ c x from rfl]
        rw [add_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [h₀, h₁]
  intro x
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h₂ x
    (mem_univ x))

variable [BoundedOrder P] [Nontrivial P]

private theorem gram_injective (ρ : P → ℝ)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (r : ℕ) :
    Function.Injective (gram ρ r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have zero := gram_zero ρ c hc
  have slopes (i : Fin r) : c.2 i = 0 := by
    obtain ⟨x, y, same, cov⟩ := exists_change (P := P) i
    have h : combination ρ c y - combination ρ c x = 0 := by rw [zero, zero, sub_zero]
    rw [combination, combination, add_sub_add_left_eq_sub, ← sum_sub_distrib,
      sum_eq_single i, ← mul_sub, step _ _ cov, mul_one] at h
    · exact h
    · intro k _ hk
      rw [same k hk, sub_self]
    · simp
  apply Prod.ext
  · simpa [combination, slopes] using zero ⟨fun _ => ⊥, monotone_const⟩
  · exact funext slopes

/-- The unique affine function whose total is zero and whose rank
moments are minus the j-th unit vector. All moments are sums. -/
theorem unique_dual (ρ : P → ℝ)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (j : Fin r) :
    ∃! d : W r P → ℝ, Affine ρ d ∧ (∑ x, d x) = 0 ∧
      ∀ k, (∑ x, d x * ρ (x.val k)) = if j = k then -1 else 0 := by
  let t : ℝ × (Fin r → ℝ) := (0, fun k => if j = k then -1 else 0)
  have inj := gram_injective ρ step r
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective inj t
  refine ⟨combination ρ c, ⟨⟨c.1, c.2, fun _ => rfl⟩, congrArg Prod.fst hc,
    fun k => congrFun (congrArg Prod.snd hc) k⟩, ?_⟩
  rintro d ⟨⟨a, b, e⟩, h₀, h₁⟩
  have hd : d = combination ρ (a, b) := funext e
  rw [hd] at h₀ h₁ ⊢
  have check : gram ρ r (a, b) = t := by
    apply Prod.ext
    · exact h₀
    · exact funext h₁
  rw [inj (check.trans hc.symm)]

#print axioms unique_dual
end LocalFlags
