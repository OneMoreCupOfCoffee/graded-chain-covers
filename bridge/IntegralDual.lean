import Criterion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
The equations for the affine dual have integral ranks and rational
right sides. A rational-linear retraction from the reals to the
rationals preserves all these equations. Uniqueness over the reals
therefore certifies that each value is rational. A common positive
denominator gives a single integral translation vector.
-/
namespace LocalFlags
open Finset
open scoped Classical

theorem rational_retraction :
    ∃ T : ℝ →ₗ[ℚ] ℝ, T 1 = 1 ∧ ∀ x, ∃ q : ℚ, T x = (q : ℝ) := by
  let e := Algebra.linearMap ℚ ℝ
  have inj : Function.Injective e := (algebraMap ℚ ℝ).injective
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have e1 : e 1 = 1 := map_one (algebraMap ℚ ℝ)
  have g1 : g (e 1) = 1 := LinearMap.congr_fun hg 1
  rw [e1] at g1
  refine ⟨e.comp g,?_,fun x => ⟨g x,rfl⟩⟩
  rw [LinearMap.comp_apply,g1,e1]

theorem common_denominator {I : Type} [Fintype I] (q : I → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∃ z : I → ℤ, ∀ x, (z x : ℝ) = L * (q x : ℝ) := by
  let L := ∏ x, (q x).den
  have pos : 0 < L := prod_pos (fun x _ => (q x).den_pos)
  have times (x) : ∃ k : ℕ, L = (q x).den * k := dvd_prod_of_mem (fun i => (q i).den) (mem_univ x)
  choose k hk using times
  refine ⟨L,pos,fun x => (k x : ℤ) * (q x).num,?_⟩
  intro x
  have nonzero : ((q x).den : ℝ) ≠ 0 := by exact_mod_cast (q x).den_ne_zero
  rw [hk x,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Rat.cast_def,
      mul_comm ((q x).den : ℝ),mul_assoc,mul_div_cancel₀ _ nonzero]

variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P] {r : ℕ}

theorem rational_dual (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual (fun x => (rank x : ℝ)) j d) :
    ∃ q : W r P → ℚ, ∀ x, (q x : ℝ) = d x := by
  obtain ⟨T,one,values⟩ := rational_retraction
  have scale (x : ℝ) (n : ℕ) : T (x * (n : ℝ)) = T x * (n : ℝ) := by
    rw [mul_comm x,mul_comm (T x),← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul]
  have proj : Dual (fun x => (rank x : ℝ)) j (fun x => T (d x)) := by
    refine ⟨?_,?_,?_⟩
    · obtain ⟨a,b,e⟩ := hd.1
      exact ⟨T a,fun k => T (b k),fun x => by simp only [e,map_add,map_sum,scale]⟩
    · rw [← map_sum,hd.2.1,map_zero]
    · intro k
      have e := congrArg T (hd.2.2 k)
      simp only [map_sum,scale] at e
      rw [e]
      split <;> simp [one]
  have unit (x y : P) (xy : x ⋖ y) : (rank y : ℝ) - (rank x : ℝ) = 1 := by
    rw [step x y xy,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  have eq := (dual_unique _ unit j).unique proj hd
  choose q hq using fun x => values (d x)
  exact ⟨q,fun x => (hq x).symm.trans (congrFun eq x)⟩

theorem integral (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual (fun x => (rank x : ℝ)) j d) :
    ∃ L : ℕ, 0 < L ∧ ∃ z : W r P → ℤ, ∀ x, (z x : ℝ) = L * d x := by
  obtain ⟨q,hq⟩ := rational_dual rank step j d hd
  obtain ⟨L,pos,z,hz⟩ := common_denominator q
  exact ⟨L,pos,z,fun x => by rw [hz x,hq x]⟩

#print axioms rational_retraction
#print axioms common_denominator
#print axioms rational_dual
#print axioms integral
end LocalFlags
