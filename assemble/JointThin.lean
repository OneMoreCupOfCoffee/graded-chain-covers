import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Equalize the marginals of arbitrary finite events by independent
auxiliary bits. No relation among the original events is assumed. -/
noncomputable section
namespace Dasef.Joint
open Finset
open scoped Classical

variable {Ω V : Type}

def chance [Fintype Ω] (μ : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ o, if P o then μ o else 0

def thinned (I : Ω → V → Prop) (w : Ω × (V → Bool)) (v : V) : Prop :=
  I w.1 v ∧ w.2 v = true

variable [Fintype V]

private theorem bits (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    ∃ ρ : (V → Bool) → ℝ, (∀ a, 0 ≤ ρ a) ∧ (∑ a, ρ a = 1) ∧
      ∀ v, (∑ a, if a v = true then ρ a else 0) = p v := by
  let f (v : V) (e : Bool) : ℝ := if e = true then p v else 1 - p v
  have hf (v : V) : ∑ e, f v e = 1 := by
    rw [Fintype.sum_bool]
    simp [f]
  let ρ (a : V → Bool) : ℝ := ∏ v, f v (a v)
  refine ⟨ρ,fun a => prod_nonneg (fun v _ => ?_),?_,?_⟩
  · unfold f
    split
    · exact (hp v).1
    · exact sub_nonneg.mpr (hp v).2
  · unfold ρ
    rw [← Fintype.prod_sum f]
    simp only [hf,prod_const_one]
  intro v
  let g (u : V) (e : Bool) : ℝ :=
    if u = v then (if e = true then p u else 0) else f u e
  have hg (a : V → Bool) : (if a v = true then ρ a else 0) = ∏ u, g u (a u) := by
    split
    next ha =>
      refine prod_congr rfl fun u _ => ?_
      by_cases he : u = v
      · subst u
        simp [g,f,ha]
      · simp [g,he]
    next ha =>
      exact (prod_eq_zero (mem_univ v) (by simp [g,ha] : g v (a v) = 0)).symm
  rw [sum_congr rfl (fun a _ => hg a),← Fintype.prod_sum g,prod_eq_single v]
  · simp [g]
  · intro u _ hu
    simpa only [g,hu,↓reduceIte] using hf u
  · simp

variable [Fintype Ω]

theorem thin (μ : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o) (hs : ∑ o, μ o = 1)
    (I : Ω → V → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ v, b ≤ chance μ (fun o => I o v)) :
    ∃ ν : Ω × (V → Bool) → ℝ, (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w = 1) ∧
      (∀ v, chance ν (fun w => thinned I w v) = b) ∧
      ∀ (u v : V) (κ : ℝ),
        chance μ (fun o => I o u ∧ I o v) ≤ κ * chance μ (fun o => I o u) →
        chance ν (fun w => thinned I w u ∧ thinned I w v) ≤ κ * b := by
  let m (v : V) := chance μ (fun o => I o v)
  let p (v : V) := b / m v
  have hp (v : V) : 0 ≤ p v ∧ p v ≤ 1 ∧ m v * p v = b := by
    have h : b ≤ m v := hi v
    rcases (hb.trans h).eq_or_lt with hz|hz
    · have he : b = 0 := le_antisymm (h.trans_eq hz.symm) hb
      simp [p,he]
    exact ⟨div_nonneg hb hz.le,(div_le_one hz).mpr h,mul_div_cancel₀ b hz.ne'⟩
  obtain ⟨ρ,hρ,ht,hbit⟩ := bits p (fun v => ⟨(hp v).1,(hp v).2.1⟩)
  let ν (w : Ω × (V → Bool)) := μ w.1 * ρ w.2
  have hν (w) : 0 ≤ ν w := mul_nonneg (hμ _) (hρ _)
  have split_bit (P : Ω → Prop) (v : V) :
      chance ν (fun w => P w.1 ∧ w.2 v = true) = chance μ P * p v := by
    unfold chance
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : P o
    · simp only [ho,true_and,↓reduceIte]
      rw [← hbit v,mul_sum]
      exact sum_congr rfl fun a _ => by simp [ν,mul_ite]
    · simp [ho]
  refine ⟨ν,hν,?_,fun v => (split_bit (fun o => I o v) v).trans (hp v).2.2,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [ν,← mul_sum,ht,mul_one,hs]
  intro u v κ huv
  calc
    _ ≤ chance ν (fun w => (I w.1 u ∧ I w.1 v) ∧ w.2 u = true) := by
      refine sum_le_sum fun w _ => ?_
      split
      next h =>
        exact (ite_eq_left (show (I w.1 u ∧ I w.1 v) ∧ w.2 u = true from
          ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩)).symm.le
      next =>
        split
        · exact hν w
        · exact le_rfl
    _ = chance μ (fun o => I o u ∧ I o v) * p u := split_bit (fun o => I o u ∧ I o v) u
    _ ≤ κ * m u * p u := mul_le_mul_of_nonneg_right huv (hp u).1
    _ = κ * b := by rw [mul_assoc,(hp u).2.2]

#print axioms thin
end Dasef.Joint
