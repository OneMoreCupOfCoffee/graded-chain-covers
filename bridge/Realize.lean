import Rigid
import Cuts
import FiberFlow

/-!
A nonzero divergence forces a strictly positive total flow. Dividing
by that total gives an edge probability law. At every cut a legal
change witnesses a drop of two in the prescribed divergence.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

theorem flow_of_scaled (j : Fin r) (d : W r P → ℝ) (c : ℝ) (hc : 0 < c)
    (law : Law j (fun x => c * d x)) : Flow j d := by
  obtain ⟨p,hp,_,hd⟩ := law
  refine ⟨fun e => c⁻¹ * p e, fun e => mul_nonneg (inv_nonneg.mpr hc.le) (hp e),?_⟩
  intro x
  simp only [mul_assoc, ← mul_sum]
  rw [← hd x,inv_mul_cancel_left₀ hc.ne']

theorem normalize_flow (j : Fin r) (d : W r P → ℝ) (ne : d ≠ 0) (flow : Flow j d) :
    ∃ c : ℝ, 0 < c ∧ Law j (fun x => c * d x) := by
  obtain ⟨p,hp,hd⟩ := flow
  have pos : 0 < ∑ e, p e := by
    by_contra! h
    have zero (e) : p e = 0 :=
      le_antisymm ((single_le_sum (f := p) (fun i _ => hp i) (mem_univ e)).trans h) (hp e)
    apply ne
    funext x
    rw [hd x]
    simp [zero]
  let c := (∑ e, p e)⁻¹
  have hc : 0 < c := inv_pos.mpr pos
  refine ⟨c,hc,fun e => c * p e,fun e => mul_nonneg hc.le (hp e),?_,?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  · intro x
    simp only [hd x,mul_sum,mul_assoc]

variable [BoundedOrder P] [Nontrivial P]

theorem D_ne_zero (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (j : Fin r) :
    D ρ j ≠ 0 := by
  obtain ⟨x,y,hs,hc⟩ := exists_change (P:=P) j
  obtain ⟨hl,hr⟩ := same_bounds j x y hs
  have diff : D ρ j x - D ρ j y = 2 := by
    rw [D,D,hl,hr]
    linarith only [step _ _ hc]
  intro e
  rw [e] at diff
  norm_num at diff

theorem realize (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (j : Fin r)
    (h : Required ρ j) : ∃ d : W r P → ℝ, Affine ρ d ∧ Law j d := by
  have flow := (flow_iff_required ρ step j).mpr h
  obtain ⟨c,_,law⟩ := normalize_flow j (D ρ j) (D_ne_zero ρ step j) flow
  exact ⟨_,(affine_D ρ j).scale c,law⟩

#print axioms flow_of_scaled
#print axioms normalize_flow
#print axioms D_ne_zero
#print axioms realize
end LocalFlags
