import Threshold
import Regression

/-!
Sign preservation for genuine least squares on the uniform weak flags.
There is no assumption about the residual in the definition of Optimal.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

noncomputable def loss (ρ : P → ℝ) (h : W r P → ℝ) (c : ℝ) (β : Fin r → ℝ) :=
  ∑ x : W r P, (h x - (c + ∑ k, β k * ρ (x.val k)))^2

def Optimal (ρ : P → ℝ) (h : W r P → ℝ) (c : ℝ) (β : Fin r → ℝ) : Prop :=
  ∀ (a : ℝ) (u : Fin r → ℝ), loss ρ h c β ≤ loss ρ h a u

def Stable (ρ : P → ℝ) (r : ℕ) : Prop :=
  ∀ (j : Fin r) (H : (Fin r → P) → Bool), Bins.MonoAt j (yes H) →
    ∀ (c : ℝ) (β : Fin r → ℝ), Optimal ρ (fun x => yes H x.val) c β → 0 ≤ β j

theorem pythagoras (ρ : P → ℝ) (h : W r P → ℝ) (c : ℝ) (β : Fin r → ℝ) (b : W r P → ℝ)
    (split : ∀ x, h x = c + (∑ k, β k * ρ (x.val k)) + b x)
    (zero : (∑ x, b x) = 0) (orth : ∀ k, (∑ x, b x * ρ (x.val k)) = 0)
    (a : ℝ) (u : Fin r → ℝ) :
    loss ρ h a u = loss ρ h c β +
      ∑ x : W r P, ((c + ∑ k, β k * ρ (x.val k)) - (a + ∑ k, u k * ρ (x.val k)))^2 := by
  let diff (x : W r P) := (c + ∑ k, β k * ρ (x.val k)) - (a + ∑ k, u k * ρ (x.val k))
  have z : (∑ x, diff x * b x) = 0 := by
    simp only [diff,sub_mul,sum_sub_distrib,affine_pair,zero,orth]
    simp
  unfold loss
  rw [← add_zero ((∑ x : W r P, (h x - (c + ∑ k, β k * ρ (x.val k)))^2) + _),
    ← show 2 * (∑ x, diff x * b x) = 0 by rw [z,mul_zero],mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [split]
  unfold diff
  ring

variable [BoundedOrder P] [Nontrivial P]

theorem coefficients (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) (h : W r P → ℝ) :
    (∃ c β, Optimal ρ h c β) ∧
    ∀ c β, Optimal ρ h c β → β j = -(∑ x, h x * d x) := by
  obtain ⟨c,β,b,split,zero,orth,_⟩ := regress ρ step j d hd h
  have eq := pythagoras ρ h c β b split zero orth
  constructor
  · refine ⟨c,β,fun a u => ?_⟩
    rw [eq a u]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => sq_nonneg _)
  · intro a u opt
    let v (x : W r P) := (c + ∑ k, β k * ρ (x.val k)) - (a + ∑ k, u k * ρ (x.val k))
    have le : (∑ x, (v x)^2) ≤ 0 := by
      have aux := opt c β
      rw [eq a u] at aux
      exact nonpos_of_add_le_right aux
    apply slope ρ j d hd h a u b _ zero orth
    intro x
    have vx : v x ^ 2 ≤ 0 :=
      (single_le_sum (f := fun y => v y ^ 2) (fun y _ => sq_nonneg _) (mem_univ x)).trans le
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm vx (sq_nonneg _)))
    rw [split,e]

theorem sign_iff (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) : Tests ρ r ↔ Stable ρ r := by
  constructor
  · intro tests j H hm c β opt
    obtain ⟨d,hd,p,hp,_,eq⟩ := (criterion ρ step hr).mpr tests j
    rw [(coefficients ρ step j d hd (fun x => yes H x.val)).2 c β opt,neg_nonneg]
    exact Flux.edge_nonpositive (fun e : Step P j => e.val.1)
        (fun e => e.val.2) p hp d (fun x => yes H x.val) eq
        (fun e => hm _ _ e.property.1 e.property.2.le)
  · intro stable
    by_contra fail
    obtain ⟨j,d,H,hd,hm,pos⟩ := binary ρ step hr fail
    obtain ⟨⟨c,β,opt⟩,eq⟩ := coefficients ρ step j d hd (fun x => yes H x.val)
    have nonneg := stable j H hm c β opt
    rw [eq c β opt,neg_nonneg] at nonneg
    exact pos.not_ge nonneg

#print axioms pythagoras
#print axioms coefficients
#print axioms sign_iff
end LocalFlags
