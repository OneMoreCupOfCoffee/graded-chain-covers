import BoxAverageSingle
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The unrestricted word space is exactly the product of the word spaces
on the groups of sites. Thus the sum of the charges factors even when
different cuts use the same pair of letters. -/
namespace BoxAverage
open Finset
open scoped Classical
noncomputable section

variable {X α : Type} [Fintype X] {r : ℕ}

def regroup (g : X → Fin r) : (X → α) ≃ (∀ j : Fin r, ↥(group g j) → α) where
  toFun y j x := y x.val
  invFun z x := z (g x) ⟨x,(mem_group g (g x) x).mpr rfl⟩
  left_inv _ := rfl
  right_inv z := by
    funext j x
    obtain ⟨x,h⟩ := x
    have e : g x = j := (mem_group g j x).mp h
    subst j
    rfl

private theorem group_active (g : X → Fin r) (lo hi : Fin r → α) (y : X → α) (j : Fin r) :
    (selected (lo j) (hi j) (regroup g y j)).card = (active g lo hi y j).card := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i h
    exact mem_filter.mpr ⟨i.property,(mem_filter.mp h).2⟩
  · intro i _ j _ e
    exact Subtype.ext e
  · intro x hx
    exact ⟨⟨x,(mem_filter.mp hx).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩

variable [Fintype α]

theorem factor (g : X → Fin r) (lo hi : Fin r → α) :
    (∑ y : X → α, charge g lo hi y) =
     ∏ j : Fin r, ∑ z : ↥(group g j) → α, localCharge (lo j) (hi j) z := by
  rw [Fintype.prod_sum (fun j (z : ↥(group g j) → α) => localCharge (lo j) (hi j) z)]
  apply Fintype.sum_equiv (regroup g)
  intro y
  unfold charge
  apply prod_congr rfl
  intro j _
  rw [localCharge,group_active]

theorem bound (g : X → Fin r) (lo hi : Fin r → α) (ne : ∀ j, lo j ≠ hi j)
    {t : ℕ} (size : ∀ j, t ≤ (group g j).card) :
    (∑ y : X → α, charge g lo hi y) ≤
      (Fintype.card α:ℝ)^Fintype.card X * Real.sqrt ((Fintype.card α:ℝ)/(2*((t:ℝ)+1)))^r := by
  have all : Fintype.card X = ∑ j, (group g j).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [factor]
  calc
    _ ≤ ∏ j, (Fintype.card α:ℝ)^(group g j).card *
          Real.sqrt ((Fintype.card α:ℝ)/(2*((t:ℝ)+1))) := by
      apply prod_le_prod₀
      · exact fun _ _ => sum_nonneg fun _ _ => by unfold localCharge; positivity
      intro j _
      have h := single_bound ↥(group g j) (ne j) (t := t) (by simpa using size j)
      rw [Fintype.card_coe] at h
      convert h using 1
      congr 1
      exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    _ = _ := by
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_fin,← all]

#print axioms factor
#print axioms bound
end
end BoxAverage
