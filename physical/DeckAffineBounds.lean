import DeckAffine

/-!
The signed count of fully traversed ordinary slots is determined by
the address alone. At a negative address the current slot accounts for
one step and must be excluded. In particular band -1 contributes zero.
-/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Reversal.Walk Simultaneous
open scoped Classical
noncomputable section
variable {P X β S : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (u : Request X (W r P) (Fin r) β (Fin A.D) S K)

def onCut (a : Fin r) := univ.filter fun j => (moved u j).1 = a

theorem moved_card (a : Fin r) :
    (onCut u a).card = (traversed K (u.cell a).val).card := by
  have lands (j) (h : j ∈ onCut u a) :
      (moved u j).2.val ∈ traversed K (u.cell a).val := by
    rw [← (mem_filter.mp h).2]
    exact u.L.traverses j
  refine card_bij (fun j _ => (moved u j).2.val) lands ?_ ?_
  · intro j hj k hk e
    have eq : moved u j = moved u k :=
      Prod.ext ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm) (Subtype.ext e)
    exact Sum.inl.inj (Sum.inr.inj (u.L.order.injective eq))
  intro t ht
  let i : Place (Fin r) K := (a,⟨t,(mem_filter.mp ht).1⟩)
  have diff : i.2 ≠ u.cell i.1 := by
    have e := (mem_filter.mp ht).2
    exact fun eq => by
      have same : t = (u.cell a).val := congrArg Subtype.val eq
      omega
  have notIdle := (Layout.moved_iff i diff).mpr ht
  obtain ⟨s,eq⟩ := u.L.order.surjective i
  rcases s with b|j|k
  · rw [u.L.here] at eq
    rw [← eq] at diff
    exact (diff rfl).elim
  · change moved u j = i at eq
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst eq⟩,
      congrArg (fun z => z.2.val) eq⟩
  exact (notIdle (eq ▸ u.L.idle k)).elim

theorem crossing_exact (a : Fin r) :
    crossings u a = if 0 ≤ (u.cell a).val then ((u.cell a).val : ℝ)
      else ((u.cell a).val : ℝ) + 1 := by
  have sign (j) (h : j ∈ onCut u a) :
      (if up u j then (1 : ℝ) else -1) =
        (if 0 ≤ (u.cell a).val then 1 else -1) := by
    have mem : (moved u j).2.val ∈ traversed K (u.cell a).val := by
      rw [← (mem_filter.mp h).2]
      exact u.L.traverses j
    have e := (mem_filter.mp mem).2
    simp only [up,decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  rw [crossings,← sum_filter]
  change (∑ j ∈ onCut u a, if up u j then (1:ℝ) else -1) = _
  rw [sum_congr rfl sign,sum_const,nsmul_eq_mul,moved_card,traverse_card (u.cell a).property]
  by_cases h : 0 ≤ (u.cell a).val
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,mul_one]
    exact_mod_cast Int.toNat_of_nonneg h
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  have k : (((-(u.cell a).val - 1).toNat : ℕ) : ℝ) = -((u.cell a).val : ℝ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -(u.cell a).val - 1 by omega)
  rw [k]
  ring

theorem crossing_near (a : Fin r) :
    |crossings u a - ((u.cell a).val : ℝ)| ≤ 1 := by
  rw [crossing_exact]
  split <;> simp

theorem crossing_bound (a : Fin r) : |crossings u a| ≤ (K:ℝ) := by
  have h : |crossings u a| ≤ ((onCut u a).card:ℝ) := by
    rw [crossings,← sum_filter]
    apply (abs_sum_le_sum_abs _ _).trans
    have one (j) : |if up u j then (1:ℝ) else -1| = 1 := by split <;> simp
    simp only [one,sum_const,nsmul_eq_mul,mul_one,onCut,le_refl]
  rw [moved_card] at h
  exact h.trans (Nat.cast_le.mpr (slot_count (u.cell a).property).2.le)

variable (θ : ℝ)
theorem coef_crossings (a : Fin r) :
    coef u θ a = ∑ k, θ * crossings u k * slope A k a := by
  simp only [crossings,mul_sum,sum_mul]
  rw [sum_comm]
  unfold coef
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (moved u j).1]
  · cases up u j <;> simp
  · intro b _ ne
    simp [Ne.symm ne]
  simp

theorem coef_bound (a : Fin r) :
    |coef u θ a| ≤ |θ| * K * (∑ k, |slope A k a|) := by
  rw [coef_crossings,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (crossing_bound u k) (abs_nonneg _)) (abs_nonneg _)

#print axioms moved_card
#print axioms crossing_exact
#print axioms crossing_near
#print axioms crossing_bound
#print axioms coef_crossings
#print axioms coef_bound
end
end Tickets.Deck.Space
