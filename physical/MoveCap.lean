import DeckAffineBounds

/-! Request-independent bounds on the number of traversed rows, the
total signed displacement and its paired rank error. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Reversal.Walk
open scoped Classical
noncomputable section
variable {P X β S : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (u : Request X (W r P) (Fin r) β (Fin A.D) S K)

theorem moved_bound : u.L.p ≤ r*K := by
  have split : (univ : Finset (Fin u.L.p)).card = ∑ j : Fin r, (onCut u j).card :=
    card_eq_sum_card_fiberwise (f:=fun i => (moved u i).1) (s:=univ) (t:=univ)
      (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_fin] at split
  have each (j : Fin r) : (onCut u j).card ≤ K := by
    rw [moved_card]
    exact (slot_count (u.cell j).property).2.le
  apply split.le.trans
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => each j)

theorem slots_bound : u.L.p + u.L.q ≤ 2*r*K := by
  have eq := Plan.count u.L.order
  rw [Layout.slots,Fintype.card_fin,add_assoc] at eq
  rw [show 2*r*K = r*(2*K) by ring, ← eq]
  exact Nat.le_add_left _ _

variable (θ : ℝ)

/-- Project the signed column onto its own sign pattern. Each ticket
contributes at most twice its scale to this projection. -/
theorem move_bound (A : Deck rank r) (j : Fin r) (up : Bool) (hθ : 0 ≤ θ) :
    sizeOne (A.move j up θ) ≤ 2*θ := by
  let f := A.move j up θ
  let y (x : W r P) : ℝ := if 0 ≤ f x then 1 else -1
  have sy (x) : -1 ≤ y x ∧ y x ≤ 1 := by unfold y; split <;> norm_num
  have eq (x) : |f x| = f x * y x := by
    unfold y
    split
    · rename_i h
      rw [abs_of_nonneg h,mul_one]
    rename_i h
    rw [abs_of_neg (not_le.mp h),mul_neg_one]
  have one (d : Fin A.D) : θ * (y (A.dst j up d) - y (A.src j up d)) ≤ 2*θ := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [(sy (A.dst j up d)).2,
      (sy (A.src j up d)).1]) hθ
  change (∑ x, |f x|) ≤ 2*θ
  rw [sum_congr rfl (fun x _ => eq x)]
  unfold f
  rw [A.project,div_le_iff₀ (Nat.cast_pos.mpr A.pos),mul_comm (2*θ)]
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun d _ => one d)

theorem combined_bound (hθ : 0 ≤ θ) :
    sizeOne (combined u θ) ≤ 2*(r:ℝ)*K*θ := by
  unfold sizeOne combined
  refine (sum_le_sum fun x _ => abs_sum_le_sum_abs (fun j => vector u θ j x) univ).trans ?_
  rw [sum_comm]
  have cap (j : Fin u.L.p) : (∑ x, |vector u θ j x|) ≤ 2*θ :=
    move_bound θ A (moved u j).1 (up u j) hθ
  refine (sum_le_sum fun j _ => cap j).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have bound : (u.L.p:ℝ) ≤ (r:ℝ)*K := by exact_mod_cast moved_bound u
  exact (mul_le_mul_of_nonneg_right bound (show 0 ≤ 2*θ by positivity)).trans_eq (by ring)

theorem coef_total_bound (τ : Fin r → ℝ) (hτ : ∀ j, 0 ≤ τ j) :
    (∑ j, |coef u θ j| * τ j) ≤ ∑ j, |θ| * K * (∑ k, |slope A k j|) * τ j :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (coef_bound u θ j) (hτ j)

#print axioms moved_bound
#print axioms slots_bound
#print axioms move_bound
#print axioms combined_bound
#print axioms coef_total_bound
end
end Tickets.Deck.Space
