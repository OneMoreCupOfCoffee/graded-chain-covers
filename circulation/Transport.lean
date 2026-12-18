import FlowHall

/-!
Finite transportation with prescribed zeroes. Each nonzero source
of capacity c supplies c unit labels with the same distribution.
A zero-capacity source has no labels and contributes exactly zero.
-/
namespace Flow
open Finset
open scoped Classical
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V]

theorem transport (c : E → ℕ) (d : V → ℕ) (w : E → V → ℝ)
    (nn : ∀ e v, 0 ≤ w e v) (row : ∀ e, (∑ v, w e v) = (c e : ℝ))
    (col : ∀ v, (∑ e, w e v) = (d v : ℝ)) :
    ∃ z : E → V → ℕ, (∀ e, (∑ v, z e v) = c e) ∧
      (∀ v, (∑ e, z e v) = d v) ∧ ∀ e v, w e v = 0 → z e v = 0 := by
  let p (u : Labels c) (v : V) := w u.1 v / (c u.1:ℝ)
  have positive (u : Labels c) : 0 < (c u.1:ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) u.2.isLt)
  have unit (u : Labels c) : (∑ v, p u v) = 1 := by
    rw [show (∑ v, p u v) = (∑ v, w u.1 v) / (c u.1:ℝ) from (sum_div ..).symm,
      row,div_self (positive u).ne']
  have demand (v : V) : (∑ u, p u v) = (d v : ℝ) := by
    rw [Fintype.sum_sigma,← col]
    refine sum_congr rfl fun e _ => ?_
    change (∑ _ : Fin (c e), w e v / (c e:ℝ)) = w e v
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases zero : c e = 0
    · have small := single_le_sum (fun i _ => nn e i) (mem_univ v)
      rw [row,zero,Nat.cast_zero] at small
      simp [zero,le_antisymm small (nn e v)]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr zero)
  obtain ⟨f,support,full⟩ := unit_transport d p
    (fun u v => div_nonneg (nn _ _) (Nat.cast_nonneg _)) unit demand
  let z (e : E) (v : V) := ∑ i : Fin (c e), if f ⟨e,i⟩ = v then (1:ℕ) else 0
  refine ⟨z,?_,?_,?_⟩
  · intro e
    unfold z
    rw [sum_comm]
    simp
  · intro v
    rw [← full,Fintype.sum_sigma]
  intro e v zero
  unfold z
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  intro eq
  have pos := support (⟨e,i⟩ : Labels c)
  rw [eq] at pos
  change 0 < w e v / (c e:ℝ) at pos
  simp [zero] at pos

#print axioms transport
end
end Flow
