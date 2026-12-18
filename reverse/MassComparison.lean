import EndpointMass
import Schedule

/-! Condition only on the rows and tags prescribed at the target cell.
No assumption about the distribution of surviving schedules. -/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {D S J β : Type} [Fintype D] [Fintype S] [Fintype J] [Fintype β] {p q : ℕ}

def assigns (g : J ↪ β) (σ : RowMap J β p q) : Prop := ∀ j, σ (.inl j) = g j

def matchesTag (d : J → D × S) (w : Slot J p q → D × S) : Prop :=
  ∀ j, w (.inl j) = d j

def injPrice (g : J ↪ β) (e : Ends p q β D S) : ℝ :=
  mean (fun τ : Fin p ↪ ↥(available g) => e.product (fun i => (τ i).val))

omit [Fintype S] in
theorem price_nn (g : J ↪ β) (e : Ends p q β D S) :
    0 ≤ injPrice g e := mean_nn fun _ => e.product_nn _

theorem average_after_match [Nonempty D]
    (g : J ↪ β) (d : J → D × S) (e : Ends p q β D S)
    (rows : Fintype.card J + p + q ≤ Fintype.card β)
    (raw : RowMap J β p q → (Slot J p q → D × S) → ℝ)
    (nn : ∀ σ w, 0 ≤ raw σ w) {b L : ℝ}
    (hb : 0 ≤ b) (h : e.good b) (hl : 0 ≤ L)
    (per : ∀ σ w, assigns g σ → matchesTag d w → L * e.factor σ w ≤ raw σ w) :
    (1 / (Fintype.card (J ↪ β):ℝ)) * tagMass J (D × S) *
        (L * b^(p+q) * injPrice g e) ≤ mean (fun σ => mean (raw σ)) := by
  let f (σ : RowMap J β p q) :=
    if ∀ j, σ (.inl j) = g j then e.product (fun i => σ (.inr (.inl i))) else 0
  have eq : mean f = (1 / (Fintype.card (J ↪ β) : ℝ)) * injPrice g e :=
    schedule_average p q g rows e.product
  have avg (σ : RowMap J β p q) : (L * tagMass J (D × S) * b^(p+q)) * f σ ≤ mean (raw σ) := by
    by_cases ha : assigns g σ
    · rw [show f σ = e.product (fun i => σ (.inr (.inl i))) from ite_eq_left ha]
      rw [mul_assoc L, mul_assoc L, mul_assoc (tagMass J (D × S))]
      refine (mul_le_mul_of_nonneg_left (e.tag_bound d σ hb h) hl).trans ?_
      rw [← mean_scale]
      apply mean_le
      intro w
      split
      · exact per _ _ ha ‹_›
      simpa using nn σ w
    rw [show f σ = 0 from ite_eq_right ha,mul_zero]
    exact mean_nn (nn σ)
  have cmp := mean_le avg
  rw [mean_scale,eq] at cmp
  exact le_trans (by ring_nf; exact le_rfl) cmp

#print axioms price_nn
#print axioms average_after_match
end
end Reversal
