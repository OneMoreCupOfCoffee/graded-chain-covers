import AnchorLaw

/-!
Reverse bound on the normalized mass of a designated tile. The two
agreement events use different positions. No distribution hypothesis
is imposed on hashes of anchor words or on the posterior schedule.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X W G M J D S β : Type} [Fintype X] [DecidableEq X] [Fintype W]
  [AddCommGroup G] [Fintype M] [Fintype J] [Fintype D] [Fintype S] [Fintype β]
  {p q : ℕ}

def designated (g : J ↪ β) (d : J → D × S) (e : Ends p q β D S)
    (F : RowMap J β p q → (Slot J p q → D × S) → Frame M J X W p q)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W) : ℝ :=
  if assigns g σ ∧ matchesTag d w then (F σ w).weight e σ w y else 0

omit [Fintype D] [Fintype S] [Fintype J] [Fintype β] in
theorem factor_nonneg (e : Ends p q β D S) (σ : RowMap J β p q)
    (w : Slot J p q → D × S) : 0 ≤ e.factor σ w :=
  mul_nonneg (prod_nonneg fun j _ => (e.moved j (σ (.inr (.inl j)))).mass_nn _)
    (prod_nonneg fun j _ => (e.kept j (σ (.inr (.inr j)))).mass_nn _)

namespace Launch
variable (a : Launch X W G J β (D × S) p q) (g : J ↪ β) (d : J → D × S)
  (e : Ends p q β D S)
  (F : RowMap J β p q → (Slot J p q → D × S) → Frame M J X W p q)

omit [Fintype β] [Fintype D] [Fintype S] in
theorem by_schedule (σ : RowMap J β p q) (w : Slot J p q → D × S)
    (h : assigns g σ → matchesTag d w →
      a.aligned e σ w (F σ w) ∧ (F σ w).fits e σ w) :
    a.load (designated g d e F) σ w =
      if assigns g σ ∧ matchesTag d w then
        (F σ w).mark * (F σ w).central * e.factor σ w else 0 := by
  by_cases ok : assigns g σ ∧ matchesTag d w
  · obtain ⟨alignedCell,fit⟩ := h ok.1 ok.2
    simpa only [load,designated,ite_eq_left ok] using a.anchor_sum e σ w (F σ w) alignedCell fit
  simp [load,designated,ok]

theorem hit_lower [Nonempty D] [Nonempty S]
    (rows : Fintype.card J + p + q ≤ Fintype.card β) (pos : 0 < a.layer.card)
    {b L : ℝ} (hb : 0 ≤ b) (good : e.good b) (hl : 0 ≤ L)
    (all : ∀ σ w, assigns g σ → matchesTag d w →
      a.aligned e σ w (F σ w) ∧ (F σ w).fits e σ w ∧ L ≤ (F σ w).mark * (F σ w).central) :
    (L * b^(p+q) * injPrice g e) / a.layer.card ≤ a.mass (designated g d e F) := by
  have hn := norm_pos J β (D × S) (by omega)
  have law (σ : RowMap J β p q) (w : Slot J p q → D × S) :=
    a.by_schedule g d e F σ w (fun hs ht => ⟨(all σ w hs ht).1,(all σ w hs ht).2.1⟩)
  have nn (σ : RowMap J β p q) (w : Slot J p q → D × S) :
      0 ≤ a.load (designated g d e F) σ w := by
    apply sum_nonneg
    intro y _
    unfold designated
    split
    · split
      · exact Frame.weight_nn _ _ _ _ _
      exact le_rfl
    exact le_rfl
  have lower := average_after_match g d e rows _ nn hb good hl
    (fun σ w hs ht => by
      rw [law,ite_eq_left ⟨hs,ht⟩]
      exact mul_le_mul_of_nonneg_right (all σ w hs ht).2.2 (factor_nonneg e σ w))
  unfold mass
  rw [le_div_iff₀ (mul_pos hn (Nat.cast_pos.mpr pos))]
  rw [mul_comm (norm J β (D × S)),← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast pos.ne'),
    mul_comm _ (norm J β (D × S))]
  exact lower

#print axioms Reversal.factor_nonneg
#print axioms by_schedule
#print axioms hit_lower
end Launch
end
end Reversal
