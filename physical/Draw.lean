import Atlas

/-!
The physical space precedes every request. An infeasible band has
empty support, so the total mass is allowed to fall below one.
-/
namespace Reversal.Plan
open Finset
open scoped Classical
noncomputable section
variable {I X W G J β O D S : Type} {p q : ℕ}

def unit (s : Finset O) (o : O) : ℝ :=
  if o ∈ s then 1 / (s.card:ℝ) else 0

theorem unit_nn (s : Finset O) (o : O) : 0 ≤ unit s o := by
  unfold unit
  split <;> positivity

theorem unit_sum [Fintype O] (s : Finset O) :
    (∑ o, unit s o) = if s.Nonempty then 1 else 0 := by
  simp only [unit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  split
  next h =>
    have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr h)
    rw [mul_one_div,div_self hp.ne']
  next h => simp [not_nonempty_iff_eq_empty.mp h]

theorem split_sum [Fintype O] [Fintype I] [DecidableEq I] (f : I → Finset O) :
    (∑ c : I → O, ∏ i, unit (f i) (c i)) ≤ 1 := by
  rw [← Fintype.prod_sum (fun i => unit (f i))]
  simp_rw [unit_sum]
  refine le_trans ?_ (le_of_eq (prod_const_one (s:=(univ : Finset I)) (M:=ℝ)))
  apply prod_le_prod₀
  · intro i _
    split <;> norm_num
  intro i _
  split <;> norm_num

variable (a : Plan I X W G J β (D × S) O)
  [Fintype X] [AddCommGroup G] [Fintype W] [Fintype I] [Fintype β]
  [Fintype J] [Fintype D] [Fintype S]

def weight (z : Sample I β (D × S) X W O) : ℝ :=
  if z.2.2.1 ∈ a.layer ∧ a.admits z.1 z.2.1 z.2.2.1
  then (∏ i, unit (a.peaks z.1 z.2.1 z.2.2.1 i) (z.2.2.2 i)) / a.denom
  else 0

theorem nonneg (z : Sample I β (D × S) X W O) : 0 ≤ a.weight z := by
  unfold weight
  split
  · refine div_nonneg (prod_nonneg fun i _ => unit_nn _ _) ?_
    unfold denom norm tagMass
    positivity
  exact le_rfl

theorem weight_view (e : Slot J p q ≃ I) (σ : RowMap J β p q)
    (w : Slot J p q → D × S) (y : X → W) (c : Slot J p q → O) :
    a.weight (rename e (σ,w,y,c)) =
      if y ∈ (a.launch e).layer ∧ (a.launch e).passes σ w y
      then (∏ i, unit (a.rack e σ w y i) (c i)) / (a.launch e).scale
      else 0 := by
  rw [a.same_scale]
  change (if y ∈ (a.launch e).layer ∧ (a.launch e).passes σ w y then
    (∏ i, unit (a.peaks (Equiv.embeddingCongr e (Equiv.refl β) σ)
        (w ∘ e.symm) y i) (c (e.symm i))) / a.denom else 0) = _
  split
  · congr 1
    symm
    refine Fintype.prod_equiv e _ _ fun i => ?_
    simp only [Equiv.symm_apply_apply,rack]
  rfl

variable [Nonempty D] [Nonempty S]

theorem scaled (e : Slot J p q ≃ I)
    (slots : Fintype.card I ≤ Fintype.card β) (pos : 0 < a.layer.card)
    (σ : RowMap J β p q) (w : Slot J p q → D × S)
    (y : X → W) (c : Slot J p q → O) (hy : y ∈ (a.launch e).layer)
    (ok : (a.launch e).passes σ w y)
    (legal : ∀ i, c i ∈ a.rack e σ w y i) :
    (a.launch e).scale * a.weight (rename e (σ,w,y,c)) =
      ∏ i, (1:ℝ) / (a.rack e σ w y i).card := by
  have h := (a.launch e).scale_pos ((count e).le.trans slots) pos
  rw [weight_view,ite_eq_left ⟨hy,ok⟩,mul_div_cancel₀ _ h.ne']
  simp only [unit,legal,ite_true]

#print axioms unit_sum
#print axioms split_sum
#print axioms nonneg
#print axioms weight_view
#print axioms scaled
end
end Reversal.Plan
