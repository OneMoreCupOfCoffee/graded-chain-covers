import Draw

/-! A bound on the total across all draws. No surviving row is reweighted. -/
namespace Reversal.Plan
open Finset
open scoped Classical
noncomputable section
variable {I X W G J β O D S : Type} {p q : ℕ}
  (a : Plan I X W G J β (D × S) O)
  [Fintype X] [AddCommGroup G] [Fintype W] [Fintype I] [Fintype β]
  [Fintype J] [Fintype D] [Fintype S] [Fintype O] [Nonempty D] [Nonempty S]

theorem reindex_bound (e : Slot J p q ≃ I)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) :
    (∑ y, ∑ c, a.weight (rename e (σ,w,y,c))) ≤
      (a.launch e).load (fun _ _ _ => 1) σ w / (a.launch e).scale := by
  have nn : 0 ≤ (a.launch e).scale := by
    unfold Launch.scale norm tagMass
    positivity
  unfold Launch.load
  rw [← univ_inter (a.launch e).layer,← filter_mem_eq_inter,sum_filter,sum_div]
  refine sum_le_sum fun y _ => ?_
  by_cases h : y ∈ (a.launch e).layer
  · by_cases ok : (a.launch e).passes σ w y
    · simp only [weight_view,h,ok,ite_true,and_self,← sum_div]
      exact div_le_div_of_nonneg_right (split_sum (a.rack e σ w y)) nn
    simp [weight_view,h,ok]
  simp [weight_view,h]

theorem total_with (e : Slot J p q ≃ I)
    (slots : Fintype.card I ≤ Fintype.card β) (pos : 0 < a.layer.card) :
    ∑ z, a.weight z ≤ 1 := by
  refine le_trans ?_ ((a.launch e).normalize ((count e).le.trans slots) pos)
  rw [Launch.mass_as_sum]
  have changeOrder : ∑ z, a.weight z =
      ∑ σ, ∑ w, ∑ y, ∑ c, a.weight (rename e (σ,w,y,c)) := by
    rw [← Equiv.sum_comp (rename e) a.weight]
    simp only [Label,Fintype.sum_prod_type]
  rw [changeOrder,sum_div]
  refine sum_le_sum fun σ _ => ?_
  rw [sum_div]
  exact sum_le_sum (fun w _ => a.reindex_bound e σ w)

theorem normalized
    (slots : Fintype.card I ≤ Fintype.card β) (pos : 0 < a.layer.card) :
    ∑ z, a.weight z ≤ 1 := by
  have h := Fintype.card_le_of_embedding a.zero
  let p := Fintype.card I - Fintype.card J
  have eq : Fintype.card (Slot J p 0) = Fintype.card I := by
    simp only [Slot,Fintype.card_sum,Fintype.card_fin,p]
    omega
  exact a.total_with (Fintype.equivOfCardEq eq) slots pos

#print axioms reindex_bound
#print axioms total_with
#print axioms normalized
end
end Reversal.Plan
