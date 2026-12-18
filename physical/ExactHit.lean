import Payout
/-! Exact change of summation from a physical forward draw to the
reconstructed anchor sum. All equalities are finite. -/
namespace Reversal.Screen
open Finset
open scoped Classical
noncomputable section
variable {I X W M G J β D S : Type} {p q : ℕ}
  (t : Screen I X W M J β D S p q)
  (a : Plan I X W G J β (D × S) (Finset X)) (R : Stock.Region M X W)
  [Fintype J] [Fintype M] [Fintype X] [Fintype W] [AddCommGroup G]
  [Fintype I] [Fintype β] [Fintype D] [Fintype S] [Nonempty D] [Nonempty S]
variable (good : t.Fits a R) (slots : Fintype.card I ≤ Fintype.card β)
    (pos : 0 < a.layer.card)
include good slots pos

theorem pay_sum (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W)
    (h : t.accepts a σ w y) :
    ∑ c, t.payAt a R σ w y c = (t.frame σ w).weight t.ends σ w y := by
  rw [split_weight _ _ _ _ h.2.2.2.2]
  have eq (i : Slot J p q) : paths (t.frame σ w) t.ends σ w y i =
      ∑ o, if o ∈ t.choices a σ w y i then (1:ℝ) / (a.rack t.order σ w y i).card
           else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    exact (good.regular σ w y h).exact_mass y i
  simp_rw [fun c => t.precise a R σ w y c good slots pos h,eq]
  rw [← mul_sum]
  congr 1
  symm
  exact Fintype.prod_sum (fun i o =>
    if o ∈ t.choices a σ w y i then (1:ℝ) / (a.rack t.order σ w y i).card else 0)

theorem at_word (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W) :
    ∑ c, t.payAt a R σ w y c =
      if y ∈ (a.launch t.order).layer then
        if (a.launch t.order).passes σ w y then
          designated t.row t.tag t.ends t.frame σ w y else 0
      else 0 := by
  by_cases h : t.accepts a σ w y
  · rw [ite_eq_left h.1,ite_eq_left h.2.1,designated,ite_eq_left ⟨h.2.2.1,h.2.2.2.1⟩]
    exact t.pay_sum a R good slots pos σ w y h
  have zero (c) := t.zero_pay a R σ w y c (fun e => h e.1)
  simp only [zero,sum_const_zero,designated,Frame.weight]
  split_ifs with hy hp ht ha
  · exact False.elim (h ⟨hy,hp,ht.1,ht.2,ha⟩)
  all_goals rfl

theorem exact_hit :
    markerMass a.weight (stock R) (fun z ω => (t.event a R z).hit ω) =
      (a.launch t.order).mass (designated t.row t.tag t.ends t.frame) := by
  have hp := (a.launch t.order).scale_pos ((Plan.count t.order).le.trans slots) pos
  rw [Launch.mass_as_sum,eq_div_iff hp.ne',mul_comm]
  change (a.launch t.order).scale * (∑ z, pay a.weight (stock R) (t.event a R) z) = _
  rw [← Equiv.sum_comp (Plan.rename t.order) (pay a.weight (stock R) (t.event a R))]
  simp only [Label,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro w _
  unfold Launch.load
  rw [← univ_inter (a.launch t.order).layer,← filter_mem_eq_inter,sum_filter]
  exact sum_congr rfl fun y _ => t.at_word a R good slots pos σ w y

#print axioms pay_sum
#print axioms at_word
#print axioms exact_hit
end
end Reversal.Screen
